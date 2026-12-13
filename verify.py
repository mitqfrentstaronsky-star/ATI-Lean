"""Rebuild, audit kernel dependencies, and check the source manuscript hashes.

This script never installs tools, modifies manuscripts, or generates source.
Usage: python3 verify.py [--lean-bin /path/to/lean/bin]
"""

import argparse
import hashlib
import pathlib
import re
import shutil
import subprocess
import sys


ROOT = pathlib.Path(__file__).resolve().parent
EXPECTED = {
    "Paper I.docx": "3305a17bedd0063103ff456c113def5ba9441633050ff37260e126185feda2b0",
    "Paper II.docx": "0357c2879cfeb61d5c42b52e8467f2272146778576df713db9878397348adfd2",
}


# Relocated copies verified against the unchanged historical source hashes.
RELOCATED_SOURCES = {
    "Paper I.docx": "ATI_资料整理_2026-11-15/06_论文修订分支与历史版本/Paper I - Relational Ontology and the Structure of Meaning - Literature-Reconstructed v4.docx",
    "Paper II.docx": "ATI_资料整理_2026-11-15/06_论文修订分支与历史版本/Paper II - The Structure of Rational Purpose - Reader-Integrated Revised.docx",
}

FOUNDATIONAL_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(command, *, input_text=None, echo=True):
    print("RUN:", " ".join(map(str, command)), flush=True)
    result = subprocess.run(command, cwd=ROOT, input=input_text, text=True, capture_output=True)
    if echo:
        print(result.stdout, end="")
    print(result.stderr, end="", file=sys.stderr)
    if result.returncode:
        raise RuntimeError(f"Command failed ({result.returncode}): {command}")
    return result.stdout


def theorem_names(code):
    """Read the simple namespace/section layout used by this project, fail closed."""
    code = re.sub(r"/-.*?-/", "", code, flags=re.S)
    scope = []
    names = []
    for raw_line in code.splitlines():
        line = raw_line.split("--", 1)[0].strip()
        opening = re.fullmatch(r"(namespace|section)(?:\s+(\S+))?", line)
        if opening:
            scope.append((opening.group(1), opening.group(2)))
            continue
        closing = re.fullmatch(r"end(?:\s+(\S+))?", line)
        if closing:
            if not scope:
                raise RuntimeError("Unmatched scope end in Lean source scan.")
            _, name = scope.pop()
            if closing.group(1) and closing.group(1) != name:
                raise RuntimeError("Scope name mismatch in Lean source scan.")
            continue
        theorem = re.match(r"theorem\s+([\w.']+)", line)
        if theorem:
            namespace = [name for kind, name in scope if kind == "namespace"]
            names.append(".".join([*namespace, theorem.group(1)]))
    if scope:
        raise RuntimeError("Unclosed scope in Lean source scan.")
    return names


def check_dependencies(output, expected_count):
    clean = output.count("does not depend on any axioms")
    dependencies = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output, flags=re.S)
    found = set()
    for block in dependencies:
        found.update(name.strip() for name in block.split(",") if name.strip())
    if "sorryAx" in output or not found <= FOUNDATIONAL_AXIOMS:
        raise RuntimeError(f"Unapproved axiom dependency: {found - FOUNDATIONAL_AXIOMS}")
    if clean + len(dependencies) != expected_count:
        raise RuntimeError(
            f"Audit count mismatch: expected {expected_count}, got {clean + len(dependencies)}."
        )
    return clean, len(dependencies), sorted(found)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=pathlib.Path)
    parser.add_argument("--manuscript-dir", type=pathlib.Path, default=ROOT.parent,
                        help="Source document directory; expected hashes remain fixed.")
    args = parser.parse_args()

    for name, expected in EXPECTED.items():
        path = args.manuscript_dir / name
        if not path.is_file():
            path = args.manuscript_dir / RELOCATED_SOURCES[name]
        if not path.is_file():
            raise RuntimeError(f"Source manuscript missing: {path}")
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(f"Source changed; review mapping before updating hash: {name}")
        print(f"Source unchanged: {name} {actual}")

    sources = [*sorted(ROOT.glob("*.lean")), *sorted((ROOT / "ATI").rglob("*.lean"))]
    # Conservative source scan; kernel dependency output is checked separately.
    forbidden = re.compile(r"\b(sorry|admit|unsafe|native_decide)\b|^\s*(axiom|constant)\b", re.M)
    names = []
    for source in sources:
        code = source.read_text(encoding="utf-8")
        if forbidden.search(code):
            raise RuntimeError(f"Forbidden placeholder or trust bypass in {source.name}")
        names.extend(theorem_names(code))
    # Source presence is checked before Lake can reuse obsolete binary artifacts.
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in sources}
    reachable = set()

    def visit(module):
        if module in reachable:
            return
        if module not in modules:
            raise RuntimeError(f"Imported project module has no source: {module}")
        reachable.add(module)
        for dep in re.findall(r"^import\s+(\S+)", modules[module].read_text(), re.M):
            if dep == "ATI" or dep.startswith("ATI."):
                visit(dep)

    for entry in ("ATI", "ATI.Legacy", "Audit", "ReconstructionAudit"):
        visit(entry)
    uncovered = set(modules) - reachable
    if uncovered:
        raise RuntimeError(f"Project sources outside verification entries: {sorted(uncovered)}")
    print(f"Import coverage passed: {len(reachable)} source-backed modules.")
    print("Historical/ contains archived snapshots, not current library modules.")
    if len(set(names)) != len(names):
        raise RuntimeError("Duplicate theorem names in source scan.")
    print(f"Source scan passed: {len(sources)} Lean files, {len(names)} theorem declarations.")

    if args.lean_bin:
        lean = str(args.lean_bin.resolve() / "lean")
        lake = str(args.lean_bin.resolve() / "lake")
    else:
        lean = shutil.which("lean")
        lake = shutil.which("lake")
        if not lean or not lake:
            raise RuntimeError("Lean/Lake not on PATH. Install the pinned toolchain or pass --lean-bin.")

    version = run([lean, "--version"])
    pinned = (ROOT / "lean-toolchain").read_text().strip().rsplit(":v", 1)[-1]
    if f"version {pinned}," not in version and f"version {pinned} " not in version:
        raise RuntimeError(f"Expected project-pinned Lean {pinned}; got {version.strip()}")
    run([lake, "build"])
    reconstruction_audit = run([lake, "env", "lean", "ReconstructionAudit.lean"])
    reconstruction_count = (ROOT / "ReconstructionAudit.lean").read_text(encoding="utf-8").count("#print axioms ")
    check_dependencies(reconstruction_audit, reconstruction_count)
    # Preserve historical results without admitting them into the default import.
    run([lake, "build", "ATI.Legacy"])
    audit = run([lake, "env", "lean", "Audit.lean"])
    expected_audits = (ROOT / "Audit.lean").read_text(encoding="utf-8").count("#print axioms ")
    check_dependencies(audit, expected_audits)
    # Every project theorem is audited, not just the hand-selected entries above.
    all_audit_source = "import ATI\nimport ATI.Legacy\n" + "\n".join(f"#print axioms {name}" for name in names) + "\n"
    all_audit = run([lake, "env", "lean", "--stdin"], input_text=all_audit_source, echo=False)
    clean, standard, foundations = check_dependencies(all_audit, len(names))
    print(f"All-theorem audit: {clean} without axioms; {standard} with standard foundations only.")
    print(f"Standard foundational dependencies observed: {foundations}")
    print(f"PASS: build, {len(names)} theorem audits, source scans and manuscript hashes.")
    print("Scope: rebuilt normative distinction, reviewed fragments, and isolated historical experiments.")
    print("Neither kernel acceptance nor the new ought interface establishes the full manuscript T19.")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
