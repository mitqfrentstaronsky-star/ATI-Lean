"""Build and check the ATI repository. Run from a clone with the pinned toolchain."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import os
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
LOG = Path(".lake/verification")
LOG.mkdir(parents=True, exist_ok=True)
os.environ.setdefault("LEAN_NUM_THREADS", "4")
os.environ["PYTHONUTF8"] = "1"
os.environ["PYTHONOPTIMIZE"] = "0"
FILES = sorted(p for p in Path(".").rglob("*.lean")
               if not any(part.startswith(".") for part in p.parts))
MODULES = [".".join(p.with_suffix("").parts) for p in FILES]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(name, args, env=None):
    path = LOG / (name + ".log")
    with path.open("wb") as stream:
        code = subprocess.call(args, stdout=stream, stderr=subprocess.STDOUT, env=env)
    s = path.read_text(encoding="utf-8", errors="replace")
    if code:
        raise RuntimeError(f"{name} exited with {code}. See {path}\n{s[-1800:]}")
    return s


def scan():
    # Ignore nested block comments, line comments and string literals.
    scanner = re.compile(r'/-|-/|--|"(?:\\.|[^"\\])*"|[\w]+|.', re.S)
    for f in FILES:
        depth = 0
        for no, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            i = 0
            while i < len(line):
                if depth:
                    if line.startswith("/-", i):
                        depth += 1
                        i += 2
                    elif line.startswith("-/", i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
                    continue
                tok = scanner.match(line, i).group()
                i += len(tok)
                if tok == "--":
                    break
                if tok == "/-":
                    depth = 1
                require(not BAD.fullmatch(tok), f"{f}:{no} forbidden token {tok}")
        require(depth == 0, f"Unclosed block comment in {f}")
    require(len(MODULES) == len(set(MODULES)), "Duplicate module names")
    return f"Source scan PASS for {len(FILES)} Lean files"


def check_all():
    for mod in MODULES:
        obj = Path(".lake/build/lib/lean", *mod.split(".")).with_suffix(".olean")
        require(obj.is_file(), f"Not built: {mod}")
    (LOG / "modules.txt").write_text("\n".join(MODULES), encoding="utf-8", newline="\n")
    code = "import Lean\n" + "".join("import " + m + "\n" for m in MODULES)
    code += Path("audit/AllAxioms.lean.in").read_text(encoding="utf-8")
    path = LOG / "AllAxioms.lean"
    path.write_text(code, encoding="utf-8")
    s = run("axioms", ["lean", str(path)])
    found = set(re.findall(r"^MODULE (\S+)$", s, re.M))
    require(found == set(MODULES), f"Audit module mismatch: {found ^ set(MODULES)}")
    decls = {}
    for line in s.splitlines():
        if line.startswith("DECL|"):
            _, m, n, kind, deps = line.split("|", 4)
            decls[(m, n)] = kind
    total = sum(k == "theorem" for k in decls.values())
    require(total > 0 and f"AXIOMS PASS {total} theorem declarations across {len(found)} modules" in s,
            "Incomplete axiom scan. See axioms.log")
    return decls, f"Kernel axiom scan PASS for {total} theorem declarations in {len(found)} modules"


def paper(decls):
    with Path("audit/paper-ii.tsv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    cited = set()
    printed = set(re.findall(r"^#print axioms (\S+)", Path("ReconstructionAudit.lean").read_text(
        encoding="utf-8"), re.M))
    code = ["import ReconstructionAudit"]
    for row in rows:
        m, n, k = row["module"], row["name"], row["kind"]
        require(n not in cited, f"Duplicate citation {n}")
        cited.add(n)
        if k == "module":
            require(m == n and m in MODULES, f"Missing module {m}")
            continue
        require(decls.get((m, n)) == k, f"Missing {k} {n} in {m}")
        code.append("#check " + n)
        if k == "theorem":
            require(n in printed, f"Missing #print axioms for {n}")
            code.append("#print axioms " + n)
    counts = Counter(r["kind"] for r in rows)
    require(counts == {"module": 13, "type": 2, "def": 2, "theorem": 75}, str(counts))
    path = LOG / "Cited.lean"
    path.write_text("\n".join(code) + "\n", encoding="utf-8")
    reports(path, counts["theorem"])
    return f"Paper II PASS for {len(rows)} references {dict(counts)}"


def reports(path, count=None):
    if count is None:
        count = len(re.findall(r"^#print\s+axioms\s+", path.read_text(encoding="utf-8"), re.M))
    s = run(path.stem, ["lean", str(path)])
    deps = re.findall(r"depends on axioms:\s*\[([^\]]+)\]", s)
    actual = len(deps) + s.count("does not depend on any axioms")
    require(count and actual == count, f"{path}: {actual}/{count} axiom reports")
    for group in deps:
        require({a.strip() for a in group.split(",")} <= ALLOWED, group)
    return f"{path.stem} PASS for {count} axiom reports"


def replay(jobs, core):
    cfg = tomllib.loads(Path("lakefile.toml").read_text(encoding="utf-8"))
    roots = next(lib["roots"] for lib in cfg["lean_lib"] if lib["name"] == "T19")
    modules = roots if core else ["PaperBridge", "ATI.Reconstruction.ATIT19Main"]
    require(len(set(modules)) == len(modules) and len(roots) >= 51, "Unexpected replay inventory")
    label = "T19" if core else "bridges"
    env = os.environ.copy()
    if core:
        # Check the Std-only entries without Mathlib on Lean's search path.
        env["LEAN_PATH"] = str(Path(".lake/build/lib/lean").resolve())
    def check(mod):
        run("replay-" + mod, ["leanchecker", "-v", mod], env=env)
        return "PASS " + mod
    with ThreadPoolExecutor(max_workers=jobs) as pool, (LOG / ("replay-" + label + ".log")).open(
            "w", encoding="utf-8") as stream:
        for result in pool.map(check, modules):
            print(result, file=stream, flush=True)
    return f"leanchecker PASS for {label} ({len(modules)} modules)"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", help="Optional Lake package overrides for local dependencies")
    parser.add_argument("--cached", action="store_true", help="Dependencies already cached")
    parser.add_argument("--jobs", type=int, default=3, help="Concurrent leanchecker processes")
    parser.add_argument("--after-build", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not args.after_build:
        (LOG / "summary.log").write_text("Verification in progress\n", encoding="utf-8")
        print(scan(), flush=True)
        lake = ["lake"] + (["--packages=" + args.packages] if args.packages else [])
        if not args.cached:
            imports = sorted({m for f in FILES for m in re.findall(
                r"^import (Mathlib\.[\w.]+)", f.read_text(encoding="utf-8"), re.M)})
            print("Fetching the Mathlib dependency closure", flush=True)
            run("cache", lake + ["exe", "cache", "get", *imports])
        print("Building and replaying the T19 modules", flush=True)
        run("core", lake + ["build", "V3", "T19"])
        subprocess.run(lake + ["env", sys.executable, "-c",
                              "import verify; print(verify.replay(" + str(args.jobs) + ", True))"],
                       check=True)
        print("Building all default targets", flush=True)
        run("build", lake + ["build"])
        subprocess.run(lake + ["env", sys.executable, "verify.py", "--after-build",
                               "--jobs", str(args.jobs)], check=True)
        return
    results = []
    def record(message):
        results.append(message)
        print(message, flush=True)
    record(run("toolchain", ["lean", "--version"]).strip())
    require("Build completed successfully" in (LOG / "build.log").read_text(
        encoding="utf-8", errors="replace"), "No completed Lake build")
    record("lake build PASS")
    record(scan())
    for p in sorted(Path("tests").glob("check_*.py")):
        run(p.stem, [sys.executable, "-X", "utf8", str(p)])
        record(p.stem + " PASS")
    for mod in ["Audit", "ReconstructionAudit", "PaperBridge"]:
        record(reports(Path(mod + ".lean")))
    decls, status = check_all()
    record(status)
    record(paper(decls))
    print("Replaying kernel checks", flush=True)
    roots = next(lib["roots"] for lib in tomllib.loads(Path("lakefile.toml").read_text(
        encoding="utf-8"))["lean_lib"] if lib["name"] == "T19")
    require((LOG / "replay-T19.log").read_text(encoding="utf-8").splitlines()
            == ["PASS " + name for name in roots], "Incomplete T19 replay")
    record(f"leanchecker PASS for T19 ({len(roots)} modules)")
    record(replay(min(2, args.jobs), False))
    (LOG / "summary.log").write_text("\n".join(results) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
