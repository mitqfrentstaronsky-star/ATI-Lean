# Verification · 19 December 2026

The build ran on Windows with Lean 4.35.0-rc3 and Mathlib `300d0e535721bc098547106fc297d8ba2a63f6bb`. The local verification used Lake package overrides pointing to the pinned source archives and the matching Mathlib cache. The repository retains its standard Git dependency manifest. No machine-specific paths are required by the verifier.

| Check | Result |
| --- | --- |
| Default Lake build | 2,382 jobs, successful |
| Code scan | 297 Lean files, no proof placeholders, new axioms or unsafe declarations |
| Theorem declarations, including generated helpers | 6,622 checked, 1,828 axiom-free |
| Other permitted axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Explicit axiom reports | Audit 69, ReconstructionAudit 401, PaperBridge 4 |
| [Paper II reference inventory](paper-ii.tsv) | 92 entries resolved, including 75 theorem names |
| Independent replay | 51 T19 roots without Mathlib on the search path, plus PaperBridge and ATIT19Main |
| Signal proof audit | 61 named results, 4 direct dependency checks |
| Additional regression suites | Windows and comparisons, four-cell tables, open histories, spans |

The input audit recorded 6,677 theorem declarations. All 55 removals belong to the [retired interfaces and their examples](cleanup.md). All 6,622 retained names have the same axiom sets as in the input audit. This comparison checks names and axiom usage. The main T19 signal proof, source closure, paper bridge and end-to-end theorem files also match the merged input byte for byte.

Lean emitted warnings, including linter suggestions, module-system notices and deprecated syntax. The verification did not suppress them. Run `python3 verify.py` from the repository root to generate the full logs in `.lake/verification/`.
