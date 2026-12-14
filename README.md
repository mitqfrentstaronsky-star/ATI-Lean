# ATI Lean — Formalization

Lean formalization accompanying ATI Papers I–III. The entry point is `ATI.lean`. See [Full amount first](FULL_AMOUNT_FIRST.md) for the proof chain and theorem names.

## Reproduce the build and audit

The toolchain is pinned to **Lean v4.35.0-rc3**, a Lean release candidate, in [lean-toolchain](lean-toolchain). With Elan and Git installed, run these commands from the repository root:

```sh
lake exe cache get
lake build
lake env lean ReconstructionAudit.lean
grep -rn "sorry" ATI/ --include='*.lean'
```

[ReconstructionAudit.lean](ReconstructionAudit.lean) prints the axiom dependencies of each cited theorem included in the audit. This snapshot built with 2,246 jobs and zero errors. Its audit contains 365 checks, of which 271 report dependencies drawn from `propext`, `Classical.choice`, and `Quot.sound`. The other 94 are axiom-free. See the [audit output](audit.log) and [build log](lake-build.log). A grep exit status of 1 indicates no matches.

## Paper II and Lean modules

| Paper II topic | Lean module |
| --- | --- |
| Joint evaluation and choice, L-FIX | [ATIEvalFixedPoint](ATI/Reconstruction/ATIEvalFixedPoint.lean) |
| Reality-respecting solutions and positivity, L-FIX and L-POS | [ATIRespectsReality](ATI/Reconstruction/ATIRespectsReality.lean) |
| Common full amount and the expected purpose quantity | [ATICommonFullAmount](ATI/Reconstruction/ATICommonFullAmount.lean) |
| Branchwise full amount and the joint-system maximum, D10a and L-JS | [ATIFullAmountFirst](ATI/Reconstruction/ATIFullAmountFirst.lean) |

The `PicksMinUnrealized` predicate encodes the D7 choice condition used for P*: the choice function selects a means with minimum expected unrealized quantity among feasible alternatives. The separate `hpick` hypothesis states that the selected means is feasible. The construction of `expectedQ` for P* specializes the purpose-quantity readout to χ ≡ 1, so the branch readout is meaning quantity in its evaluation window.

Dated working notes are in [archive/](archive/). They describe earlier stages of the formalization.
