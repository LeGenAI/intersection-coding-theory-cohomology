# Verification report

Formal verification of the paper *Formalizing building-up constructions of self-dual codes through isotropic lines in
Lean* (J.-H. Baek and J.-L. Kim, [arXiv:2604.08485](https://arxiv.org/abs/2604.08485)).
[`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) maps the results of the paper to the Lean files.

## Summary

The Linux replay of 2026-12-08 (UTC; [receipt](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/README.md)) checks the 17 Comparator suites with
129 declarations that the paper describes. It used Lean `v4.29.0-rc6`
and Mathlib `1f3cdaa`, with NanoDA disabled, so that every proof is replayed by Lean's default kernel.
Every suite passed: its log ends with `Your solution is okay!` at the line given below. The receipt's `summary.json`
records the SHA-256 hashes of its 111 input files (the Lean sources, the suites, the build files, the runner and the
application data) and that they were unchanged after the run. The same files are in this repository with the same
hashes ([`SHA256SUMS`](SHA256SUMS); `shasum -a 256 -c SHA256SUMS` checks a copy).

| suite | declarations | paper | result |
|---|---:|---|---|
| `BinaryCzKim` | 18 | Theorem 3.4 | PASS ([line 800](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-BinaryCzKim.log#L800)) |
| `BinaryRankOneNormalization` | 1 | binary normalization interface | PASS ([line 1015](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-BinaryRankOneNormalization.log#L1015)) |
| `BinaryTwoCoordinateReduction` | 3 | binary two-coordinate reduction | PASS ([line 800](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-BinaryTwoCoordinateReduction.log#L800)) |
| `ConditionalBoxed` | 1 | Theorem 3.13 | PASS ([line 783](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-ConditionalBoxed.log#L783)) |
| `Foundations` | 22 | Definitions 2.1–2.2, Proposition 2.1 | PASS ([line 804](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-Foundations.log#L804)) |
| `NormForm` | 9 | Propositions 2.2–2.3 | PASS ([line 791](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-NormForm.log#L791)) |
| `PermutationEquivalence` | 5 | Definition 2.3 | PASS ([line 787](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-PermutationEquivalence.log#L787)) |
| `QaryEquivalence` | 1 | Theorem 3.9 | PASS ([line 783](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-QaryEquivalence.log#L783)) |
| `QaryForward` | 21 | Theorem 3.9 | PASS ([line 803](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-QaryForward.log#L803)) |
| `QaryRankBoxedNormalization` | 2 | Theorem 3.15 | PASS ([line 815](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-QaryRankBoxedNormalization.log#L815)) |
| `RankBoxedExtension` | 2 | rank-boxed restriction and extension | PASS ([line 942](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-RankBoxedExtension.log#L942)) |
| `RankBoxedStructure` | 4 | Theorem 3.15 | PASS ([line 805](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-RankBoxedStructure.log#L805)) |
| `RepeatedBox` | 9 | repeated boxed steps | PASS ([line 953](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-RepeatedBox.log#L953)) |
| `RepeatedStep` | 4 | repeated building-up steps | PASS ([line 786](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-RepeatedStep.log#L786)) |
| `SplitBoxed` | 12 | Theorem 3.12 | PASS ([line 794](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-SplitBoxed.log#L794)) |
| `SplitBoxedOrthogonality` | 12 | Theorem 3.12 | PASS ([line 794](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-SplitBoxedOrthogonality.log#L794)) |
| `SplitFormTransport` | 3 | Propositions 2.2–2.3 | PASS ([line 789](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/comparator-SplitFormTransport.log#L789)) |
| **total** | **129** | | **all PASS** |

## `lake build` and the Comparator

`lake build` checks that the sources compile. The Comparator also checks that each proved declaration has exactly the
statement in its Challenge file (`Formalization/Verification/Comparator/*Challenge.lean`), written separately, and that
its proof, replayed in the Lean kernel, uses only the axioms its suite permits. The runner also scans the
53 files of the Solutions' import closure for `sorry`, `admit`, `axiom`, `sorryAx`, `native_decide` and
`implemented_by` (none occurs) and checks that no Solution imports a Challenge.

## Axioms

All 129 declarations depend on no axiom other than `propext`, `Classical.choice` and `Quot.sound`
(126 use all three, 3 use fewer; [`axioms.log`](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/axioms.log), also in `summary.json`). The formalisation declares no axiom.

## Not checked by Lean

- The cited theorems of Kim (Theorem 3.1), Chinburg–Zhang (Theorem 3.3) and Kim–Lee (Theorems 3.6 and 3.8) are not
  formalised. They are not Lean axioms either: no declaration depends on an axiom other than the three above.
- The examples of Section 4 (Propositions 4.1–4.6), with their minimum distances and weight distributions, are
  computations, checked by `Formalization/Verification/Examples/check_applications.py` and
  `check_gf13_repeated_lineage.py` ([`applications.log`](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/applications.log),
  [`gf13-repeated-lineage.log`](Formalization/Verification/Comparator/receipts/2026-12-08-afm-revision-129/gf13-repeated-lineage.log)); see
  [`Formalization/Verification/Examples/README.md`](Formalization/Verification/Examples/README.md).

## Reproduce

```sh
lake exe cache get
lake build
python3 comparator/verify_manuscript.py --output tmp/local-check
```

The last command builds the Solutions, scans them, prints the axioms of all 129 declarations and reruns
the computations of Section 4. On Linux, with the [Comparator](https://github.com/leanprover/comparator) binaries,
it also replays the 17 suites:

```sh
python3 comparator/verify_manuscript.py --output linux-check \
  --comparator /path/to/comparator --lean4export /path/to/lean4export --landrun /path/to/landrun
```

The runner refuses binaries other than those of the receipt: comparator `1b7b27b0233fd75672eeb777fec1c35257f1fb111acbb9cbcb2d0674a7b2c154`, lean4export
`293e221ed1b515de1aeaf06d2fe8f3f919f0b75f1e4d3b228f43f53d576501ea`, landrun `6ada66a06669e8994e174a7271af2db636308e55a0d6ec896cc7d326b46727f6` (SHA-256). See [`BUILD.md`](BUILD.md).

## Earlier receipt

[`receipts/2026-08-28-afm-revision-181`](Formalization/Verification/Comparator/receipts/2026-08-28-afm-revision-181/)
is the replay of an earlier development snapshot with 19 suites and 181 declarations. Its sources differ from those of
this repository; it is kept as a record.
