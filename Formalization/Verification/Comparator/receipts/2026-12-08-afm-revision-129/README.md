# Linux Comparator replay of 2026-12-08 (UTC)

This directory records the replay of this repository's 17 Comparator suites on Linux, from 2026-12-08 15:57:53 to 2026-12-08 16:04:21 UTC,
by `python3 comparator/verify_manuscript.py --output ... --comparator ... --lean4export ... --landrun ...`.

- `summary.json`: status, start and end time, the SHA-256 hashes of the 111 input files (the Lean closure of the
  Solutions, Challenges and `Formalization`, the JSON suites, the build files, the runner and the application data),
  the dependency revisions, the tool hashes, every step with its exit code and the hash of its log, and the
  `#print axioms` report of each of the 129 declarations. `inputs_unchanged` is true: the inputs had the
  same hashes after the run.
- `lean-version.log`: Lean (version 4.29.0-rc6, x86_64-unknown-linux-gnu, commit 00659f8e6071d7e46131ed643bf8003b99b044e9, Release)
- `build.log`: `lake build Formalization.Sections.All` and the 17 Solutions.
- `comparator-*.log`: one per suite; each ends with Lean's default-kernel acceptance and `Your solution is okay!`.
- `axioms.log`: the `#print axioms` output for the 129 declarations.
- `applications.log`, `gf13-repeated-lineage.log`: the computations of Section 4 (Propositions 4.1–4.6).

| suite | declarations | Comparator log |
|---|---:|---|
| `BinaryCzKim` | 18 | [`comparator-BinaryCzKim.log`](comparator-BinaryCzKim.log#L800) (line 800) |
| `BinaryRankOneNormalization` | 1 | [`comparator-BinaryRankOneNormalization.log`](comparator-BinaryRankOneNormalization.log#L1015) (line 1015) |
| `BinaryTwoCoordinateReduction` | 3 | [`comparator-BinaryTwoCoordinateReduction.log`](comparator-BinaryTwoCoordinateReduction.log#L800) (line 800) |
| `ConditionalBoxed` | 1 | [`comparator-ConditionalBoxed.log`](comparator-ConditionalBoxed.log#L783) (line 783) |
| `Foundations` | 22 | [`comparator-Foundations.log`](comparator-Foundations.log#L804) (line 804) |
| `NormForm` | 9 | [`comparator-NormForm.log`](comparator-NormForm.log#L791) (line 791) |
| `PermutationEquivalence` | 5 | [`comparator-PermutationEquivalence.log`](comparator-PermutationEquivalence.log#L787) (line 787) |
| `QaryEquivalence` | 1 | [`comparator-QaryEquivalence.log`](comparator-QaryEquivalence.log#L783) (line 783) |
| `QaryForward` | 21 | [`comparator-QaryForward.log`](comparator-QaryForward.log#L803) (line 803) |
| `QaryRankBoxedNormalization` | 2 | [`comparator-QaryRankBoxedNormalization.log`](comparator-QaryRankBoxedNormalization.log#L815) (line 815) |
| `RankBoxedExtension` | 2 | [`comparator-RankBoxedExtension.log`](comparator-RankBoxedExtension.log#L942) (line 942) |
| `RankBoxedStructure` | 4 | [`comparator-RankBoxedStructure.log`](comparator-RankBoxedStructure.log#L805) (line 805) |
| `RepeatedBox` | 9 | [`comparator-RepeatedBox.log`](comparator-RepeatedBox.log#L953) (line 953) |
| `RepeatedStep` | 4 | [`comparator-RepeatedStep.log`](comparator-RepeatedStep.log#L786) (line 786) |
| `SplitBoxed` | 12 | [`comparator-SplitBoxed.log`](comparator-SplitBoxed.log#L794) (line 794) |
| `SplitBoxedOrthogonality` | 12 | [`comparator-SplitBoxedOrthogonality.log`](comparator-SplitBoxedOrthogonality.log#L794) (line 794) |
| `SplitFormTransport` | 3 | [`comparator-SplitFormTransport.log`](comparator-SplitFormTransport.log#L789) (line 789) |
