# Building-up self-dual codes

Formal proofs and reproducible computations for
[*Formalizing building-up constructions of self-dual codes through isotropic lines in Lean*](https://arxiv.org/abs/2604.08485).

[![Paperlane Lean: builds](https://pragyaangaur.dev/Paperlane/lean/LeGenAI/intersection-coding-theory-cohomology.svg)](https://pragyaangaur.dev/Paperlane/lean/LeGenAI/intersection-coding-theory-cohomology.html)
[![cLEANsheet Verified: Gold](https://img.shields.io/badge/cLEANsheet_Verified-Gold-D4AF37?style=flat-square)](https://anrgusc.github.io/cLEANsheet/?repo=LeGenAI%2Fintersection-coding-theory-cohomology&ref=1614f147938d5514cfb58ce666aa6ca2171c04ab&arxiv=2604.08485)

<p align="center">
  <img src="assets/gf5-building-up.gif" width="960" alt="The paper's exact GF(5) block matrices grow from a self-dual [4,2,2] code to [6,3,4] and [8,4,4]; each new matrix retains its parent in the lower-right blocks.">
</p>

<p align="center"><sub>The actual matrices from Propositions 4.1–4.2, animated one coordinate pair at a time. <a href="assets/render_gf5_chain.py">Animation source</a>.</sub></p>

## Read the construction

Over $\mathbb F_5$, the choice $c=2$ satisfies $c^2=-1$. The paper's split boxed construction adds **one generator row and two coordinates** at each step. In the animation, each cell is a pair of field elements. The lower-right blocks stay exactly the same:

$$
M_2\;[4,2,2]
\quad\longrightarrow\quad
M_3\;[6,3,4]
\quad\longrightarrow\quad
M_4\;[8,4,4].
$$

Delete the first block row and first coordinate pair of $M_4$ to recover $M_3$; repeat to recover $M_2$. The [example data](Formalization/Verification/Examples/applications.json), [checked matrices and weight distributions](Formalization/Verification/Examples/applications_results.json), and [verification script](Formalization/Verification/Examples/check_applications.py) make this chain reproducible.

## Explore the evidence

- **Formal proofs:** [section entry points](Formalization/Sections/All.lean) and the [paper-to-Lean map](ARTIFACT_MAP.md).
- **Verification report:** [VERIFICATION.md](VERIFICATION.md): the Linux Comparator replay of 17 suites with 129 declarations, their axioms, what Lean does not check, and links to the lines of the logs.
- **Independent replay:** [17 Challenge/Solution suites, 129 declarations, and their Linux receipt](Formalization/Verification/Comparator/RESULTS.md).
- **Independent build check:** [Paperlane](https://pragyaangaur.dev/Paperlane/lean/LeGenAI/intersection-coding-theory-cohomology.html) rebuilds the default branch from a clean clone with `lake build`, counts `sorry` and lists the axioms of every theorem (the first badge above). It does not compare the Lean statements with the paper; the Comparator replay in [VERIFICATION.md](VERIFICATION.md) does.
- **Second build check:** [cLEANsheet](https://anrgusc.github.io/cLEANsheet/?repo=LeGenAI%2Fintersection-coding-theory-cohomology&ref=1614f147938d5514cfb58ce666aa6ca2171c04ab&arxiv=2604.08485) built commit `1614f14` offline in a clean environment and found only the standard Lean axioms (the second badge above). Commit `333da97` adds the examples and the table below and changes no existing Lean file; its [static check](https://anrgusc.github.io/cLEANsheet/?repo=LeGenAI%2Fintersection-coding-theory-cohomology&ref=333da972b5ceb2a3f56e30368245ee71b451bd2f&arxiv=2604.08485) reports no warnings. cLEANsheet does not compare the Lean statements with the paper either.
- **Hypotheses checked on examples:** [ConcreteCodes.lean](Formalization/Verification/Examples/ConcreteCodes.lean) gives concrete codes that satisfy all hypotheses of the Lean statements of Theorems 3.4, 3.9, 3.12, 3.13 and 3.15, so none of these statements is vacuous.
- **Finite examples:** [GF(5) and GF(13) checks](Formalization/Verification/Examples/README.md), including the [repeated GF(13) certificate](Formalization/Verification/Examples/certificates/gf13-repeated-lineage.json).

## Paper and Lean

| Paper | Lean declaration | File |
|---|---|---|
| Definition 2.1 | `paperSelfDualCode` | [SubmittedBaseline.lean](Formalization/Archive/SubmittedBaseline.lean#L231) |
| Definition 2.2 | `paperLagrangianSubspace` | [SubmittedBaseline.lean](Formalization/Archive/SubmittedBaseline.lean#L234) |
| Proposition 2.1 | `paper_systematic_form_criterion_exact` | [Foundations.lean](Formalization/Components/Foundations.lean#L227) |
| Definition 2.3 | `CodeEquiv` | [SubmittedBaseline.lean](Formalization/Archive/SubmittedBaseline.lean#L2291) |
| Proposition 2.2 | `paper_split_consequences_exact` | [NormForm.lean](Formalization/Components/NormForm.lean#L156) |
| Proposition 2.3 | `paper_euclidean_plane_hyperbolic_basis_exact` | [NormForm.lean](Formalization/Components/NormForm.lean#L170) |
| Theorem 3.4 | `paper_binary_cz_kim_corrected` | [BinaryCzKim.lean](Formalization/Components/BinaryCzKim.lean#L217) |
| Theorem 3.9, reduction | `paper_qary_adapted_reduction` | [QaryForward.lean](Formalization/Components/QaryForward.lean#L256) |
| Theorem 3.9, extension | `paper_qary_kim_lee_building_up_exact` | [QaryForward.lean](Formalization/Components/QaryForward.lean#L83) |
| Theorem 3.12 | `paper_split_boxed_form_exact` | [SplitBoxedOrthogonality.lean](Formalization/Components/SplitBoxedOrthogonality.lean#L233) |
| Theorem 3.13 | `paper_conditional_boxed_normalization_exact` | [ConditionalBoxed.lean](Formalization/Components/ConditionalBoxed.lean#L11) |
| Theorem 3.15, existence | `every_qary_selfDualCode_has_rankBoxed_normalForm` | [QaryRankBoxedNormalization.lean](Formalization/Components/QaryRankBoxedNormalization.lean#L246) |
| Theorem 3.15, converse | `paperRankBoxedRows_forward_selfDual` | [RankBoxedConstruction.lean](Formalization/Components/RankBoxedConstruction.lean#L605) |
| Proposition 4.1, self-duality | `gf5Chain_selfDual` | [ConcreteCodes.lean](Formalization/Verification/Examples/ConcreteCodes.lean#L68) |
| Proposition 4.2, self-duality | `gf5Chain_selfDual` | [ConcreteCodes.lean](Formalization/Verification/Examples/ConcreteCodes.lean#L68) |

[ARTIFACT_MAP.md](ARTIFACT_MAP.md) lists the supporting declarations of each result.

## Scope and limitations

The theorems that the paper cites from Kim, Chinburg–Zhang and Kim–Lee (Theorems 3.1–3.3, 3.6 and 3.8) are not claimed as formalized here, and no Lean axiom stands for them. The minimum distances and weight distributions of Section 4 are computed in Python, not proved in Lean. [VERIFICATION.md](VERIFICATION.md) gives the details.

## Reproduce

```sh
lake exe cache get
lake build
python3 comparator/verify_manuscript.py --output tmp/local-check
```

See [BUILD.md](BUILD.md) for the pinned environment and full Comparator replay.

## Use of AI tools

As the paper states, Claude Code and Codex were used to draft and repair Lean proofs, to search Mathlib and to reorganize modules, and the AXLE API to check files. Part of the development was written by the authors directly. The authors fixed the definitions and the Lean statements, revised the drafts and take full responsibility for the formalization.

## Licence

Apache License 2.0 ([LICENSE](LICENSE)).
