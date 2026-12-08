# Manuscript verification results

**PASS: focused local audit of 17 suites / 129 exact goals.**

The v7 AFM revision snapshot was audited locally on 2026-09-05. Every retained
Challenge/Solution suite passed Lean's default kernel together with the
production-token scan, full transitive-axiom audit, and the two application
computations retained in Section 4.

The earlier complete Linux replay of the broader pre-v6 inventory is retained
for provenance at
[`receipts/2026-08-28-afm-revision-181`](receipts/2026-08-28-afm-revision-181/README.md).
It records an earlier development snapshot and is not the acceptance receipt
for the focused 129-goal inventory.

## Exact inventory

| Suite | Goals | Linux Comparator / default kernel |
|---|---:|---|
| BinaryCzKim | 18 | PASS / accepted |
| BinaryRankOneNormalization | 1 | PASS / accepted |
| BinaryTwoCoordinateReduction | 3 | PASS / accepted |
| ConditionalBoxed | 1 | PASS / accepted |
| Foundations | 22 | PASS / accepted |
| NormForm | 9 | PASS / accepted |
| PermutationEquivalence | 5 | PASS / accepted |
| QaryEquivalence | 1 | PASS / accepted |
| QaryForward | 21 | PASS / accepted |
| QaryRankBoxedNormalization | 2 | PASS / accepted |
| RankBoxedExtension | 2 | PASS / accepted |
| RankBoxedStructure | 4 | PASS / accepted |
| RepeatedBox | 9 | PASS / accepted |
| RepeatedStep | 4 | PASS / accepted |
| SplitBoxed | 12 | PASS / accepted |
| SplitBoxedOrthogonality | 12 | PASS / accepted |
| SplitFormTransport | 3 | PASS / accepted |
| **Total** | **129** | **All accepted** |

## Trust boundary

- Lean `v4.29.0-rc6`; Mathlib
  `1f3cdaa7a7f82a2e521d285b11e261110e1e1962`.
- The 59 production dependency files contain no forbidden proof token.
- No Solution imports a Challenge; NanoDA is disabled.
- All exact goals depend only on `propext`, `Quot.sound`, and
  `Classical.choice`.
- Comparator SHA-256:
  `1b7b27b0233fd75672eeb777fec1c35257f1fb111acbb9cbcb2d0674a7b2c154`.
- lean4export SHA-256:
  `293e221ed1b515de1aeaf06d2fe8f3f919f0b75f1e4d3b228f43f53d576501ea`.
- landrun SHA-256:
  `6ada66a06669e8994e174a7271af2db636308e55a0d6ec896cc7d326b46727f6`.

The Chinburg--Zhang arithmetic existence theorem and the finite distance
enumerations remain explicit mathematical and computational inputs. The
focused 129-goal inventory is exactly the formalization supporting the revised
manuscript.
