import Formalization.Sections.All

/-!
# Codes that satisfy the hypotheses of the main theorems

Each `example` below gives concrete data for which all hypotheses of one
theorem of the paper hold together, so none of these theorems is vacuous.
The theorems named `gf5Chain_*` treat the GF(5) codes of Section 4
(Propositions 4.1 and 4.2) for every number of steps.

This file is not imported by `Formalization` and is not one of the 17
Comparator suites.  Build it with
`lake build Formalization.Verification.Examples.ConcreteCodes`.
-/

set_option autoImplicit false

namespace BuildingUpFormalization.Examples

open Components.SplitBoxed
open Components.QaryRankBoxedNormalization

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## The GF(5) chain of Section 4: `c = 2`, `ell i = (0,2)`, `a i = 3` -/

/-- The blocks `ell i = (0,2)`. -/
def gf5Ell (m : ℕ) : Fin m → SplitBlock (ZMod 5) := fun _ => head2 0 2

/-- The coefficients `a i = 3`. -/
def gf5A (m : ℕ) : Fin m → ZMod 5 := fun _ => 3

/-- The coefficients `b i j = 1` above the diagonal and `2` below it. -/
def gf5B (m : ℕ) : Fin m → Fin m → ZMod 5 := fun i j => if i < j then 1 else 2

/-- The rows with `m` non-final blocks, a generator matrix of length `2 * (m + 1)`. -/
def gf5Rows (m : ℕ) : Option (Fin m) → SplitBlockRow (ZMod 5) m :=
  splitBoxedRows 2 (gf5Ell m) (gf5A m) (gf5B m)

/-- `gf5Rows 2` is the matrix of Proposition 4.1. -/
example :
    (gf5Rows 2 (some 0) (some 0), gf5Rows 2 (some 0) (some 1), gf5Rows 2 (some 0) none) =
        (![0, 1], ![1, 2], ![0, 2]) ∧
      (gf5Rows 2 (some 1) (some 0), gf5Rows 2 (some 1) (some 1), gf5Rows 2 (some 1) none) =
        (![2, 4], ![0, 1], ![0, 2]) ∧
      (gf5Rows 2 none (some 0), gf5Rows 2 none (some 1), gf5Rows 2 none none) =
        (![3, 1], ![3, 1], ![1, 2]) := by
  decide

/-- The hypotheses of Theorem 3.12 hold for the GF(5) data, for every `m`. -/
theorem gf5Chain_hypotheses (m : ℕ) :
    (2 : ZMod 5) ^ 2 = -1 ∧
      (∀ i, dot (gf5Ell m i) (gf5Ell m i) = (-1 : ZMod 5)) ∧
      (∀ i, gf5Ell m i 0 + 2 * gf5Ell m i 1 = -2 * gf5A m i) ∧
      (∀ i j, i < j →
        2 * (gf5B m i j + gf5B m j i) + dot (gf5Ell m i) (gf5Ell m j) = 0) := by
  have hdot : dot (head2 (0 : ZMod 5) 2) (head2 0 2) = -1 := by decide
  refine ⟨by decide, fun _ => hdot, fun _ => ?_, fun i j hij => ?_⟩
  · show head2 (0 : ZMod 5) 2 0 + 2 * head2 (0 : ZMod 5) 2 1 = -2 * 3
    decide
  · have h : dot (gf5Ell m i) (gf5Ell m j) = -1 := hdot
    rw [h, gf5B, gf5B, if_pos hij, if_neg (not_lt.mpr hij.le)]
    decide

/-- Theorem 3.12 applied to the GF(5) data: for every `m` the rows generate a
self-dual code.  The cases `m = 2` and `m = 3` are the codes of Propositions
4.1 and 4.2; their minimum distances are not part of this statement. -/
theorem gf5Chain_selfDual (m : ℕ) :
    LinearIndependent (ZMod 5) (gf5Rows m) ∧
      splitBoxedRowSpace (gf5Rows m) =
        (splitBlockRowBilin (K := ZMod 5) (m := m)).orthogonal
          (splitBoxedRowSpace (gf5Rows m)) := by
  obtain ⟨hc, hnorm, hlast, hoff⟩ := gf5Chain_hypotheses m
  exact (paper_split_boxed_form_exact 2 (gf5Ell m) (gf5A m) (gf5B m)
    hc hnorm hlast hoff).2

/-- Theorem 3.12: its hypotheses hold together, with two non-final blocks. -/
example : ∃ (c : ZMod 5) (ell : Fin 2 → SplitBlock (ZMod 5)) (a : Fin 2 → ZMod 5)
    (b : Fin 2 → Fin 2 → ZMod 5),
    c ^ 2 = -1 ∧ (∀ i, dot (ell i) (ell i) = (-1 : ZMod 5)) ∧
      (∀ i, ell i 0 + c * ell i 1 = -c * a i) ∧
      (∀ i j, i < j → c * (b i j + b j i) + dot (ell i) (ell j) = 0) :=
  ⟨2, gf5Ell 2, gf5A 2, gf5B 2, gf5Chain_hypotheses 2⟩

/-- Theorem 3.13: its hypotheses hold together for the same code. -/
example : ∃ (c : ZMod 5) (ell : Fin 2 → SplitBlock (ZMod 5)) (a : Fin 2 → ZMod 5)
    (b : Fin 2 → Fin 2 → ZMod 5) (R : Option (Fin 2) → SplitBlockRow (ZMod 5) 2)
    (C : Submodule (ZMod 5) (SplitBlockRow (ZMod 5) 2)),
    c ^ 2 = -1 ∧
      C = (splitBlockRowBilin (K := ZMod 5) (m := 2)).orthogonal C ∧
      splitBoxedRowSpace R = C ∧
      R none none = isotropicLineBlock c 1 ∧
      (∀ j, R none (some j) = isotropicLineBlock c (a j)) ∧
      (∀ i, R (some i) none = ell i) ∧
      (∀ i, R (some i) (some i) = splitDiagonalBlock) ∧
      (∀ i j, i ≠ j → R (some i) (some j) = isotropicLineBlock c (b i j)) :=
  ⟨2, gf5Ell 2, gf5A 2, gf5B 2, gf5Rows 2, splitBoxedRowSpace (gf5Rows 2),
    (gf5Chain_hypotheses 2).1, (gf5Chain_selfDual 2).2, rfl, rfl, fun _ => rfl,
    fun _ => rfl, fun i => by simp [gf5Rows, splitBoxedRows],
    fun i j hij => by simp [gf5Rows, splitBoxedRows, hij]⟩

/-- Relabelling the blocks of a self-dual block code gives a self-dual block code. -/
theorem qaryBlockSelfDualCode_relabel {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (σ : ι ≃ κ) {C : Submodule K (QaryBlockRow K κ)} (hC : QaryBlockSelfDualCode C) :
    QaryBlockSelfDualCode (relabelBlockCode σ C) := by
  have key : ∀ R : QaryBlockRow K κ, R ∈ C ↔ ∀ S ∈ C, qaryBlockInner S R = 0 := by
    intro R
    conv_lhs => rw [hC]
    simp [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def]
  unfold QaryBlockSelfDualCode
  ext v
  obtain ⟨R, rfl⟩ := (blockRelabelLinearEquiv (K := K) σ).surjective v
  simp only [relabelBlockCode, LinearMap.BilinForm.mem_orthogonal_iff,
    LinearMap.BilinForm.isOrtho_def, Submodule.mem_map, LinearEquiv.coe_coe,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, qaryBlockBilin_apply, qaryBlockInner_blockRelabel]
  exact key R

/-- Theorem 3.15: its hypotheses hold together, for self-dual codes over GF(5)
of every length `2 * (m + 1)`. -/
example (m : ℕ) : ∃ (c : ZMod 5) (C : Submodule (ZMod 5) (QaryBlockRow (ZMod 5) (Fin (m + 1)))),
    c ^ 2 = -1 ∧ (2 : ZMod 5) ≠ 0 ∧ QaryBlockSelfDualCode C :=
  ⟨2, relabelBlockCode finSuccEquivLast (splitBoxedRowSpace (gf5Rows m)),
    by decide, by decide, qaryBlockSelfDualCode_relabel _ (gf5Chain_selfDual m).2⟩

/-! ## The parents of length two for Theorems 3.4 and 3.9 -/

/-- The row `(1,2)` generates a self-dual code over GF(5). -/
theorem gf5Parent_selfDual :
    paperSelfDualCode (K := ZMod 5) (rowSpace (![![1, 2]] : Fin 1 → Fin (2 * 1) → ZMod 5)) := by
  unfold paperSelfDualCode
  ext v
  simp only [rowSpace, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, dotBilin_apply,
    Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff]
  revert v
  decide

/-- Theorem 3.9: its hypotheses hold together for a code of length four over GF(5). -/
example : ∃ (x : Fin (2 * 1) → ZMod 5) (c : ZMod 5) (Y : Fin 1 → ZMod 5)
    (G : Fin 1 → Fin (2 * 1) → ZMod 5),
    c ^ 2 = -1 ∧
      paperSelfDualCode (K := ZMod 5)
        (rowSpace (Components.QaryForward.qaryAdaptedFamily x c Y G)) :=
  ⟨![0, 2], - -2, fun i => dot ![0, 2] ((![![1, 2]] : Fin 1 → Fin (2 * 1) → ZMod 5) i),
    ![![1, 2]], by decide,
    Components.QaryForward.paper_qary_kim_lee_building_up_exact (c := -2)
      (by decide) (by decide) gf5Parent_selfDual⟩

/-- The row `(1,1)` generates a self-dual code over GF(2). -/
theorem gf2Parent_selfDual :
    paperSelfDualCode (K := ZMod 2) (rowSpace (![![1, 1]] : Fin 1 → Fin (2 * 1) → ZMod 2)) := by
  unfold paperSelfDualCode
  ext v
  simp only [rowSpace, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, dotBilin_apply,
    Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff]
  revert v
  decide

/-- Theorem 3.4: its hypotheses hold together for a binary code of length four,
with the Euclidean space itself and the identity isometry. -/
example : ∃ (Bcoh : LinearMap.BilinForm (ZMod 2) (Fin (2 + 2 * 1) → ZMod 2))
    (L : Submodule (ZMod 2) (Fin (2 + 2 * 1) → ZMod 2))
    (e : (Fin (2 + 2 * 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 + 2 * 1) → ZMod 2))
    (x : Fin (2 * 1) → ZMod 2) (Y : Fin 1 → ZMod 2) (G : Fin 1 → Fin (2 * 1) → ZMod 2),
    Components.Foundations.IsFormIsometry Bcoh
        (dotBilin (K := ZMod 2) (n := 2 + 2 * 1)) e ∧
      Components.Foundations.IsSelfOrthogonal Bcoh L ∧
      L.map e.toLinearMap = rowSpace (boxedFamily x Y G) :=
  ⟨dotBilin, rowSpace (buildRowsBin ![1, 0] ![![1, 1]]), LinearEquiv.refl _ _, ![1, 0],
    fun i => dot ![1, 0] ((![![1, 1]] : Fin 1 → Fin (2 * 1) → ZMod 2) i), ![![1, 1]],
    fun _ _ => rfl,
    Components.BinaryCzKim.paper_binary_kim_building_up_exact (by decide) gf2Parent_selfDual,
    Submodule.map_id _⟩

end BuildingUpFormalization.Examples
