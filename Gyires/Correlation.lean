import Gyires.Deletion
import Gyires.Perturbation
import Mathlib.Analysis.Matrix.Order

/-! # Lemma 8.1, for arbitrary correlation matrices -/
open Finset Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α] {U : Finset α}

def complexRatio (A : Matrix α α ℂ) (U : Finset α) : ℂ :=
  (∏ i ∈ U, principal A (U.erase i)) / principal A U ^ (U.card-1)

theorem diagonal_scaling_complex [Fintype α] (A : Matrix α α ℂ) (v : α → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    complexRatio (diagonal v * A * (diagonal v)ᴴ) U = complexRatio A U := by
  have he : diagonal v * A * (diagonal v)ᴴ = twoSided A v (fun j => star (v j)) := by
    have ht : (diagonal v)ᴴ = diagonal (fun j => star (v j)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [conjTranspose_apply,diagonal_apply_ne _ hij,diagonal_apply_ne _ (Ne.symm hij)]
    rw [ht]
    ext i j
    rw [mul_diagonal,diagonal_mul]
    unfold twoSided
    simp [mul_right_comm]
  have hp : (∏ i ∈ U, ∏ j ∈ U.erase i, v j * star (v j)) =
      (∏ j ∈ U, v j * star (v j)) ^ (U.card-1) := by
    have h := congrArg Complex.ofReal (prod_erase_all U (fun j => Complex.normSq (v j)))
    simpa only [Complex.ofReal_prod,Complex.ofReal_pow,Complex.star_def,Complex.mul_conj]
      using h
  rw [he]
  unfold complexRatio
  simp_rw [twoSided_per]
  rw [prod_mul_distrib,hp,mul_pow,mul_div_mul_left _ _
    (pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hv i) (star_ne_zero.mpr (hv i))))]

theorem gram_minor_one {β : Type*} [Fintype β] (u : α → β → ℂ)
    (hu : ∀ i, Words.dot (u i) (u i) = 1) :
    MinorBound (Words.gram u) (fun _ => 1) U := by
  intro W h
  simp only [prod_const_one,mul_one]
  suffices ∀ T : Finset α, realPer (Words.gram u) W ≤ realPer (Words.gram u) (W ∪ T) by
    simpa only [union_eq_right.mpr h] using this U
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [union_insert]
    by_cases hn : i ∈ W ∪ T
    · simpa only [insert_eq_of_mem hn] using ih
    have hh := (Words.gram_bounds u (mem_insert_self i (W ∪ T)) (hu i)).1
    rw [erase_insert hn] at hh
    exact ih.trans hh

theorem correlation_repr [Fintype α] {M : Matrix α α ℂ}
    (hp : M.PosSemidef) (hd : ∀ i, M i i = 1) :
    ∃ u : α → α → ℂ, M = Words.gram u ∧ ∀ i, Words.dot (u i) (u i) = 1 := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  let u : α → α → ℂ := fun i j => star (B j i)
  have he : M = Words.gram u := by
    rw [hB,star_eq_conjTranspose]
    ext i j
    simp [Matrix.mul_apply,Words.gram,Words.dot,u]
  exact ⟨u,he,fun i => by rw [he] at hd; exact hd i⟩

theorem correlation_perturbation [Fintype α] {M : Matrix α α ℂ}
    (hp : M.PosSemidef) (hd : ∀ i, M i i = 1) {t : ℝ} (ht : 0 ≤ t) (hn : 2 ≤ U.card) :
    ratio (realPer M) U / (1+t)^(U.card*(U.card-1)) ≤
    ratio (realPer (M + (t:ℂ) • (1:Matrix α α ℂ))) U := by
  obtain ⟨u,rfl,hu⟩ := correlation_repr hp hd
  have hpos : Positive U (realPer (Words.gram u)) := fun S _ _ => Words.gram_unit_pos u hu S
  have he := perturbation_ratio hpos (fun _ => zero_le_one) (gram_minor_one u hu) ht hn
  simpa only [shift,mul_one,smul_one_eq_diagonal] using he

end Gyires
