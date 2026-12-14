import Gyires.GramBound

/-! # The complex principal permanents used in the counterexample are positive real numbers. -/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α] {m D : ℝ}

lemma principal_shift_real (a : α → ℂ) (D : ℝ) (d : α → ℝ) (t : ℝ) (S : Finset α) :
    principal (shift (gram2 a D) d t) S = (realPer (shift (gram2 a D) d t) S : ℂ) := by
  rw [shifted_expansion,shift,diagonal_expansion,Complex.ofReal_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [realPer,gram2_permanent, Complex.ofReal_re,← Complex.ofReal_prod,prod_mul_distrib,prod_const,
    ← Complex.ofReal_mul]
  congr 1
  ring

lemma target_real (a : α → ℂ) (D : ℝ) (hm : 0 < m) (S : Finset α) :
    principal (target a D m) S = (realPer (target a D m) S : ℂ) := by
  rw [target_shift a D hm,scalar_per]
  let B := shift (gram2 a D) (diagonal2 a D) m⁻¹
  have he : m • B = twoSided B (fun _ => (m:ℂ)) (fun _ => 1) := by
    ext i j
    simp [twoSided,Complex.real_smul]
  change principal (m • B) S = _
  rw [he,twoSided_per,show principal B S = (realPer B S:ℂ) from
    principal_shift_real a D _ _ S,Complex.ofReal_mul,Complex.ofReal_prod]
  simp [B]

lemma target_pos (a : α → ℂ) (hd : 0 < D) (hm : 0 < m) (S : Finset α) :
    0 < realPer (target a D m) S := by
  rcases eq_empty_or_nonempty S with h|he
  · simp [h,realPer_empty]
  rw [target_shift a D hm,scalar_per]
  have hp := gram2_positive (U := S) a hd
  exact mul_pos (prod_pos fun _ _ => hm) ((hp S (Subset.refl S) he).trans_le
    (shift_lower hp (fun i => (diagonal2_pos a hd i).le) (by positivity) (Subset.refl S)))

theorem target_principals (a : α → ℂ) (hd : 0 < D) (hm : 0 < m) (S : Finset α) :
    ∃ p : ℝ, 0 < p ∧ principal (target a D m) S = (p:ℂ) :=
  ⟨_, target_pos a hd hm S, target_real a D hm S⟩

end Gyires
