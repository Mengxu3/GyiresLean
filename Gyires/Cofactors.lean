import Gyires.Stability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Cofactor calculus on arbitrary row and column sets. -/
open Finset
noncomputable section
namespace Gyires.Minors
variable {α : Type*} [DecidableEq α] {R C : Finset α} {i j : α}
variable {A : α → α → ℝ}

def mass (A : α → α → ℝ) (R C : Finset α) :=
  ∑ i ∈ R, ∑ j ∈ C, per A (R.erase i) (C.erase j)
def score (A : α → α → ℝ) (R C : Finset α) := mass A R C / per A R C

lemma mass_flip (A : α → α → ℝ) (R C : Finset α) :
    mass (flip A) C R = mass A R C := by
  unfold mass; simp only [transpose]; rw [sum_comm]

lemma score_flip (A : α → α → ℝ) (R C : Finset α) :
    score (flip A) C R = score A R C := by rw [score,score,mass_flip,transpose]

lemma mass_row (A : α → α → ℝ) (hi : i ∈ R) (C : Finset α) :
    mass A R C = ∑ j ∈ C, (per A (R.erase i) (C.erase j) +
      A i j * mass A (R.erase i) (C.erase j)) := by
  rw [sum_add_distrib,mass,← add_sum_erase _ _ hi]
  congr 1
  simp only [mass,mul_sum]
  rw [sum_comm (s := C) (t := R.erase i)]
  refine sum_congr rfl fun a ha => ?_
  have hia : i ∈ R.erase a := mem_erase.mpr ⟨(mem_erase.mp ha).1.symm,hi⟩
  simp_rw [row A hia,erase_right_comm (s := R) (a := a) (b := i)]
  rw [sum_comm' (t' := C) (s' := fun j => C.erase j) (by
    intro x y; simp [and_left_comm,and_assoc,ne_comm])]
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by rw [erase_right_comm (s := C)]

lemma mass_col (A : α → α → ℝ) (R : Finset α) (hj : j ∈ C) :
    mass A R C = ∑ i ∈ R, (per A (R.erase i) (C.erase j) +
      A i j * mass A (R.erase i) (C.erase j)) := by
  rw [← mass_flip A,mass_row _ hj]
  simp only [transpose,mass_flip,flip]

lemma per_pos (hs : R.card = C.card) (hp : ∀ i ∈ R, ∀ j ∈ C, 0 < A i j) :
    0 < per A R C :=
  sum_pos (fun e _ => prod_pos fun i _ => hp _ i.property _ (e i).property)
    ⟨Finset.equivOfCardEq hs,mem_univ _⟩

lemma per_nn (hp : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ A i j) : 0 ≤ per A R C :=
  sum_nonneg (fun e _ => prod_nonneg fun i _ => hp _ i.property _ (e i).property)

lemma score_nn (hp : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ A i j) : 0 ≤ score A R C :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    per_nn fun _ ha _ hb => hp _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2) (per_nn hp)

lemma euler (A : α → α → ℝ) (R C : Finset α) :
    (∑ i ∈ R, ∑ j ∈ C, A i j * per A (R.erase i) (C.erase j)) = R.card * per A R C := by
  rw [sum_congr rfl (fun _ hi => (row A hi C).symm),sum_const,nsmul_eq_mul]

lemma small_score (hs : R.card = C.card) (hp : ∀ i ∈ R, ∀ j ∈ C, 0 < A i j)
    (hu : ∀ i ∈ R, ∀ j ∈ C, A i j ≤ 1) : R.card ≤ score A R C := by
  rw [score,le_div_iff₀ (per_pos hs hp),← euler]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_of_le_one_left
    (per_nn fun _ ha _ hb => (hp _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2).le) (hu i hi j hj)

lemma diff (A : α → α → ℝ) (R C : Finset α) :
    HasDerivAt (fun t : ℝ => per (fun i j => A i j + t) R C) (mass A R C) 0 := by
  induction R using Finset.strongInductionOn generalizing C with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · rcases C.eq_empty_or_nonempty with rfl|hc
      · simpa [mass] using hasDerivAt_const (0:ℝ) (1:ℝ)
      simp only [rect _ (ne_of_lt (show (∅:Finset α).card < C.card from card_pos.mpr hc)),
        mass,sum_empty]
      exact hasDerivAt_const _ _
    simp_rw [row (fun a b => A a b + _) hi,mass_row A hi C]
    apply HasDerivAt.fun_sum
    intro j _
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (A i j)).fun_mul
      (ih (R.erase i) (erase_ssubset hi) (C.erase j)))

theorem log_deriv (hs : R.card = C.card) (hp : ∀ i ∈ R, ∀ j ∈ C, 0 < A i j) :
    HasDerivAt (fun t : ℝ => Real.log (per (fun i j => A i j + t) R C)) (score A R C) 0 := by
  simpa [score] using (diff A R C).log (by simpa using (per_pos hs hp).ne')

def along (A : α → α → ℝ) (t : ℝ) (i j : α) : ℂ := A i j + (t:ℂ)*Complex.I

@[simp] lemma along_zero (A : α → α → ℝ) (R C : Finset α) :
    per (along A 0) R C = Complex.ofReal (per A R C) := by simp [along,per]

lemma diffI (A : α → α → ℝ) (R C : Finset α) :
    HasDerivAt (fun t : ℝ => per (along A t) R C) ((mass A R C:ℂ)*Complex.I) 0 := by
  induction R using Finset.strongInductionOn generalizing C with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · rcases C.eq_empty_or_nonempty with rfl|hc
      · simpa [mass] using hasDerivAt_const (0:ℝ) (1:ℂ)
      simp only [rect _ (ne_of_lt (show (∅:Finset α).card < C.card from card_pos.mpr hc)),
        mass,sum_empty,Complex.ofReal_zero,zero_mul]
      exact hasDerivAt_const _ _
    simp_rw [row (along A _) hi,mass_row A hi C,Complex.ofReal_sum,sum_mul]
    apply HasDerivAt.fun_sum
    intro j _
    have hf : HasDerivAt (fun t => along A t i j) Complex.I 0 := by
      simpa [along] using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const
        Complex.I).const_add (A i j:ℂ)
    convert hf.fun_mul (ih (R.erase i) (erase_ssubset hi) (C.erase j)) using 1
    rw [along_zero]
    simp [along]; ring

end Gyires.Minors
