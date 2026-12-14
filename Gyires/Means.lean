import Gyires.Monotone
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # Sums and the two harmonic functionals (Corollary 3.3) -/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} {U : Finset α}

def entrySum (A : Matrix α α ℝ) (S : Finset α) := ∑ i ∈ S, ∑ j ∈ S, A i j
def diagSum (v : α → ℝ) (S : Finset α) := ∑ i ∈ S, v i
def harmonic (D : System α) (S : Finset α) := (S.card : ℝ) / D S

theorem diagSum_data {v : α → ℝ} (hv : ∀ i, 0 < v i) :
    Positive U (diagSum v) ∧ Rises U (diagSum v) := by
  exact ⟨fun _ _ hs => sum_pos (fun i _ => hv i) hs, fun _ _ _ h _ =>
    sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (hv i).le)⟩

theorem entrySum_data {A : Matrix α α ℝ} (h : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < A i i) :
    Positive U (entrySum A) ∧ Rises U (entrySum A) := by
  constructor
  · intro S _ hs
    exact sum_pos (fun i hi => sum_pos' (fun j _ => h i j) ⟨i,hi,hd i⟩) hs
  · intro S T _ hst _
    unfold entrySum
    exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hst
      fun j _ _ => h i j).trans (sum_le_sum_of_subset_of_nonneg hst
        fun i _ _ => sum_nonneg fun j _ => h i j)

variable [DecidableEq α] {D : System α}

lemma sum_removed (S : Finset α) (v : α → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, v j) = ((S.card : ℝ) - 1) * ∑ i ∈ S, v i := by
  rw [sum_congr rfl (g := fun i => (∑ j ∈ S, v j) - v i)
      (fun _ hi => sum_erase_eq_sub hi),sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

omit [DecidableEq α] in
lemma harmonic_pos (hD : Positive U D) : Positive U (harmonic D) := by
  intro S hs he
  exact div_pos (by exact_mod_cast card_pos.mpr he) (hD S hs he)

/- AM–GM in logarithmic form. -/
omit [DecidableEq α] in
lemma log_avg {S : Finset α} {z : α → ℝ} (hp : ∀ i ∈ S, 0 < z i)
    (hs : (∑ i ∈ S, z i) ≤ S.card) : (∑ i ∈ S, Real.log (z i)) ≤ 0 := by
  have hl := sum_le_sum fun i hi => Real.log_le_sub_one_of_pos (hp i hi)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hl
  exact hl.trans (sub_nonpos.mpr hs)

/-- No monotonicity hypothesis on the harmonic functional. -/
theorem harmonic_quasi (hD : Positive U D)
    (hd : ∀ S ⊆ U, 2 ≤ S.card →
      (∑ i ∈ S, D (S.erase i)) ≤ ((S.card : ℝ) - 1) * D S) :
    QuasiConcave U (harmonic D) := by
  intro S hs hm
  have he := card_pos.mp (show 0 < S.card by omega)
  have hp := hD S hs he
  have hp' (i) (hi : i ∈ S) :=
    hD _ ((erase_subset i S).trans hs) (erased_nonempty hm hi)
  have hn : 0 < (S.card:ℝ) - 1 := by
    have : (2:ℝ) ≤ S.card := by exact_mod_cast hm
    linarith
  have hv := harmonic_pos hD
  have hv' (i) (hi : i ∈ S) := hv _ ((erase_subset i S).trans hs) (erased_nonempty hm hi)
  let z := fun i => harmonic D S / harmonic D (S.erase i)
  have hz (i) (hi : i ∈ S) : 0 < z i := div_pos (hv S hs he) (hv' i hi)
  have hzsum : (∑ i ∈ S, z i) ≤ S.card := by
    let c := harmonic D S / ((S.card:ℝ) - 1)
    calc
      _ = ∑ i ∈ S, c * D (S.erase i) := by
        refine sum_congr rfl fun i hi => ?_
        simp only [z,c,harmonic,card_erase_of_mem hi,Nat.cast_sub (by omega : 1 ≤ S.card),
          Nat.cast_one]
        rw [div_div_eq_mul_div]; ring
      _ = c * ∑ i ∈ S, D (S.erase i) := (mul_sum _ _ _).symm
      _ ≤ c * (((S.card:ℝ)-1) * D S) :=
        mul_le_mul_of_nonneg_left (hd S hs hm) (div_pos (hv S hs he) hn).le
      _ = _ := by unfold c harmonic; field_simp
  have hl := log_avg hz hzsum
  rw [← Real.log_prod S z (fun i hi => (hz i hi).ne')] at hl
  have hprod : ∏ i ∈ S, z i ≤ 1 :=
    (Real.log_le_log_iff (prod_pos hz) one_pos).mp (by simpa using hl)
  unfold z at hprod
  rw [prod_div_distrib,prod_const,div_le_one (prod_pos hv')] at hprod
  exact hprod

theorem H₁ {A : Matrix α α ℝ} (h : ∀ i j, 0 < A i j) :
    Positive U (harmonic (entrySum (fun i j => (A i j)⁻¹))) ∧
    QuasiConcave U (harmonic (entrySum (fun i j => (A i j)⁻¹))) := by
  let B : Matrix α α ℝ := fun i j => (A i j)⁻¹
  have hp (i j) : 0 < B i j := inv_pos.mpr (h i j)
  have hd : Positive U (entrySum B) :=
    (entrySum_data (fun i j => (hp i j).le) (fun i => hp i i)).1
  refine ⟨harmonic_pos hd,harmonic_quasi hd ?_⟩
  intro S _ _
  exact (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun l _ _ => (hp j l).le))).trans_eq
      (sum_removed S fun j => ∑ l ∈ S, B j l)

theorem H₂ {v : α → ℝ} (h : ∀ i, 0 < v i) :
    Positive U (harmonic (diagSum (fun i => (v i)⁻¹))) ∧
    QuasiConcave U (harmonic (diagSum (fun i => (v i)⁻¹))) := by
  have hd : Positive U (diagSum (fun i => (v i)⁻¹)) :=
    (diagSum_data (fun i => inv_pos.mpr (h i))).1
  exact ⟨harmonic_pos hd,harmonic_quasi hd (fun S _ _ => (sum_removed S _).le)⟩

end Gyires
