import Gyires.Binary

/-! # The deletion bound for two-dimensional Gram matrices

Rotate the chosen vector onto the first axis. Its addition then just
multiplies each coefficient by its first coordinate. Comparing factorials
gives the required inequality including the empty minor.
-/
open Finset Matrix
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α] {S U : Finset α} {i : α}

lemma coeff_axis (x y : α → ℂ) (hi : i ∉ S) (hz : y i = 0) (k : ℕ) :
    coeff x y (insert i S) k = x i * coeff x y S k := by
  unfold coeff
  rw [← sum_subset (powersetCard_mono (n := k) (subset_insert i S)) ?_,mul_sum]
  · refine sum_congr rfl fun W hw => ?_
    have hn : i ∉ W := fun h => hi ((mem_powersetCard.mp hw).1 h)
    rw [formTerm,formTerm,insert_sdiff_of_notMem S hn,prod_insert (by simp [hi])]
    ring
  intro W hw hnot
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hw
  have hn : i ∈ W := by
    by_contra hn
    apply hnot
    exact mem_powersetCard.mpr ⟨fun j hj => (mem_insert.mp (hs hj)).resolve_left
      (by rintro rfl; contradiction), hc⟩
  rw [formTerm,prod_eq_zero hn hz,zero_mul]

lemma energy_axis (x y : α → ℂ) (hi : i ∉ S) (hz : y i = 0) :
    Complex.normSq (x i) * energy x y S ≤ energy x y (insert i S) := by
  unfold energy
  rw [card_insert_of_notMem hi,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_succ (S.card+1))) (fun k _ _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Complex.normSq_nonneg _)))
  apply sum_le_sum
  intro k hk
  rw [coeff_axis _ _ hi hz,Complex.normSq_mul,← mul_assoc, mul_comm (Complex.normSq (x i)),
    mul_assoc]
  have hf : ((S.card-k).factorial:ℝ) ≤ ((S.card+1-k).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : S.card-k ≤ S.card+1-k)
  have hn := Complex.normSq_nonneg (x i)
  have hn' := Complex.normSq_nonneg (coeff x y S k)
  gcongr

def rotX (a : α → ℂ) (D : ℝ) (i j : α) := a j * star (a i) + (D:ℂ)^2
def rotY (a : α → ℂ) (D : ℝ) (i j : α) := (D:ℂ) * (a j - a i)

omit [DecidableEq α] in
lemma rotate_gram (a : α → ℂ) (D : ℝ) (i : α) :
    binaryGram (rotX a D i) (rotY a D i) = diagonal2 a D i • gram2 a D := by
  ext j k
  rw [smul_apply,Complex.real_smul,gram2_apply,diagonal2,Complex.ofReal_add,
    Complex.ofReal_pow,← Complex.mul_conj]
  simp only [binaryGram,rotX,rotY,Complex.star_def,map_add,map_mul,map_sub,map_pow,
    Complex.conj_ofReal,show (starRingEnd ℂ) ((starRingEnd ℂ) (a i)) = a i from star_star _]
  ring

lemma rotated_energy (a : α → ℂ) (D : ℝ) (i : α) (S : Finset α) :
    energy (rotX a D i) (rotY a D i) S =
    (diagonal2 a D i) ^ S.card * realPer (gram2 a D) S := by
  have he := congrArg Complex.re (binary_permanent (rotX a D i) (rotY a D i) S)
  rw [rotate_gram,Complex.ofReal_re] at he
  rw [← he,← show realPer (diagonal2 a D i • gram2 a D) S =
    (principal (diagonal2 a D i • gram2 a D) S).re from rfl,scalar_per,prod_const]

lemma gram2_lower (a : α → ℂ) {D : ℝ} (hD : 0 < D) (hi : i ∉ S) :
    realPer (gram2 a D) S * diagonal2 a D i ≤ realPer (gram2 a D) (insert i S) := by
  have hz : rotY a D i i = 0 := by simp [rotY]
  have hx : rotX a D i i = (diagonal2 a D i:ℂ) := by
    simp [rotX,diagonal2,Complex.mul_conj]
  have hl := energy_axis (rotX a D i) _ hi hz
  rw [hx,Complex.normSq_ofReal,rotated_energy,rotated_energy,card_insert_of_notMem hi,
    pow_succ] at hl
  have hd := diagonal2_pos a hD i
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hd S.card) hd)
  exact le_trans (le_of_eq (by ring)) hl

theorem gram2_minor (a : α → ℂ) {D : ℝ} (hD : 0 < D) :
    MinorBound (gram2 a D) (diagonal2 a D) U := by
  intro W h
  suffices ∀ T : Finset α, Disjoint W T →
      realPer (gram2 a D) W * (∏ i ∈ T, diagonal2 a D i) ≤ realPer (gram2 a D) (W ∪ T) by
    simpa only [union_sdiff_of_subset h] using this (U \ W) disjoint_sdiff
  intro T ht
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [disjoint_insert_right] at ht
    rw [prod_insert hi, union_insert, mul_comm (diagonal2 a D i),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih ht.2) (diagonal2_pos a hD i).le).trans
      (gram2_lower a hD (by simp [hi,ht.1]))

theorem gram2_positive (a : α → ℂ) {D : ℝ} (hD : 0 < D) :
    Positive U (realPer (gram2 a D)) := by
  intro T _ _
  have he := gram2_minor (U := T) a hD ∅ (empty_subset _)
  rw [realPer_empty,sdiff_empty,one_mul] at he
  exact (prod_pos (fun i _ => diagonal2_pos a hD i)).trans_le he

/-- There remains just one coefficient inequality for the given input. -/
theorem counter_of_energy (a : α → ℂ) {D : ℝ} (hD : 0 < D) (hn : 2 ≤ U.card)
    (hc : 106 * energy a (fun _ => D) U ^ (U.card-1) <
       ∏ i ∈ U, energy a (fun _ => D) (U.erase i)) :
    let m := U.card * (U.card-1)
    let f := realPer (target a D m)
    106/3 < ratio f U ∧ ¬ Convex U f ∧ normalized true U f U.card < normalized true U f (U.card-1) := by
  have hp : Positive U (realPer (gram2 a D)) := gram2_positive a hD
  apply transfer_to_target a hD hn hp (gram2_minor a hD)
  rw [ratio,lt_div_iff₀ (pow_pos (hp U (Subset.refl U) (card_pos.mp (by omega))) _)]
  simpa only [deletion,realPer,gram2_permanent,Complex.ofReal_re] using hc

end Gyires
