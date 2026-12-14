import Gyires.Ordered

/-! # Reduction to the bordered block inequality (Section 5)
This module does not assume a new axiom. The bordered block estimate
is proved in Gyires.Conjectures, which applies this reduction.
-/
open Finset Equiv
noncomputable section
namespace Gyires
variable {α : Type*} [LinearOrder α] {A : Matrix α α ℝ} {T U : Finset α}

def TPtwo (A : Matrix α α ℝ) : Prop :=
  ∀ i j k l, i < j → k < l → A i l * A j k ≤ A i k * A j l

def balanced (A : Matrix α α ℝ) (i : α) : Matrix α α ℝ :=
  fun j k => (A i i / A j i) * (A i k)⁻¹ * A j k

omit [LinearOrder α] in
lemma balanced_pos (ha : ∀ j k, 0 < A j k) (i j k : α) : 0 < balanced A i j k :=
  mul_pos (mul_pos (div_pos (ha _ _) (ha _ _)) (inv_pos.mpr (ha _ _))) (ha _ _)

lemma balanced_tp (ha : ∀ j k, 0 < A j k) (ht : TPtwo A) (i : α) : TPtwo (balanced A i) := by
  intro j k p q hj hp
  have hw := mul_le_mul_of_nonneg_left (ht j k p q hj hp)
    (show 0 ≤ (A i i / A j i) * (A i i / A k i) * (A i p)⁻¹ * (A i q)⁻¹ from
      (mul_pos (mul_pos (mul_pos (div_pos (ha _ _) (ha _ _)) (div_pos (ha _ _) (ha _ _)))
        (inv_pos.mpr (ha _ _))) (inv_pos.mpr (ha _ _))).le)
  unfold balanced
  linarith only [hw]

omit [LinearOrder α] in
lemma balanced_ones (ha : ∀ j k, 0 < A j k) (i j : α) :
    balanced A i i j = 1 ∧ balanced A i j i = 1 := by
  have h1 := ha i i
  have h2 := ha i j
  have h3 := ha j i
  unfold balanced
  constructor <;> field_simp

/-- Row and column comparisons on the two sides of the all-ones border.
Comparing a row or column with the pivot also gives the bounds by one. -/
structure BlockConditions (B : Matrix α α ℝ) (i : α) : Prop where
  ones : ∀ j, B i j = 1 ∧ B j i = 1
  left : ∀ p q j, p < q → j < i → B q j ≤ B p j
  right : ∀ p q j, p < q → i < j → B p j ≤ B q j
  above : ∀ p q j, p < q → j < i → B j q ≤ B j p
  below : ∀ p q j, p < q → i < j → B j p ≤ B j q

lemma block_conditions (ha : ∀ j k, 0 < A j k) (ht : TPtwo A) (i : α) :
    BlockConditions (balanced A i) i := by
  have h := balanced_tp ha ht i
  have hr j := (balanced_ones ha i j).1
  have hc j := (balanced_ones ha i j).2
  refine ⟨balanced_ones ha i,?_,?_,?_,?_⟩
  · intro p q j h1 h2; simpa only [hc,one_mul,mul_one] using h p q j i h1 h2
  · intro p q j h1 h2; simpa only [hc,one_mul,mul_one] using h p q i j h1 h2
  · intro p q j h1 h2; simpa only [hr,one_mul,mul_one] using h j i p q h2 h1
  · intro p q j h1 h2; simpa only [hr,one_mul,mul_one] using h i j p q h2 h1

lemma balanced_per (A : Matrix α α ℝ) (i : α) (S : Finset α) :
    principal (balanced A i) S =
      (∏ j ∈ S, (A i i / A j i) * (A i j)⁻¹) * principal A S := by
  simp only [principal,Matrix.permanent,Matrix.submatrix_apply,balanced]
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp π (fun j : ↥S => A i i / A j.val i),
      ← prod_mul_distrib,prod_subtype S (p := fun j => j ∈ S) (fun _ => Iff.rfl)]

lemma balanced_step (ha : ∀ j k, 0 < A j k) {i : α} (hi : i ∈ T) :
    principal (balanced A i) T / principal (balanced A i) (T.erase i) =
      (A i i)⁻¹ * (principal A T / principal A (T.erase i)) := by
  let w := fun j => (A i i / A j i) * (A i j)⁻¹
  have hw : 0 < ∏ j ∈ T.erase i, w j := prod_pos (fun j _ =>
    mul_pos (div_pos (ha _ _) (ha _ _)) (inv_pos.mpr (ha _ _)))
  rw [balanced_per,balanced_per,← prod_erase_mul T w hi,
    show w i = (A i i)⁻¹ by simp [w,(ha i i).ne'],mul_assoc,
    mul_div_mul_left _ _ hw.ne',mul_div_assoc]

/-- Input to the reduction. Derived from the cross-block estimate and
the all-ones border formula in Gyires.Conjectures. -/
def BorderEstimate (α : Type*) [LinearOrder α] : Prop :=
  ∀ (B : Matrix α α ℝ) (T : Finset α) (i : α), i ∈ T → 2 ≤ T.card →
    (∀ j k, 0 < B j k) → BlockConditions B i →
    (leftInc (principal B) T i + rightInc (principal B) T i)/2 ≤
      principal B T / principal B (T.erase i)

theorem ordered_of_border (hb : BorderEstimate α) (ha : ∀ j k, 0 < A j k)
    (ht : TPtwo A) (hm : 2 ≤ T.card) : OrderedInsertion (principal A) T := by
  intro i hi
  have h := hb _ T i hi hm (balanced_pos ha i) (block_conditions ha ht i)
  have hl : (T.filter (· ≤ i)).erase i = T.filter (· < i) := by
    ext j; simp [lt_iff_le_and_ne]; tauto
  have hr : (T.filter (i ≤ ·)).erase i = T.filter (i < ·) := by
    ext j; simp [lt_iff_le_and_ne,ne_comm]; tauto
  unfold leftInc rightInc at *
  rw [← hl,← hr,balanced_step ha (mem_filter.mpr ⟨hi,le_rfl⟩ : i ∈ T.filter (· ≤ i)),
    balanced_step ha (mem_filter.mpr ⟨hi,le_rfl⟩ : i ∈ T.filter (i ≤ ·)),
    balanced_step ha hi,← mul_add,mul_div_assoc,mul_le_mul_iff_right₀ (inv_pos.mpr (ha _ _)),
    hl,hr] at h
  exact h

theorem tp2_reduction (hb : BorderEstimate α) (ha : ∀ j k, 0 < A j k) (ht : TPtwo A) :
    (∀ S ⊆ U, 2 ≤ S.card → deletion (principal A) S < (principal A S) ^ (S.card-1)) ∧
    (∀ k, 1 ≤ k → k < U.card →
      normalized true U (principal A) k < normalized true U (principal A) (k+1)) :=
  ⟨fun _ _ hm => insertion_strict ha hm (ordered_of_border hb ha ht hm),
    fun _ hk hl => insertion_chain ha (fun _ _ hm => ordered_of_border hb ha ht hm) hk hl⟩
end Gyires
