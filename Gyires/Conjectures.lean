import Gyires.Cross
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Section 5. Unconditional ordered insertion, strict local convexity
and strict propagation. Total positivity is stated with arbitrary minors. -/
open Finset
noncomputable section
namespace Gyires
open Minors
variable {α : Type*} [LinearOrder α] {A : Matrix α α ℝ} {T U : Finset α}

lemma left_square {i : α} (hb : BlockConditions A i)
    (h : ∀ a ∈ T, a < i) : Box A T T := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro a ha b hb'
    rw [← (hb.ones b).1]
    exact hb.left a i b (h a ha) (h b hb')
  · intro a ha b hb' hl k hk
    rcases hl.eq_or_lt with rfl|hl
    · exact le_rfl
    exact hb.left a b k hl (h k hk)
  intro a ha b hb' hl k hk
  rcases hl.eq_or_lt with rfl|hl
  · exact le_rfl
  exact hb.above a b k hl (h k hk)

lemma reverse_block {i : α} (hb : BlockConditions A i) :
    BlockConditions (α := αᵒᵈ) A i :=
  ⟨hb.ones,fun a b j => hb.right b a j,fun a b j => hb.left b a j,
    fun a b j => hb.below b a j,fun a b j => hb.above b a j⟩

theorem border_estimate : BorderEstimate α := by
  intro B T i hi _ hp hb
  let L := T.filter (· < i)
  let R := T.filter (i < ·)
  have hl : ∀ a ∈ L, a < i := fun _ ha => (mem_filter.mp ha).2
  have hr : ∀ b ∈ R, i < b := fun _ hb' => (mem_filter.mp hb').2
  have hd : Disjoint L R := disjoint_left.mpr fun a ha hb' => (hl a ha).not_gt (hr a hb')
  have hL : pays B L := fun _ hs _ ht he => deletion_cost (left_square hb hl) hs ht he
  have hR : pays B R := fun _ hs _ ht he => deletion_cost (α := αᵒᵈ)
    (left_square (α := αᵒᵈ) (reverse_block (α := α) hb) hr) hs ht he
  have h1 : ∀ a ∈ L, ∀ b ∈ R, B a b ≤ 1 := by
    intro a ha b hb'
    rw [← (hb.ones b).1]
    exact hb.right a i b (hl a ha) (hr b hb')
  have h2 : ∀ a ∈ R, ∀ b ∈ L, B a b ≤ 1 := by
    intro a ha b hb'
    rw [← (hb.ones b).1]
    exact hb.left i a b (hr a ha) (hl b hb')
  have he : L ∪ R = T.erase i := by
    ext a; simp only [L,R,mem_union,mem_filter,mem_erase,ne_iff_lt_or_gt]; tauto
  have ht := cross_block hp hd hL hR h1 h2
  rw [he] at ht
  have heL : (T.filter (· ≤ i)).erase i = L := by
    ext a; simp [L,lt_iff_le_and_ne]; tauto
  have heR : (T.filter (i ≤ ·)).erase i = R := by
    ext a; simp [R,lt_iff_le_and_ne,ne_comm]; tauto
  unfold leftInc rightInc
  simp only [principal_eq]
  have bl := border hp (mem_filter.mpr ⟨hi,le_rfl⟩ : i ∈ T.filter (· ≤ i)) hb.ones
  have br := border hp (mem_filter.mpr ⟨hi,le_rfl⟩ : i ∈ T.filter (i ≤ ·)) hb.ones
  rw [heL] at bl
  rw [heR] at br
  change (per B _ _ / per B L L + per B _ _ / per B R R)/2 ≤ _
  rw [bl,br,border hp hi hb.ones]
  linarith

theorem ordered_insertion (ha : ∀ i j, 0 < A i j) (ht : TPtwo A) :
    OrderedInsertion (principal A) T := by
  intro i hi
  by_cases hn : 2 ≤ T.card
  · exact ordered_of_border border_estimate ha ht hn i hi
  have he : T = {i} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    (by rw [card_singleton]; omega) |>.symm
  subst T
  simp [leftInc,rightInc,filter_singleton]

theorem tp2_strict (ha : ∀ i j, 0 < A i j) (ht : TPtwo A) :
    (∀ S ⊆ U, 2 ≤ S.card → deletion (principal A) S < (principal A S) ^ (S.card-1)) ∧
    (∀ k, 1 ≤ k → k < U.card →
      normalized true U (principal A) k < normalized true U (principal A) (k+1)) :=
  tp2_reduction border_estimate ha ht

def TotallyPositive (A : Matrix α α ℝ) :=
  ∀ k : ℕ, ∀ r c : Fin k → α, StrictMono r → StrictMono c → 0 < (A.submatrix r c).det

lemma TotallyPositive.entries (h : TotallyPositive A) (i j : α) : 0 < A i j := by
  simpa [Matrix.det_fin_one] using h 1 (fun _ => i) (fun _ => j)
    (Subsingleton.strictMono _) (Subsingleton.strictMono _)

lemma TotallyPositive.two (h : TotallyPositive A) : TPtwo A := by
  intro i j k l hij hkl
  have ht (a b : α) (ha : a < b) : StrictMono ![a,b] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro u
    have : u = 0 := Subsingleton.elim _ _
    subst u; exact ha
  have hh := h 2 _ _ (ht i j hij) (ht k l hkl)
  rw [Matrix.det_fin_two] at hh
  exact (sub_pos.mp hh).le

theorem conjectures_22_32 (h : TotallyPositive A) :
    (∀ S ⊆ U, 2 ≤ S.card → deletion (principal A) S < (principal A S) ^ (S.card-1)) ∧
    (∀ k, 1 ≤ k → k < U.card →
      normalized true U (principal A) k < normalized true U (principal A) (k+1)) :=
  tp2_strict h.entries h.two

end Gyires
