import Gyires.Border

/-! # Proposition 7.2 in arbitrary finite dimension

Encode an orthogonal splitting along the deleted unit vector by adding
an extra coordinate. The remaining coordinates store the residual vector.
-/
open Finset Equiv
noncomputable section
namespace Gyires.Words
variable {α β γ : Type*} [Fintype β]

def splitVec (r x : β → ℂ) : Option β → ℂ
  | none => dot x r
  | some b => x b - dot x r * r b

lemma dot_star (x y : β → ℂ) : star (dot x y) = dot y x := by
  unfold dot
  simp only [star_sum,star_mul,star_star]

lemma split_dot {r : β → ℂ} (hr : dot r r = 1) (x y : β → ℂ) :
    dot (splitVec r x) (splitVec r y) = dot x y := by
  have he (b : β) :
      splitVec r x (some b) * star (splitVec r y (some b)) =
      x b * star (y b) - star (dot y r) * (x b * star (r b)) -
        dot x r * (r b * star (y b)) +
        (dot x r * star (dot y r)) * (r b * star (r b)) := by
    simp only [splitVec,star_sub,star_mul]
    ring
  rw [dot,Fintype.sum_option,sum_congr rfl (fun b _ => he b),
    sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum]
  change dot x r * star (dot y r) + (dot x y - star (dot y r) * dot x r -
    dot x r * dot r y + dot x r * star (dot y r) * dot r r) = _
  rw [hr,dot_star]
  ring

lemma perm_equiv [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (e : α ≃ γ) (A : Matrix γ γ ℂ) :
    (A.submatrix e e).permanent = A.permanent := by
  apply Fintype.sum_equiv e.permCongr
  intro π
  apply Fintype.prod_equiv e
  intro j
  simp [Equiv.permCongr_apply]

variable [DecidableEq α] {T : Finset α} {i : α}

def opEquiv (hi : i ∈ T) : Option ↥(T.erase i) ≃ ↥T where
  toFun
    | none => ⟨i,hi⟩
    | some j => ⟨j.val,(mem_erase.mp j.property).2⟩
  invFun j := if h : j.val = i then none else some ⟨j.val,mem_erase.mpr ⟨h,j.property⟩⟩
  left_inv := by
    intro j
    cases j with
    | none => simp
    | some j => simp [(mem_erase.mp j.property).1]
  right_inv := by
    intro j
    dsimp only
    by_cases hj : j.val = i
    · rw [dif_pos hj]
      exact Subtype.ext hj.symm
    · rw [dif_neg hj]

theorem principal_gram_real (u : α → β → ℂ) (T : Finset α) :
    principal (gram u) T = (realPer (gram u) T : ℂ) :=
  gram_real (fun j : ↥T => u j.val)

theorem gram_bounds (u : α → β → ℂ) (hi : i ∈ T) (hr : dot (u i) (u i) = 1) :
    realPer (gram u) (T.erase i) ≤ realPer (gram u) T ∧
    realPer (gram u) T ≤ (T.card:ℝ) * realPer (gram u) (T.erase i) := by
  classical
  let v := fun j : ↥(T.erase i) => splitVec (u i) (u j.val)
  let B := (gram u).submatrix (fun j : ↥T => j.val) (fun j : ↥T => j.val)
  have h1 : gram v = (gram u).submatrix (fun j : ↥(T.erase i) => j.val)
      (fun j : ↥(T.erase i) => j.val) := by
    ext j k
    exact split_dot hr _ _
  have h2 : border v = B.submatrix (opEquiv hi) (opEquiv hi) := by
    ext j k
    cases j <;> cases k
    · exact hr.symm
    · exact dot_star _ _
    · rfl
    · exact split_dot hr _ _
  have he : (Fintype.card ↥(T.erase i):ℝ) + 1 = T.card := by
    rw [Fintype.card_coe,← Nat.cast_add_one,card_erase_of_mem hi,Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)]
  have hh := border_bounds v
  rw [he,h1,h2,perm_equiv] at hh
  exact hh

theorem gram_unit_pos (u : α → β → ℂ) (hu : ∀ i, dot (u i) (u i) = 1) (T : Finset α) :
    0 < realPer (gram u) T := by
  induction T using Finset.induction_on with
  | empty => simp [realPer]
  | @insert i S hi ih =>
    have h := (gram_bounds u (mem_insert_self i S) (hu i)).1
    rw [erase_insert hi] at h
    exact ih.trans_le h

/-- Deletion ratios for Gram matrices of unit vectors, in every finite dimension. -/
theorem deletion_ratio (u : α → β → ℂ) (hu : ∀ i, dot (u i) (u i) = 1) (hi : i ∈ T) :
    1 / (T.card:ℝ) ≤ realPer (gram u) (T.erase i) / realPer (gram u) T ∧
    realPer (gram u) (T.erase i) / realPer (gram u) T ≤ 1 := by
  have hp := gram_unit_pos u hu T
  have hc : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
  obtain ⟨h1,h2⟩ := gram_bounds u hi (hu i)
  rw [div_le_div_iff₀ hc hp, one_mul,mul_comm,div_le_one hp]
  exact ⟨h2,h1⟩
end Gyires.Words
