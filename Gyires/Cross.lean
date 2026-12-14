import Gyires.Cost

/-! Laplace expansion along a block. We first condition on the columns
assigned to each row block. Each row block separately pays for the
deletions in its own diagonal square. -/
open Finset
noncomputable section
namespace Gyires.Minors
variable {α : Type*} [DecidableEq α] {L R C : Finset α}

theorem laplace {K : Type*} [CommSemiring K] (A : α → α → K) (hd : Disjoint L R)
    (C : Finset α) : per A (L ∪ R) C =
      ∑ J ∈ C.powerset, per A L J * per A R (C \ J) := by
  induction L using Finset.induction_on generalizing C with
  | empty =>
    rw [empty_union,sum_eq_single ∅,empty,one_mul,sdiff_empty]
    · intro J _ hj
      rw [rect A (by simpa [eq_comm] using hj : (∅:Finset α).card ≠ J.card),zero_mul]
    simp
  | @insert i L hi ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union,row _ (mem_insert_self _ _),erase_insert (by simp [hi,hd.1])]
    simp_rw [ih hd.2,row A (mem_insert_self i L),erase_insert hi,mul_sum,sum_mul]
    rw [sum_comm' (s := C.powerset) (t' := C) (s' := fun j => C.powerset.filter (j ∈ ·))
      (by
        intro J j
        simp only [mem_filter,mem_powerset]
        exact ⟨fun h => ⟨h,h.1 h.2⟩,fun h => h.1⟩)]
    refine sum_congr rfl fun j hj => ?_
    refine sum_bij' (fun J _ => insert j J) (fun J _ => J.erase j) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj
        ((mem_powerset.mp hJ).trans (erase_subset _ _))), mem_insert_self _ _⟩
    · intro J hJ
      exact mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp (mem_filter.mp hJ).1))
    · intro J hJ
      exact erase_insert (fun h => notMem_erase _ _ (mem_powerset.mp hJ h))
    · intro J hJ
      exact insert_erase (mem_filter.mp hJ).2
    intro J hJ
    rw [erase_insert (show j ∉ J from fun h => notMem_erase _ _ (mem_powerset.mp hJ h)),
      sdiff_insert,erase_sdiff_comm,mul_assoc]

variable {A : α → α → ℝ}

lemma mass_laplace (A : α → α → ℝ) (hd : Disjoint L R) (C : Finset α) :
    mass A (L ∪ R) C = ∑ J ∈ C.powerset,
      (mass A L J * per A R (C \ J) + per A L J * mass A R (C \ J)) := by
  have h := diff A (L ∪ R) C
  simp_rw [laplace _ hd] at h
  apply h.unique
  apply HasDerivAt.fun_sum
  intro J _
  simpa using (diff A L J).fun_mul (diff A R (C \ J))

lemma mass_mul (hp : ∀ i j, 0 < A i j) (R C : Finset α) :
    mass A R C = score A R C * per A R C := by
  by_cases he : R.card = C.card
  · exact (div_mul_cancel₀ _ (per_pos he fun a _ b _ => hp a b).ne').symm
  rw [rect A he,mul_zero]
  apply sum_eq_zero; intro i hi
  apply sum_eq_zero; intro j hj
  apply rect
  rw [card_erase_of_mem hi,card_erase_of_mem hj]
  have h1 := card_pos.mpr (show R.Nonempty from ⟨i,hi⟩)
  have h2 := card_pos.mpr (show C.Nonempty from ⟨j,hj⟩)
  omega

lemma split_bound (hp : ∀ i j, 0 < A i j) (hd : Disjoint L R) (hs : (L ∪ R).card = C.card)
    {t : ℝ} (h : ∀ J ⊆ C, L.card = J.card → R.card = (C \ J).card →
      t ≤ score A L J + score A R (C \ J)) : t ≤ score A (L ∪ R) C := by
  rw [score,le_div_iff₀ (per_pos hs fun a _ b _ => hp a b),mass_laplace _ hd,laplace _ hd,mul_sum]
  refine sum_le_sum fun J hj => ?_
  rw [mass_mul hp L,mass_mul hp R]
  by_cases hl : L.card = J.card
  case neg => simp [rect A hl]
  by_cases hr : R.card = (C \ J).card
  case neg => simp [rect A hr]
  have hh := mul_le_mul_of_nonneg_right (h J (mem_powerset.mp hj) hl hr)
    (mul_pos (per_pos hl (fun a _ b _ => hp a b)) (per_pos hr (fun a _ b _ => hp a b))).le
  linarith only [hh]


def pays (A : α → α → ℝ) (L : Finset α) :=
  ∀ S ⊆ L, ∀ T ⊆ L, S.card = T.card →
    score A L L ≤ score A S T + 2 * ((L.card:ℝ) - S.card)

lemma half_block (hp : ∀ i j, 0 < A i j) (hl : pays A L)
    (hs : L.card = C.card) (hu : ∀ i ∈ L, ∀ j ∈ C, j ∉ L → A i j ≤ 1) :
    score A L L / 2 ≤ score A L C := by
  rw [← score_flip A L C,← sdiff_union_inter C L]
  apply split_bound (A := flip A) (fun a b => hp b a) (disjoint_sdiff_inter _ _)
    (by rw [sdiff_union_inter,hs])
  intro S hS h1 h2
  rw [score_flip,score_flip]
  have he : (L.card:ℝ) = S.card + ((L \ S).card:ℝ) := by
    exact_mod_cast (by rw [card_sdiff_of_subset hS,Nat.add_sub_of_le (card_le_card hS)] :
      L.card = S.card + (L \ S).card)
  have hb := hl _ (sdiff_subset : L \ S ⊆ L) _ (inter_subset_right : C ∩ L ⊆ L) h2.symm
  have hx := small_score (A := A) h1.symm (fun a _ b _ => hp a b)
    (fun a ha b hb' => hu a (hS ha) b (mem_sdiff.mp hb').1 (mem_sdiff.mp hb').2)
  have hy : 0 ≤ score A (L \ S) (C ∩ L) := score_nn fun a _ b _ => (hp a b).le
  linarith

theorem cross_block (hp : ∀ i j, 0 < A i j) (hd : Disjoint L R)
    (hl : pays A L) (hr : pays A R)
    (he : ∀ a ∈ L, ∀ b ∈ R, A a b ≤ 1)
    (hf : ∀ a ∈ R, ∀ b ∈ L, A a b ≤ 1) :
    (score A L L + score A R R)/2 ≤ score A (L ∪ R) (L ∪ R) := by
  apply split_bound hp hd rfl
  intro J hJ h1 h2
  rw [add_div]
  apply add_le_add
  · exact half_block hp hl h1 fun a ha b hb hn =>
      he a ha b ((mem_union.mp (hJ hb)).resolve_left hn)
  exact half_block hp hr h2 fun a ha b hb hn =>
    hf a ha b ((mem_union.mp (mem_sdiff.mp hb).1).resolve_right hn)

theorem border (hp : ∀ i j, 0 < A i j) {i : α} (hi : i ∈ R)
    (ho : ∀ a, A i a = 1 ∧ A a i = 1) :
    per A R R / per A (R.erase i) (R.erase i) = 1 + score A (R.erase i) (R.erase i) := by
  have hn := per_pos (A := A) (R := R.erase i) (C := R.erase i) rfl (fun a _ b _ => hp a b)
  have he : per A R R = per A (R.erase i) (R.erase i) + mass A (R.erase i) (R.erase i) := by
    rw [row A hi,← add_sum_erase _ _ hi,(ho i).1,one_mul,mass,sum_comm (s := R.erase i)
      (f := fun a b => per A ((R.erase i).erase a) ((R.erase i).erase b))]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have hib : i ∈ R.erase b := mem_erase.mpr ⟨(mem_erase.mp hb).1.symm,hi⟩
    rw [(ho b).1,one_mul,col A _ hib,erase_right_comm (s := R) (a := b)]
    exact sum_congr rfl fun a _ => by rw [(ho a).2,one_mul]
  rw [he,add_div,div_self hn.ne',score]

end Gyires.Minors
