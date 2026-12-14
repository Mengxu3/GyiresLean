import Gyires.Pick

/-! Deletion cost by induction. Removing a distinguished column leaves
a weighted mean of smaller scores. Its distance below the original
score is at most one. The transpose supplies the common comparison
for two different deletions. -/
open Finset
noncomputable section
namespace Gyires.Minors
variable {α : Type*} [LinearOrder α] {A : α → α → ℝ} {R C : Finset α} {i j : α}

structure Box (A : α → α → ℝ) (R C : Finset α) : Prop where
  square : R.card = C.card
  high : ∀ a ∈ R, ∀ b ∈ C, 1 ≤ A a b
  down : desc A R C
  across : desc (flip A) C R

lemma Box.dual (h : Box A R C) : Box (flip A) C R :=
  ⟨h.square.symm, fun _ hb _ ha => h.high _ ha _ hb, h.across, h.down⟩

lemma Box.sub (h : Box A R C) {S T : Finset α} (hr : S ⊆ R) (hc : T ⊆ C)
    (hs : S.card = T.card) : Box A S T :=
  ⟨hs,fun _ ha _ hb => h.high _ (hr ha) _ (hc hb),
    fun _ ha _ hb hl _ hd => h.down _ (hr ha) _ (hr hb) hl _ (hc hd),
    fun _ ha _ hb hl _ hd => h.across _ (hc ha) _ (hc hb) hl _ (hr hd)⟩

lemma Box.del (h : Box A R C) (hi : i ∈ R) (hj : j ∈ C) :
    Box A (R.erase i) (C.erase j) :=
  h.sub (erase_subset _ _) (erase_subset _ _) (by rw [card_erase_of_mem hi,card_erase_of_mem hj,h.square])

lemma Box.pos (h : Box A R C) : 0 < per A R C :=
  per_pos h.square fun _ ha _ hb => zero_lt_one.trans_le (h.high _ ha _ hb)

lemma Box.nn (h : Box A R C) : 0 ≤ score A R C :=
  score_nn fun _ ha _ hb => zero_le_one.trans (h.high _ ha _ hb)

lemma Box.eq (h : Box A R C) : mass A R C = score A R C * per A R C :=
  (div_mul_cancel₀ _ h.pos.ne').symm

def spread (A : α → α → ℝ) (R C : Finset α) :=
  ∀ i ∈ R, score A (R.erase i) C ≤ average A R C + 1 ∧
    average A R C ≤ score A (R.erase i) C + 1

lemma avg_bounds (h : Box A R C) (hj : j ∈ C)
    (hd : ∀ i ∈ R, ∀ k ∈ R, score A (R.erase i) (C.erase j) ≤
      score A (R.erase k) (C.erase j) + 1) : spread A R (C.erase j) := by
  have ht : 0 < ∑ a ∈ R, per A (R.erase a) (C.erase j) :=
    sum_pos (fun _ ha => (h.del ha hj).pos)
      (card_pos.mp (h.square.symm ▸ card_pos.mpr ⟨j,hj⟩))
  intro i hi
  constructor
  · rw [← sub_le_iff_le_add,average,le_div_iff₀ ht,mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [(h.del hk hj).eq]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (hd i hi k hk)) (h.del hk hj).pos.le
  rw [average,div_le_iff₀ ht,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [(h.del hk hj).eq]
  exact mul_le_mul_of_nonneg_right (hd k hk i hi) (h.del hk hj).pos.le

lemma upper_col (h : Box A R C) (hj : j ∈ C) (hd : spread A R (C.erase j)) :
    score A R C ≤ average A R (C.erase j) + 1 := by
  let l := average A R (C.erase j)
  let p := fun a => per A (R.erase a) (C.erase j)
  let m := fun a => mass A (R.erase a) (C.erase j)
  have hp : 0 < ∑ a ∈ R, p a :=
    sum_pos (fun _ ha => (h.del ha hj).pos)
      (card_pos.mp (h.square.symm ▸ card_pos.mpr ⟨j,hj⟩))
  have he : l * ∑ a ∈ R, p a = ∑ a ∈ R, m a := div_mul_cancel₀ _ hp.ne'
  have hh : ∑ a ∈ R, (p a + A a j*m a) ≤
      ∑ a ∈ R, ((l+1)*(A a j*p a) + (m a - l*p a)) := by
    refine sum_le_sum fun a ha => ?_
    have ha' : m a ≤ (l+1)*p a := (div_le_iff₀ (h.del ha hj).pos).mp (hd a ha).1
    linarith only [mul_nonneg (sub_nonneg.mpr (h.high a ha j hj)) (sub_nonneg.mpr ha')]
  rw [sum_add_distrib (f := fun a => (l+1)*(A a j*p a)),sum_sub_distrib,
    ← mul_sum,← mul_sum,he,sub_self,add_zero] at hh
  rw [score,div_le_iff₀ h.pos,mass_col A R hj,col A R hj]
  exact hh

theorem column_bounds (h : Box A R C) (hj : j ∈ C) :
    average A R (C.erase j) ≤ score A R C ∧ score A R C ≤ average A R (C.erase j) + 1 := by
  induction hn : R.card using Nat.strong_induction_on generalizing R C A j with
  | h n ih =>
    refine ⟨lower_col h.square h.down (fun _ ha _ hb =>
      zero_lt_one.trans_le (h.high _ ha _ hb)) hj,upper_col h hj (avg_bounds h hj ?_)⟩
    intro a ha b hb
    by_cases he : a = b
    · subst b; linarith
    have hl := ih (C.erase j).card (by rw [← hn,h.square]; exact card_erase_lt_of_mem hj)
      (h.del ha hj).dual (mem_erase.mpr ⟨Ne.symm he,hb⟩) rfl
    have hr := ih (C.erase j).card (by rw [← hn,h.square]; exact card_erase_lt_of_mem hj)
      (h.del hb hj).dual (mem_erase.mpr ⟨he,ha⟩) rfl
    rw [score_flip,erase_right_comm (s := R)] at hl
    rw [score_flip] at hr
    exact hl.2.trans (add_le_add_right hr.1 _)

lemma single_cost (h : Box A R C) (hi : i ∈ R) (hj : j ∈ C) :
    score A R C ≤ score A (R.erase i) (C.erase j) + 2 := by
  apply (column_bounds h hj).2.trans
  have hd : spread A R (C.erase j) := by
    apply avg_bounds h hj
    intro a ha b hb
    by_cases he : a = b
    · subst b; linarith
    have hl := column_bounds (h.del ha hj).dual (mem_erase.mpr ⟨Ne.symm he,hb⟩)
    have hr := column_bounds (h.del hb hj).dual (mem_erase.mpr ⟨he,ha⟩)
    rw [score_flip,erase_right_comm (s := R)] at hl
    rw [score_flip] at hr
    exact hl.2.trans (add_le_add_right hr.1 _)
  linarith [(hd i hi).2]

theorem deletion_cost (h : Box A R C) {S T : Finset α}
    (hr : S ⊆ R) (hc : T ⊆ C) (hs : S.card = T.card) :
    score A R C ≤ score A S T + 2 * ((R.card:ℝ) - S.card) := by
  induction R using Finset.strongInductionOn generalizing C with
  | _ R ih =>
    by_cases he : R.card = S.card
    · have h1 := eq_of_subset_of_card_le hr he.le
      have h2 := eq_of_subset_of_card_le hc (by rw [← h.square,he,hs])
      subst S; subst T; simp
    obtain ⟨a,ha,hna⟩ := exists_of_ssubset (show S ⊂ R from ⟨hr,
      fun h' => he (congrArg card (Subset.antisymm h' hr))⟩)
    obtain ⟨b,hb,hnb⟩ := exists_of_ssubset (show T ⊂ C from ⟨hc,
      fun h' => he (h.square.trans ((congrArg card (Subset.antisymm h' hc)).trans hs.symm))⟩)
    have ht := ih _ (erase_ssubset ha) (h.del ha hb) (subset_erase.mpr ⟨hr,hna⟩)
      (subset_erase.mpr ⟨hc,hnb⟩)
    rw [card_erase_of_mem ha,Nat.cast_sub (card_pos.mpr ⟨a,ha⟩),Nat.cast_one] at ht
    linarith [single_cost h ha hb]

end Gyires.Minors
