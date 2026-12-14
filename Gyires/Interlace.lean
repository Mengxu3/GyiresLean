import Gyires.Hermite

/-! Weak interlacing with multiplicity. Monotone test functions encode
the ordered roots without making arbitrary choices at ties. Upper-ray
indicators recover the root counts at every threshold. -/
open Polynomial Finset
noncomputable section
namespace Gyires.HB

lemma cover {α : Type*} [LinearOrder α] (S T : Finset α) (hs : S.Nonempty)
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ x ∈ T, a < x ∧ x < b) :
    ∃ u : α → α, Set.InjOn u (S.erase (S.max' hs)) ∧
      ∀ a ∈ S.erase (S.max' hs), u a ∈ T ∧ a < u a := by
  let V := S.erase (S.max' hs)
  have step (a) (ha : a ∈ V) : ∃ x ∈ T, a < x ∧ ∀ b ∈ S, a < b → x < b := by
    obtain ⟨hn,ha'⟩ := mem_erase.mp ha
    let W := S.filter (a < ·)
    have hw : W.Nonempty := ⟨S.max' hs,mem_filter.mpr ⟨max'_mem _ _,
      lt_of_le_of_ne (le_max' S a ha') hn⟩⟩
    obtain ⟨hb,hab⟩ := mem_filter.mp (min'_mem W hw)
    obtain ⟨x,hx,hax,hxb⟩ := h a ha' _ hb hab
    exact ⟨x,hx,hax,fun b hb' hh => hxb.trans_le (min'_le W b (mem_filter.mpr ⟨hb',hh⟩))⟩
  choose! u hu using step
  have lt (a) (ha : a ∈ V) (b) (hb : b ∈ V) (hl : a < b) : u a < u b :=
    ((hu a ha).2.2 b (mem_erase.mp hb).2 hl).trans (hu b hb).2.1
  refine ⟨u,?_,fun a ha => ⟨(hu a ha).1,(hu a ha).2.1⟩⟩
  intro a ha b hb he
  exact le_antisymm (le_of_not_gt fun h => (lt b hb a ha h).ne he.symm)
    (le_of_not_gt fun h => (lt a ha b hb h).ne he)

lemma compare {α : Type*} [LinearOrder α] {S T : Finset α} (hs : S.Nonempty)
    (hc : T.card + 1 = S.card)
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ x ∈ T, a < x ∧ x < b)
    (φ : α → ℝ) (hm : ∀ a ∈ S, ∀ x ∈ T, a < x → φ a ≤ φ x) :
    (∑ a ∈ S, φ a) - ∑ x ∈ T, φ x ≤ φ (S.max' hs) := by
  obtain ⟨u,hu,ht⟩ := cover S T hs h
  have he : (S.erase (S.max' hs)).image u = T := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun a ha => (ht a ha).1)
    rw [card_image_of_injOn hu,card_erase_of_mem (max'_mem _ _),← hc,Nat.add_sub_cancel]
  have hb : ∑ a ∈ S.erase (S.max' hs), φ a ≤ ∑ x ∈ T, φ x := by
    rw [← he,sum_image hu]
    exact sum_le_sum fun a ha => hm _ (mem_erase.mp ha).2 _ (ht a ha).1 (ht a ha).2
  rw [sum_erase_eq_sub (max'_mem _ _)] at hb
  linarith

variable {f g : ℝ[X]}

lemma Pair.between (h : Pair f g) (ha : Apart f g)
    (a : ℝ) (ha' : a ∈ f.roots.toFinset) (b : ℝ) (hb : b ∈ f.roots.toFinset) (hab : a < b) :
    ∃ x ∈ g.roots.toFinset, a < x ∧ x < b := by
  have h1 : f.eval a = 0 := (mem_roots h.nf).mp (Multiset.mem_toFinset.mp ha')
  have h2 : f.eval b = 0 := (mem_roots h.nf).mp (Multiset.mem_toFinset.mp hb)
  by_contra! hn
  have h3 (x : ℝ) (hx : x ∈ Set.Icc a b) : g.eval x ≠ 0 := by
    rcases hx.1.eq_or_lt with rfl|hax
    · exact ha _ h1
    rcases hx.2.eq_or_lt with rfl|hxb
    · exact ha _ h2
    exact fun he => hxb.not_ge (hn x (Multiset.mem_toFinset.mpr ((mem_roots h.ng).mpr he)) hax)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_zero (f := fun x => f.eval x / g.eval x)
    (f' := fun x => (f.derivative.eval x * g.eval x - f.eval x * g.derivative.eval x) / g.eval x ^ 2)
    hab (f.continuous.continuousOn.div g.continuous.continuousOn h3) (by simp [h1,h2])
    (fun x hx => (f.hasDerivAt x).fun_div (g.hasDerivAt x) (h3 x (Set.Ioo_subset_Icc_self hx)))
  have hw := h.wronskian ha x
  rcases (div_eq_zero_iff.mp he) with he|he
  · exact hw.ne' he
  exact pow_ne_zero 2 (h3 x (Set.Ioo_subset_Icc_self hx)) he

def Interlaces (f g : ℝ[X]) : Prop :=
  f.Splits (RingHom.id ℝ) ∧ g.Splits (RingHom.id ℝ) ∧
  ∀ (φ : ℝ → ℝ) (l u : ℝ), (∀ a ∈ f.roots, l ≤ φ a ∧ φ a ≤ u) →
    (∀ a ∈ f.roots, ∀ b ∈ g.roots, a ≤ b → φ a ≤ φ b) →
    (∀ b ∈ g.roots, ∀ a ∈ f.roots, b ≤ a → φ b ≤ φ a) →
    (f.roots.map φ).sum - (g.roots.map φ).sum ∈ Set.Icc l u

lemma Pair.coprime (h : Pair f g) (ha : Apart f g) : Interlaces f g := by
  have hn : f.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [count_roots,← not_lt,one_lt_rootMultiplicity_iff_isRoot h.nf]
    rintro ⟨h1,h2⟩
    rw [IsRoot.def] at h1 h2
    have ht := h.wronskian ha a
    simp [h1,h2] at ht
  let S := f.roots.toFinset
  let T := g.roots.toFinset
  have hc : S.card = g.natDegree + 1 :=
    (Multiset.toFinset_card_eq_card_iff_nodup.mpr hn).trans
      ((splits_iff_card_roots.mp (h.splits ha)).trans h.degree)
  have hs : S.Nonempty := card_pos.mp (by rw [hc]; omega)
  have ht : T.card = g.natDegree := by
    apply le_antisymm (g.roots.toFinset_card_le.trans g.card_roots')
    obtain ⟨u,hu,he⟩ := cover S T hs (h.between ha)
    have hx := card_le_card (show (S.erase (S.max' hs)).image u ⊆ T from
      image_subset_iff.mpr fun a ha => (he a ha).1)
    rw [card_image_of_injOn hu,card_erase_of_mem (max'_mem _ _),hc,Nat.add_sub_cancel] at hx
    exact hx
  have hg : g.roots.card = g.natDegree :=
    le_antisymm g.card_roots' (ht ▸ g.roots.toFinset_card_le)
  have hng : g.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (ht.trans hg.symm)
  refine ⟨h.splits ha,splits_iff_card_roots.mpr hg,?_⟩
  intro φ l u hb h1 h2
  have hcard : T.card + 1 = S.card := by rw [ht,hc]
  have hi := compare hs hcard (h.between ha) φ (fun _ ha _ hb h =>
    h1 _ (Multiset.mem_toFinset.mp ha) _ (Multiset.mem_toFinset.mp hb) h.le)
  have lo := compare (α := ℝᵒᵈ) (S := S) (T := T) hs hcard (by
    intro a ha' b hb' hab
    obtain ⟨x,hx,hbx,hxa⟩ := h.between ha b hb' a ha' hab
    exact ⟨x,hx,hxa,hbx⟩) (fun a => -φ a)
    (fun a ha' b hb' h => neg_le_neg (h2 _ (Multiset.mem_toFinset.mp hb')
      _ (Multiset.mem_toFinset.mp ha') (le_of_lt h)))
  have hl := (hb _ (Multiset.mem_toFinset.mp (min'_mem S hs))).1
  have hu := (hb _ (Multiset.mem_toFinset.mp (max'_mem S hs))).2
  change (∑ a ∈ S, -φ a) - (∑ a ∈ T, -φ a) ≤ -φ (S.min' hs) at lo
  rw [sum_neg_distrib,sum_neg_distrib] at lo
  have hS : (f.roots.map φ).sum = ∑ a ∈ S, φ a := by
    rw [sum_eq_multiset_sum,show S.val = f.roots from hn.dedup]
  have hT : (g.roots.map φ).sum = ∑ a ∈ T, φ a := by
    rw [sum_eq_multiset_sum,show T.val = g.roots from hng.dedup]
  rw [hS,hT]
  constructor <;> linarith

lemma Pair.interlaces (h : Pair f g) : Interlaces f g := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    by_cases ha : Apart f g
    · exact h.coprime ha
    unfold Apart at ha
    push Not at ha
    obtain ⟨x,hf,hg⟩ := ha
    obtain ⟨F,rfl⟩ := dvd_iff_isRoot.mpr (show f.IsRoot x from hf)
    obtain ⟨G,rfl⟩ := dvd_iff_isRoot.mpr (show g.IsRoot x from hg)
    have hF := right_ne_zero_of_mul h.nf
    have hG := right_ne_zero_of_mul h.ng
    have hd := h.degree
    rw [natDegree_mul (X_sub_C_ne_zero x) hF,natDegree_X_sub_C] at hn hd
    rw [natDegree_mul (X_sub_C_ne_zero x) hG,natDegree_X_sub_C] at hd
    have h' : Pair F G := by
      refine ⟨hF,hG,by omega,?_⟩
      intro z hz y hy he
      apply h.stable z hz y hy
      simp only [up,Polynomial.map_mul,eval_mul] at *
      linear_combination ((Polynomial.map Complex.ofRealHom (X - C x)).eval z) * he
    obtain ⟨hs,ht,hb⟩ := ih F.natDegree (by omega) h' rfl
    unfold Interlaces
    rw [splits_iff_card_roots,splits_iff_card_roots,roots_mul h.nf,roots_mul h.ng,
      roots_X_sub_C,natDegree_mul (X_sub_C_ne_zero x) hF,natDegree_mul (X_sub_C_ne_zero x) hG,
      natDegree_X_sub_C,Multiset.card_add,Multiset.card_add,Multiset.card_singleton,
      splits_iff_card_roots.mp hs,splits_iff_card_roots.mp ht]
    refine ⟨rfl,rfl,?_⟩
    intro φ l u hc hu hl
    have he := hb φ l u (fun a ha => hc a (Multiset.mem_add.mpr (.inr ha)))
      (fun a ha b hb' => hu a (Multiset.mem_add.mpr (.inr ha)) b (Multiset.mem_add.mpr (.inr hb')))
      (fun b hb' a ha => hl b (Multiset.mem_add.mpr (.inr hb')) a (Multiset.mem_add.mpr (.inr ha)))
    simpa using he

/-- The upper-ray counts differ by zero or one, including multiplicities. -/
theorem Pair.counts (h : Pair f g) (t : ℝ) :
    let φ := fun a : ℝ => if t < a then (1:ℝ) else 0
    (f.roots.map φ).sum - (g.roots.map φ).sum ∈ Set.Icc (0:ℝ) 1 := by
  intro φ
  have hm : Monotone φ := by
    intro a b hab
    unfold φ
    split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
  exact h.interlaces.2.2 φ 0 1 (fun _ _ => by unfold φ; split <;> simp)
    (fun _ _ _ _ h => hm h) (fun _ _ _ _ h => hm h)

def Nonpositive (f : ℝ[X]) := ∀ a ∈ f.roots, a ≤ 0
def logD (f : ℝ[X]) (x : ℝ) := f.derivative.eval x / f.eval x

theorem Pair.derivative_bound (h : Pair f g) (hf : Nonpositive f) (hg : Nonpositive g)
    {x : ℝ} (hx : 0 < x) : 0 ≤ logD f x - logD g x ∧ logD f x - logD g x ≤ 1/x := by
  have hp : f.eval x ≠ 0 := fun e => hx.not_ge (hf x ((mem_roots h.nf).mpr e))
  have hq : g.eval x ≠ 0 := fun e => hx.not_ge (hg x ((mem_roots h.ng).mpr e))
  obtain ⟨h1,h2,h3⟩ := h.interlaces
  rw [logD,logD,eval_derivative_div_eval_of_ne_zero_of_splits h1 hp,
    eval_derivative_div_eval_of_ne_zero_of_splits h2 hq]
  refine h3 _ 0 (1/x) ?_ ?_ ?_
  · intro a ha
    exact ⟨one_div_nonneg.mpr (by linarith [hf a ha]),
      one_div_le_one_div_of_le hx (by linarith [hf a ha])⟩
  · intro a ha b hb he
    exact one_div_le_one_div_of_le (by linarith [hg b hb]) (by linarith)
  intro b hb a ha he
  exact one_div_le_one_div_of_le (by linarith [hf a ha]) (by linarith)

theorem common_interlacer {f₁ f₂ : ℝ[X]} (h₁ : Pair f₁ g) (h₂ : Pair f₂ g)
    (hf₁ : Nonpositive f₁) (hf₂ : Nonpositive f₂) (hg : Nonpositive g) {x : ℝ} (hx : 0 < x) :
    logD f₁ x - logD f₂ x ≤ 1/x := by
  linarith [(h₁.derivative_bound hf₁ hg hx).2,(h₂.derivative_bound hf₂ hg hx).1]

end Gyires.HB
