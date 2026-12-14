import Gyires.Levels
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Theorem 3.1 and intersection probabilities (Corollary 3.2) -/
open Finset MeasureTheory
noncomputable section
namespace Gyires
variable {α : Type*}

def Rises (U : Finset α) (q : System α) : Prop :=
  ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → T ⊆ U → q S ≤ q T
def Falls (U : Finset α) (q : System α) : Prop :=
  ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → T ⊆ U → q T ≤ q S

variable [DecidableEq α] {U : Finset α} {q : System α} {k : ℕ}

lemma flag_data (hk : 1 ≤ k) {p : Flag α} (hp : p ∈ flags U k) :
    (p.1.erase p.2).Nonempty ∧ p.1.erase p.2 ⊆ p.1 ∧ p.1 ⊆ U := by
  obtain ⟨ht,hi⟩ := mem_sigma.mp hp
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp ht
  exact ⟨erased_nonempty (by omega) hi,erase_subset _ _,hu⟩

theorem Falls.compare (h : Falls U q) (hk : 1 ≤ k) (φ : ℝ → ℝ)
    (hφ : MonotoneOn φ (Set.range q)) :
    (∀ p ∈ flags U k, Y (φ ∘ q) p ≤ X (φ ∘ q) p) ∧
    Weak (flags U k) (Y (φ ∘ q)) (X (φ ∘ q)) ∧
    Super (flags U k) (X (φ ∘ q)) (Y (φ ∘ q)) := by
  have hh : ∀ p ∈ flags U k, Y (φ ∘ q) p ≤ X (φ ∘ q) p := by
    intro p hp
    obtain ⟨he,hs,ht⟩ := flag_data hk hp
    exact hφ ⟨_,rfl⟩ ⟨_,rfl⟩ (h he hs ht)
  exact ⟨hh, weak_of_le hh, super_of_ge hh⟩

theorem Rises.compare (h : Rises U q) (hk : 1 ≤ k) (φ : ℝ → ℝ)
    (hφ : MonotoneOn φ (Set.range q)) :
    (∀ p ∈ flags U k, X (φ ∘ q) p ≤ Y (φ ∘ q) p) ∧
    Weak (flags U k) (X (φ ∘ q)) (Y (φ ∘ q)) ∧
    Super (flags U k) (Y (φ ∘ q)) (X (φ ∘ q)) := by
  have hh : ∀ p ∈ flags U k, X (φ ∘ q) p ≤ Y (φ ∘ q) p := by
    intro p hp
    obtain ⟨he,hs,ht⟩ := flag_data hk hp
    exact hφ ⟨_,rfl⟩ ⟨_,rfl⟩ (h he hs ht)
  exact ⟨hh, weak_of_le hh, super_of_ge hh⟩

theorem Falls.quasi (h : Falls U q) (ha : Positive U q) : QuasiConcave U q := by
  intro T ht hm
  have hp := ha T ht (card_pos.mp (by omega))
  simpa only [degree, Bool.false_eq_true, if_false, deletion,prod_const] using
    (prod_le_prod (fun i _ => hp.le)
      (fun i hi => h (erased_nonempty hm hi) (erase_subset i T) ht) :
      (∏ _i ∈ T, q T) ≤ ∏ i ∈ T, q (T.erase i))

theorem Rises.quasi (h : Rises U q) (ha : Positive U q) : QuasiConvex U q := by
  intro T ht hm
  simpa only [degree, Bool.false_eq_true, if_false, deletion,prod_const] using
    (prod_le_prod (fun i hi =>
      (ha _ ((erase_subset i T).trans ht) (erased_nonempty hm hi)).le)
      (fun i hi => h (erased_nonempty hm hi) (erase_subset i T) ht) :
      (∏ i ∈ T, q (T.erase i)) ≤ ∏ _i ∈ T, q T)

theorem Rises.logs (h : Rises U q) (ha : Positive U q) (hk : 1 ≤ k) :
    Weak (flags U k) (X (Real.log ∘ q)) (Y (Real.log ∘ q)) := by
  apply weak_of_le
  intro p hp
  obtain ⟨he, hs, ht⟩ := flag_data hk hp
  exact Real.log_le_log (ha _ (hs.trans ht) he) (h he hs ht)

theorem Falls.logs (h : Falls U q) (ha : Positive U q) (hk : 1 ≤ k) :
    Weak (flags U k) (Y (Real.log ∘ q)) (X (Real.log ∘ q)) := by
  apply weak_of_le
  intro p hp
  obtain ⟨he, hs, ht⟩ := flag_data hk hp
  exact Real.log_le_log (ha _ ht (he.mono hs)) (h he hs ht)

theorem Falls.chain (h : Falls U q) (ha : Positive U q) (hk : 1 ≤ k) (hl : k < U.card) :
    normalized false U q (k+1) ≤ normalized false U q k := by
  apply normalized_ge_of_sum ha hk hl
  rw [show g false q = Real.log ∘ q by funext S; simp [g,scale]]
  exact (h.logs ha hk).total

theorem Rises.chain (h : Rises U q) (ha : Positive U q) (hk : 1 ≤ k) (hl : k < U.card) :
    normalized false U q k ≤ normalized false U q (k+1) := by
  apply normalized_le_of_sum ha hk hl
  rw [show g false q = Real.log ∘ q by funext S; simp [g,scale]]
  exact (h.logs ha hk).total

/- Equality throughout the chain, expressed by equality of each level with the last. -/
omit [DecidableEq α] in
theorem Falls.equality (h : Falls U q) (ha : Positive U q) (hu : U.Nonempty) :
    (∀ k, 1 ≤ k → k ≤ U.card → normalized false U q k = q U) ↔
    ∀ i ∈ U, q {i} = q U := by
  have hp := ha U (Subset.refl U) hu
  have hl (i) (hi : i ∈ U) := h (singleton_nonempty i) (singleton_subset_iff.mpr hi) (Subset.refl U)
  constructor
  · intro e i hi
    have en := congrArg Real.log (e 1 le_rfl (card_pos.mpr hu))
    rw [log_normalized false ha le_rfl,denom, if_neg Bool.false_ne_true, Nat.choose_one_right,
      P,powersetCard_one,prod_map] at en
    have hu' : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hu
    have ep : (∏ j ∈ U, q {j}) = ∏ _j ∈ U, q U := by
      change Real.log (∏ j ∈ U, q {j}) / (U.card:ℝ) = Real.log (q U) at en
      rw [prod_const]
      apply Real.log_injOn_pos (prod_pos fun j hj => hp.trans_le (hl j hj)) (pow_pos hp _)
      rw [Real.log_pow, mul_comm]
      exact (div_eq_iff hu'.ne').mp en
    by_contra hn
    have lt := prod_lt_prod (s := U) (f := fun _ => q U) (g := fun j => q {j})
      (fun _ _ => hp) hl ⟨i,hi,lt_of_le_of_ne (hl i hi) (Ne.symm hn)⟩
    exact lt.ne ep.symm
  · intro e k hk hku
    have eqv : ∀ S ∈ U.powersetCard k, q S = q U := by
      intro S hs
      obtain ⟨ht,hc⟩ := mem_powersetCard.mp hs
      have hne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨i,hi⟩ := (show ∃ i, i ∈ S from hne)
      exact le_antisymm ((h (singleton_nonempty i) (singleton_subset_iff.mpr hi) ht).trans_eq
        (e i (ht hi))) (h hne ht (Subset.refl U))
    have hd : 0 < (U.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hku
    apply Real.log_injOn_pos (normalized_pos false ha hk) hp
    rw [log_normalized false ha hk, P,prod_congr rfl eqv,prod_const,card_powersetCard,
      Real.log_pow,denom,if_neg Bool.false_ne_true,mul_div_cancel_left₀ _ hd.ne']

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : α → Set Ω)

def meetEvents (S : Finset α) : Set Ω := ⋂ i ∈ S, E i
def prob : System α := fun S => μ.real (meetEvents E S)

omit [DecidableEq α] in
lemma event_anti : Falls U (prob μ E) := by
  intro S T _ h _
  exact measureReal_mono (Set.biInter_subset_biInter_left (Finset.coe_subset.mpr h))

theorem intersections (hp : 0 < prob μ E U) (hk : 1 ≤ k) (hl : k < U.card) :
    Weak (flags U k) (Y (Real.log ∘ prob μ E)) (X (Real.log ∘ prob μ E)) ∧
    normalized false U (prob μ E) (k+1) ≤ normalized false U (prob μ E) k := by
  have h : Falls U (prob μ E) := event_anti μ E
  have ha : Positive U (prob μ E) :=
    fun _ hs he => hp.trans_le (h he hs (Subset.refl U))
  exact ⟨h.logs ha hk,h.chain ha hk hl⟩

omit [DecidableEq α] in
theorem intersections_equality (hmeas : ∀ i ∈ U, MeasurableSet (E i))
    (hu : U.Nonempty) (hp : 0 < prob μ E U) :
    (∀ k, 1 ≤ k → k ≤ U.card → normalized false U (prob μ E) k = prob μ E U) ↔
    ∀ i ∈ U, μ.real (E i \ meetEvents E U) = 0 := by
  have h : Falls U (prob μ E) := event_anti μ E
  have ha : Positive U (prob μ E) := fun _ hs he => hp.trans_le (h he hs (Subset.refl U))
  rw [h.equality ha hu]
  have hm : MeasurableSet (meetEvents E U) := MeasurableSet.biInter U.countable_toSet hmeas
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hs : meetEvents E U ⊆ E i := Set.iInter₂_subset i hi
  rw [measureReal_diff hs hm,sub_eq_zero]
  simp [prob,meetEvents]

end Probability
end Gyires
