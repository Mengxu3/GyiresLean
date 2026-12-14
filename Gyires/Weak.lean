import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Weak majorization without choosing a sorting permutation

For a finite coordinate set I, the sum of the r largest entries is the
maximum over all r-element subsets of I. Comparing the two maxima is
equivalent to asking that each subset on the left admit a witness of
the same size on the right. The minimum version uses the negated vectors.
-/

open Finset
noncomputable section
namespace Gyires
variable {α β : Type*}

/-- Compare sums of the largest r entries, for every r. -/
def Weak (I : Finset α) (x y : α → ℝ) : Prop :=
  ∀ s ⊆ I, ∃ t ⊆ I, t.card = s.card ∧ (∑ i ∈ s, x i) ≤ ∑ i ∈ t, y i

/-- Compare sums of the smallest r entries with the reverse inequality. -/
def Super (I : Finset α) (x y : α → ℝ) : Prop :=
  Weak I (fun i => -x i) (fun i => -y i)

variable {I : Finset α} {x y : α → ℝ}

theorem super_iff : Super I x y ↔
    ∀ s ⊆ I, ∃ t ⊆ I, t.card = s.card ∧ (∑ i ∈ t, y i) ≤ ∑ i ∈ s, x i := by
  simp only [Super, Weak, sum_neg_distrib, neg_le_neg_iff]

theorem Weak.total (h : Weak I x y) : (∑ i ∈ I, x i) ≤ ∑ i ∈ I, y i := by
  obtain ⟨t, ht, he, hle⟩ := h I (Subset.refl I)
  rwa [eq_of_subset_of_card_le ht he.ge] at hle

theorem Super.total (h : Super I x y) : (∑ i ∈ I, y i) ≤ ∑ i ∈ I, x i := by
  simpa only [sum_neg_distrib, neg_le_neg_iff] using Weak.total h

theorem weak_of_le (h : ∀ i ∈ I, x i ≤ y i) : Weak I x y :=
  fun s hs => ⟨s, hs, rfl, sum_le_sum fun i hi => h i (hs hi)⟩

theorem super_of_ge (h : ∀ i ∈ I, y i ≤ x i) : Super I x y :=
  weak_of_le fun i hi => neg_le_neg (h i hi)

/-- Removing a minimum cannot lower the mean. This proves the required
subset bound for every cardinality, including 0. -/
lemma select_ge (I : Finset α) (x : α → ℝ) (c : ℝ)
    (h : (I.card : ℝ) * c ≤ ∑ i ∈ I, x i) (r : ℕ) (hr : r ≤ I.card) :
    ∃ t ⊆ I, t.card = r ∧ (r : ℝ) * c ≤ ∑ i ∈ t, x i := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases hr.eq_or_lt with he|hlt
    · exact ⟨I, Subset.refl I, he.symm, he.symm ▸ h⟩
    obtain ⟨i, hi, hmin⟩ := I.exists_min_image x (card_pos.mp (by omega))
    have he := card_erase_of_mem hi
    have sub : I.erase i ⊆ I := erase_subset _ _
    have hs : ((I.erase i).card : ℝ) * c ≤ ∑ j ∈ I.erase i, x j := by
      by_cases hc : c ≤ x i
      · simpa only [sum_const, nsmul_eq_mul] using
          (sum_le_sum fun j hj => hc.trans (hmin j (sub hj)) :
            (∑ _j ∈ I.erase i, c) ≤ ∑ j ∈ I.erase i, x j)
      have he' : (I.card : ℝ) = ((I.erase i).card : ℝ) + 1 := by
        exact_mod_cast (show I.card = (I.erase i).card + 1 by omega)
      rw [he', add_mul, one_mul] at h
      linarith [sum_erase_add I x hi]
    obtain ⟨t, ht, ht', hv⟩ := ih _ (erase_ssubset hi) hs (by omega)
    exact ⟨t, ht.trans sub, ht', hv⟩

theorem weak_const_iff (c : ℝ) :
    Weak I (fun _ => c) x ↔ (I.card : ℝ) * c ≤ ∑ i ∈ I, x i := by
  constructor
  · intro h
    simpa only [sum_const, nsmul_eq_mul] using h.total
  · intro h s hs
    simpa only [sum_const, nsmul_eq_mul] using select_ge I x c h _ (card_le_card hs)

theorem super_const_iff (c : ℝ) :
    Super I (fun _ => c) x ↔ (∑ i ∈ I, x i) ≤ (I.card : ℝ) * c := by
  simp only [Super, weak_const_iff, sum_neg_distrib, mul_neg, neg_le_neg_iff]

/-- Concatenate the witnesses from each block. -/
theorem weak_sigma (J : α → Finset β) (x y : (Σ _ : α, β) → ℝ)
    (h : ∀ i ∈ I, Weak (J i) (fun j => x ⟨i,j⟩) (fun j => y ⟨i,j⟩)) :
    Weak (I.sigma J) x y := by
  classical
  intro s hs
  let u : α → Finset β := fun i => (J i).filter fun j => Sigma.mk i j ∈ s
  have hu : I.sigma u = s := by
    ext ⟨i,j⟩
    simp only [mem_sigma, u, mem_filter]
    exact ⟨fun h' => h'.2.2, fun h' =>
      ⟨(mem_sigma.mp (hs h')).1, (mem_sigma.mp (hs h')).2, h'⟩⟩
  have hex : ∀ i, ∃ v ⊆ J i, v.card = (u i).card ∧
      (i ∈ I → (∑ j ∈ u i, x ⟨i,j⟩) ≤ ∑ j ∈ v, y ⟨i,j⟩) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨v, hv, he, hl⟩ := h i hi (u i) (filter_subset _ _)
      exact ⟨v,hv,he,fun _ => hl⟩
    exact ⟨u i,filter_subset _ _,rfl,fun h' => (hi h').elim⟩
  choose v hv he hl using hex
  refine ⟨I.sigma v, ?_, ?_, ?_⟩
  · intro a ha
    exact mem_sigma.mpr ⟨(mem_sigma.mp ha).1, hv _ (mem_sigma.mp ha).2⟩
  · rw [← hu, card_sigma, card_sigma]
    exact sum_congr rfl (fun i _ => he i)
  · rw [← hu, sum_sigma, sum_sigma]
    exact sum_le_sum hl

theorem super_sigma (J : α → Finset β) (x y : (Σ _ : α, β) → ℝ)
    (h : ∀ i ∈ I, Super (J i) (fun j => x ⟨i,j⟩) (fun j => y ⟨i,j⟩)) :
    Super (I.sigma J) x y :=
  weak_sigma J (fun p => -x p) (fun p => -y p) h

end Gyires
