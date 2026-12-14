import Gyires.Levels
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Products of matrix entries (Theorem 4.1)

We prove the deletion identity used by Gyires in the proof of his Theorem
2.3 (specialization of (2.10)), then the pairwise criterion and its equality case.
-/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*}

def entries (A : Matrix α α ℝ) (S : Finset α) := ∏ i ∈ S, ∏ j ∈ S, A i j

lemma entries_pos {A : Matrix α α ℝ} (ha : ∀ i j, 0 < A i j) (U : Finset α) :
    Positive U (entries A) := by
  intro S _ _
  exact prod_pos fun i _ => prod_pos fun j _ => ha i j

section
variable [DecidableEq α]

lemma prod_erase_all (S : Finset α) (f : α → ℝ) :
    (∏ i ∈ S, ∏ j ∈ S.erase i, f j) = (∏ j ∈ S, f j) ^ (S.card-1) := by
  have he (i : α) : S.erase i = S.filter (fun j => j ≠ i) := by ext; simp [and_comm]
  simp only [he, prod_filter]
  rw [prod_comm, ← prod_pow]
  refine prod_congr rfl fun j hj => ?_
  rw [← prod_filter,show S.filter (fun i => j ≠ i) = S.erase j by
    ext; simp [and_comm,ne_comm],prod_const,card_erase_of_mem hj]

lemma deletion_entries (A : Matrix α α ℝ) (S : Finset α) :
    deletion (entries A) S * (∏ i ∈ S, ∏ j ∈ S.erase i, A j i) =
      entries A S ^ (S.card-1) := by
  unfold deletion entries
  rw [← prod_mul_distrib, ← prod_erase_all]
  apply prod_congr rfl
  intro i hi
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun j _ => prod_erase_mul S (fun k => A j k) hi)
end

variable [LinearOrder α] {A : Matrix α α ℝ} {U S : Finset α}
def pairs (S : Finset α) : Finset (α × α) := (S ×ˢ S).filter (fun t => t.1 < t.2)
def pairWeight (A : Matrix α α ℝ) (p : α × α) := A p.1 p.2 * A p.2 p.1

lemma offdiag_pairs (A : Matrix α α ℝ) (S : Finset α) :
    (∏ i ∈ S, ∏ j ∈ S.erase i, A j i) = ∏ p ∈ pairs S, pairWeight A p := by
  let u := fun i j => if i < j then A i j else 1
  let v := fun i j => if i < j then A j i else 1
  have he (i : α) : S.erase i = S.filter (fun j => j ≠ i) := by ext; simp [and_comm]
  calc
    _ = ∏ i ∈ S, ∏ j ∈ S, u j i * v i j := by
      refine prod_congr rfl fun i _ => ?_
      rw [he,prod_filter]
      refine prod_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with h|h|h
      · simp [u,v,h,h.not_gt,h.ne]
      · simp [u,v,h]
      · simp [u,v,h,h.not_gt,h.ne']
    _ = (∏ i ∈ S, ∏ j ∈ S, u i j) * ∏ i ∈ S, ∏ j ∈ S, v i j := by
      simp only [prod_mul_distrib]
      rw [prod_comm (f := fun i j => u j i)]
    _ = _ := by
      unfold pairs
      rw [prod_filter,prod_product,← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      by_cases hij : i < j <;> simp [pairWeight,u,v,hij]

theorem product_ratio (ha : ∀ i j, 0 < A i j) (hm : 2 ≤ S.card) :
    entries A S ^ (S.card-1) / deletion (entries A) S =
      ∏ p ∈ pairs S, pairWeight A p := by
  rw [div_eq_iff ((entries_pos ha S).del (Subset.refl S) hm).ne',mul_comm,← offdiag_pairs]
  exact (deletion_entries A S).symm

lemma pairs_two {i j : α} (hi : i < j) : pairs {i,j} = {(i,j)} := by
  ext ⟨a,b⟩
  simp only [pairs,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> simp_all [lt_asymm]
  · rintro ⟨rfl,rfl⟩
    simp [hi]

lemma pairs_mono (hs : S ⊆ U) : pairs S ⊆ pairs U := by
  intro p hp
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hs (mem_product.mp h).1,hs (mem_product.mp h).2⟩,h'⟩

theorem entries_convex_iff (ha : ∀ i j, 0 < A i j) :
    Convex U (entries A) ↔ ∀ i ∈ U, ∀ j ∈ U, i < j → 1 ≤ A i j * A j i := by
  constructor
  · intro h i hi j hj hij
    have hc := (card_pair hij.ne).ge
    have he := h {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) hc
    change _ ≤ entries A _ ^ (({i,j} : Finset α).card-1) at he
    rw [← one_le_div ((entries_pos ha _).del (Subset.refl _) hc),product_ratio ha hc,
      pairs_two hij,prod_singleton] at he
    exact he
  · intro h S hs hm
    change _ ≤ entries A S ^ (S.card-1)
    rw [← one_le_div ((entries_pos ha _).del (Subset.refl _) hm),product_ratio ha hm]
    have he : ∀ p ∈ pairs S, (1:ℝ) ≤ pairWeight A p := by
      intro p hp
      obtain ⟨hm',hlt⟩ := mem_filter.mp (pairs_mono hs hp)
      exact h _ (mem_product.mp hm').1 _ (mem_product.mp hm').2 hlt
    simpa using prod_le_prod (fun _ _ => zero_le_one) he

theorem entries_concave_iff (ha : ∀ i j, 0 < A i j) :
    Concave U (entries A) ↔ ∀ i ∈ U, ∀ j ∈ U, i < j → A i j * A j i ≤ 1 := by
  constructor
  · intro h i hi j hj hij
    have hc := (card_pair hij.ne).ge
    have he := h {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) hc
    change entries A _ ^ (({i,j} : Finset α).card-1) ≤ _ at he
    rw [← div_le_one ((entries_pos ha _).del (Subset.refl _) hc),product_ratio ha hc,
      pairs_two hij,prod_singleton] at he
    exact he
  · intro h S hs hm
    change entries A S ^ (S.card-1) ≤ _
    rw [← div_le_one ((entries_pos ha _).del (Subset.refl _) hm),product_ratio ha hm]
    refine prod_le_one (fun p _ => (mul_pos (ha _ _) (ha _ _)).le) ?_
    intro p hp
    obtain ⟨hm',hlt⟩ := mem_filter.mp (pairs_mono hs hp)
    exact h _ (mem_product.mp hm').1 _ (mem_product.mp hm').2 hlt

theorem entries_equality (ha : ∀ i j, 0 < A i j) (hs : S ⊆ U) (hm : 2 ≤ S.card)
    (hc : Convex U (entries A) ∨ Concave U (entries A)) :
    deletion (entries A) S = entries A S ^ (S.card-1) ↔
      ∀ p ∈ pairs S, pairWeight A p = 1 := by
  rw [eq_comm, ← div_eq_one_iff_eq ((entries_pos ha _).del (Subset.refl _) hm).ne',
    product_ratio ha hm]
  refine ⟨?_,fun h => prod_eq_one h⟩
  intro h p hp
  have eq : (∏ t ∈ pairs S, pairWeight A t) = ∏ _t ∈ pairs S, (1:ℝ) := by simpa
  by_contra hn
  rcases hc with hc|hc
  · have he : ∀ t ∈ pairs S, 1 ≤ pairWeight A t := by
      intro t ht
      obtain ⟨hr,hl⟩ := mem_filter.mp (pairs_mono hs ht)
      exact (entries_convex_iff ha).mp hc _ (mem_product.mp hr).1 _ (mem_product.mp hr).2 hl
    exact (prod_lt_prod (fun _ _ => one_pos) he
      ⟨p,hp,lt_of_le_of_ne (he p hp) (Ne.symm hn)⟩).ne eq.symm
  · have he : ∀ t ∈ pairs S, pairWeight A t ≤ 1 := by
      intro t ht
      obtain ⟨hr,hl⟩ := mem_filter.mp (pairs_mono hs ht)
      exact (entries_concave_iff ha).mp hc _ (mem_product.mp hr).1 _ (mem_product.mp hr).2 hl
    exact (prod_lt_prod (fun t _ => mul_pos (ha t.1 t.2) (ha t.2 t.1)) he
      ⟨p,hp,lt_of_le_of_ne (he p hp) hn⟩).ne eq
end Gyires
