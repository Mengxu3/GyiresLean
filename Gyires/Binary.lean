import Gyires.Perturbation

/-!
# The binary Gram permanent formula (Sections 7 and 8)

The finite proof expands by subsets. After summing over row permutations,
each subset of size k occurs k!(n-k)! times. This avoids a Gaussian integral.
-/
open Finset Equiv
noncomputable section
namespace Gyires
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

section Count
variable [Fintype β]

lemma transit {S T : Finset β} (hc : S.card = T.card) :
    ∃ π : Perm β, S.map π.toEmbedding = T := by
  let p := fun i => i ∈ S
  let q := fun i => i ∈ T
  have he : Fintype.card (Subtype p) = Fintype.card (Subtype q) := by
    simpa only [p,q,Fintype.card_coe] using hc
  let f := Fintype.equivOfCardEq he
  let g := Fintype.equivOfCardEq (show Fintype.card {i // ¬ p i} =
      Fintype.card {i // ¬ q i} by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,he])
  let π := (sumCompl p).symm.trans ((sumCongr f g).trans (sumCompl q))
  refine ⟨π,eq_of_subset_of_card_le ?_ (by rw [card_map,hc])⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  have hi' : (sumCompl p).symm i = Sum.inl (⟨i,hi⟩ : Subtype p) :=
    (sumCompl p).symm_apply_eq.mpr rfl
  change π i ∈ T
  simp only [π,Equiv.trans_apply,hi',Equiv.sumCongr_apply,Sum.map_inl,sumCompl_apply_inl]
  exact (f ⟨i,hi⟩).property

/-- Symmetrizing a function of a subset. -/
theorem sum_permuted (F : Finset β → ℂ) {S : Finset β} {k : ℕ} (hs : S.card = k) :
    (∑ π : Perm β, F (S.map π.toEmbedding)) =
      ((k.factorial:ℂ) * (Fintype.card β-k).factorial) *
      ∑ W ∈ (univ : Finset β).powersetCard k, F W := by
  let L := (univ : Finset β).powersetCard k
  have hnk : k ≤ Fintype.card β := hs ▸ card_le_univ S
  have hn : (L.card:ℂ) ≠ 0 := by
    have hh : 0 < L.card := card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hnk))
    exact_mod_cast hh.ne'
  have hv (W) (hw : W ∈ L) :
      (∑ π : Perm β, F (S.map π.toEmbedding)) = ∑ π : Perm β, F (W.map π.toEmbedding) := by
    obtain ⟨τ,rfl⟩ := transit (hs.trans (mem_powersetCard.mp hw).2.symm)
    symm
    refine (Fintype.sum_equiv (Equiv.mulRight τ) _ _ ?_)
    intro π
    rw [map_map]
    rfl
  have hi (π : Perm β) : (∑ W ∈ L, F (W.map π.toEmbedding)) = ∑ W ∈ L, F W := by
    have hh : L.map (mapEmbedding π.toEmbedding).toEmbedding = L := by
      rw [show L = (univ : Finset β).powersetCard k from rfl,← powersetCard_map,map_univ_equiv]
    exact (sum_map L (mapEmbedding π.toEmbedding).toEmbedding F).symm.trans (by rw [hh])
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ W ∈ L, ∑ π : Perm β, F (W.map π.toEmbedding) := by
      rw [← sum_congr (s₁ := L) rfl hv,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm,sum_congr rfl (fun π _ => hi π),sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm]
      rw [show (L.card:ℂ) = ((Fintype.card β).choose k : ℂ) by simp [L],
        ← mul_assoc, ← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hnk]

end Count

def formTerm (x y : α → ℂ) (S W : Finset α) :=
  (∏ i ∈ W, y i) * ∏ i ∈ S \ W, x i

def coeff (x y : α → ℂ) (S : Finset α) (k : ℕ) :=
  ∑ W ∈ S.powersetCard k, formTerm x y S W

def binaryGram (x y : α → ℂ) : Matrix α α ℂ :=
  fun i j => x i * star (x j) + y i * star (y j)

def energy (x y : α → ℂ) (S : Finset α) : ℝ :=
  ∑ k ∈ range (S.card+1), ((k.factorial:ℝ) * (S.card-k).factorial) *
    Complex.normSq (coeff x y S k)

lemma coeff_map (x y : α → ℂ) (f : β ↪ α) (T : Finset β) (k : ℕ) :
    coeff x y (T.map f) k = coeff (fun i => x (f i)) (fun i => y (f i)) T k := by
  rw [coeff,coeff,powersetCard_map,sum_map]
  refine sum_congr rfl fun W _ => ?_
  change formTerm x y (T.map f) (W.map f) = _
  rw [formTerm,← map_sdiff,prod_map,prod_map]
  rfl

lemma energy_map (x y : α → ℂ) (f : β ↪ α) (T : Finset β) :
    energy x y (T.map f) = energy (fun i => x (f i)) (fun i => y (f i)) T := by
  simp only [energy,card_map,coeff_map]

section Full
variable [Fintype β] (x y : β → ℂ)

lemma weight_binary (π : Perm β) :
    (∏ i, binaryGram x y (π i) i) =
      ∑ W ∈ (univ : Finset β).powerset, formTerm x y univ (W.map π.toEmbedding) *
        star (formTerm x y univ W) := by
  simp only [binaryGram, add_comm (x _ * _)]
  rw [prod_add]
  refine sum_congr rfl fun W _ => ?_
  have hc : univ \ W.map π.toEmbedding = (univ \ W).map π.toEmbedding := by
    rw [map_sdiff,map_univ_equiv]
  rw [formTerm,formTerm,hc,prod_map,prod_map,prod_mul_distrib,prod_mul_distrib,
    star_mul,star_prod,star_prod]
  simp only [Equiv.coe_toEmbedding]
  ring

theorem binary_full : (binaryGram x y).permanent = (energy x y univ : ℂ) := by
  rw [Matrix.permanent]
  simp_rw [weight_binary]
  rw [sum_comm,sum_powerset,energy,Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  have hc (W) (hw : W ∈ (univ : Finset β).powersetCard k) :
      (∑ π : Perm β, formTerm x y univ (W.map π.toEmbedding) * star (formTerm x y univ W)) =
        (((k.factorial:ℂ) * (Fintype.card β-k).factorial) * coeff x y univ k) *
          star (formTerm x y univ W) := by
    rw [← sum_mul,sum_permuted _ (mem_powersetCard.mp hw).2]
    rfl
  rw [sum_congr rfl hc,← mul_sum,← star_sum]
  change _ * star (coeff x y univ k) = _
  rw [mul_assoc,Complex.star_def,Complex.mul_conj]
  simp

end Full

theorem binary_permanent (x y : α → ℂ) (S : Finset α) :
    principal (binaryGram x y) S = (energy x y S : ℂ) := by
  let f : ↥S ↪ α := Function.Embedding.subtype (fun i => i ∈ S)
  have he := energy_map x y f univ
  rw [show (univ : Finset ↥S).map f = S by rw [univ_eq_attach]; exact attach_map_val] at he
  rw [he]
  exact binary_full (fun i => x (f i)) (fun i => y (f i))

theorem gram2_permanent (a : α → ℂ) (D : ℝ) (S : Finset α) :
    principal (gram2 a D) S = (energy a (fun _ => D) S : ℂ) :=
  binary_permanent a (fun _ => D) S

end Gyires
