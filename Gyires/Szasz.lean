import Gyires.Compression

/-! The introductory spectral comparison in its convex-test formulation
and Szász's inequalities with the local and global equality cases. -/
open Finset Matrix
open scoped ComplexOrder
noncomputable section
namespace Gyires.Spectral
variable {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ} {k : ℕ} {U : Finset α}

omit [Fintype α] in
/-- Testing against every convex function includes both signs of every
affine function. The multiplicities on the two levels are n-k and k. -/
theorem spectral_majorization (h : A.IsHermitian) (U : Finset α) (k : ℕ)
    {φ : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ φ) :
    ((U.card - k : ℕ):ℝ) * (∑ S ∈ U.powersetCard k, spectrum h φ S) ≤
      k * ∑ T ∈ U.powersetCard (k+1), spectrum h φ T := by
  rw [← sum_X,flags,sum_sigma,mul_sum]
  apply sum_le_sum
  intro T ht
  have he := (local_trace h T hc.neg (fun _ => Set.mem_univ _)).1
  have hx (W) : spectrum h (-φ) W = -spectrum h φ W := by simp [spectrum,sp]
  simp only [hx,sum_neg_distrib,(mem_powersetCard.mp ht).2,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right,mul_neg,neg_le_neg_iff] at he
  exact he

def detR (A : Matrix α α ℂ) (T : Finset α) := (sub A T).det.re

omit [Fintype α] in
lemma det_formula (h : A.IsHermitian) (T : Finset α) :
    (sub A T).det = ((∏ i, (h.submatrix (fun a : ↥T => a.val)).eigenvalues i : ℝ):ℂ) := by
  rw [Complex.ofReal_prod]
  exact (h.submatrix (fun a : ↥T => a.val)).det_eq_prod_eigenvalues

lemma det_pos (h : A.PosDef) (T : Finset α) : 0 < detR A T := by
  rw [detR,det_formula h.isHermitian,Complex.ofReal_re]
  exact prod_pos fun i _ => (pd_sub h _ Subtype.val_injective).eigenvalues_pos i

omit [Fintype α] in
lemma real_det (h : A.IsHermitian) (T : Finset α) : (sub A T).det = (detR A T:ℂ) := by
  rw [detR,det_formula h,Complex.ofReal_re]

lemma spectrum_log (h : A.PosDef) (T : Finset α) :
    spectrum h.isHermitian Real.log T = Real.log (detR A T) := by
  rw [detR,det_formula h.isHermitian,Complex.ofReal_re,Real.log_prod _ _
    (fun i _ => ((pd_sub h _ Subtype.val_injective).eigenvalues_pos i).ne')]
  rfl

lemma diagonal_formula (h : A.PosDef) {T : Finset α} (hd : DiagOn A T) :
    detR A T = ∏ i ∈ T, (A i i).re := by
  have he : sub A T = diagonal (fun i : ↥T => A i.val i.val) := by
    ext i j
    by_cases hij : i = j
    · subst j; rw [diagonal_apply_eq]; rfl
    rw [diagonal_apply_ne _ hij]
    exact hd _ i.property _ j.property (fun h => hij (Subtype.ext h))
  have hh (i : α) : A i i = ((A i i).re:ℂ) := by
    have hh := h.isHermitian.apply i i
    exact Complex.ext rfl (by simpa using (Complex.conj_eq_iff_im.mp hh))
  apply Complex.ofReal_injective
  rw [← real_det h.isHermitian,he,det_diagonal,Complex.ofReal_prod,prod_subtype T
    (p := fun i => i ∈ T) (fun _ => Iff.rfl)]
  exact prod_congr rfl fun i _ => hh i.val

theorem local_det (h : A.PosDef) (T : Finset α) (ht : 2 ≤ T.card) :
    detR A T ^ (T.card-1) ≤ deletion (detR A) T ∧
      (detR A T ^ (T.card-1) = deletion (detR A) T ↔ DiagOn A T) := by
  have hd := local_trace h.isHermitian T strictConcaveOn_log_Ioi.concaveOn
    (fun i => (pd_sub h _ Subtype.val_injective).eigenvalues_pos i)
  have hn : Positive T (detR A) := fun _ _ _ => det_pos h _
  have h1 := hn.del (Subset.refl T) ht
  have h2 := pow_pos (det_pos h T) (T.card-1)
  have h3 : Real.log (deletion (detR A) T) = ∑ i ∈ T, Real.log (detR A (T.erase i)) :=
    Real.log_prod _ _ fun _ _ => (det_pos h _).ne'
  simp only [spectrum_log h] at hd
  have hh : Real.log (detR A T ^ (T.card-1)) = ((T.card:ℝ)-1) * Real.log (detR A T) := by
    rw [Real.log_pow,Nat.cast_sub (by omega : 1 ≤ T.card),Nat.cast_one]
  refine ⟨(Real.log_le_log_iff h2 h1).mp (by rw [hh,h3]; exact hd.1),?_,?_⟩
  · intro he
    exact hd.2 strictConcaveOn_log_Ioi (by rw [← hh,← h3,he])
  intro he
  rw [diagonal_formula h he,deletion,← prod_erase_all]
  exact prod_congr rfl fun i _ => (diagonal_formula h (T := T.erase i)
    (fun a ha b hb => he a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)).symm

theorem szasz (h : A.PosDef) (hk : 1 ≤ k) (hn : k < U.card) :
    normalized true U (detR A) (k+1) ≤ normalized true U (detR A) k ∧
    (normalized true U (detR A) (k+1) = normalized true U (detR A) k ↔ DiagOn A U) := by
  have hp : Positive U (detR A) := fun _ _ _ => det_pos h _
  have hq : Concave U (detR A) := fun T _ ht => (local_det h T ht).1
  refine ⟨hq.propagate hp hk hn,?_⟩
  obtain ⟨c,hc,hx,hy⟩ := common_factor true hp hk hn
  let z := g true (detR A)
  let l := fun T : Finset α => (T.card:ℝ) * z T
  let r := fun T : Finset α => ∑ i ∈ T, z (T.erase i)
  have he : (normalized true U (detR A) (k+1) = normalized true U (detR A) k) ↔
      ∑ T ∈ U.powersetCard (k+1), l T = ∑ T ∈ U.powersetCard (k+1), r T := by
    simp only [flags,sum_sigma,X,Y,sum_const,nsmul_eq_mul] at hx hy
    unfold l r z
    rw [hy,hx,mul_right_inj' hc.ne']
    exact ⟨congrArg Real.log, Real.log_injOn_pos (normalized_pos true hp (by omega : 1 ≤ k+1))
      (normalized_pos true hp hk)⟩
  have each (T) (ht : T ∈ U.powersetCard (k+1)) :
      l T ≤ r T ∧ (l T = r T ↔ DiagOn A T) := by
    obtain ⟨hs,he'⟩ := mem_powersetCard.mp ht
    have hm : 2 ≤ T.card := by omega
    obtain ⟨a,b⟩ := scaled_logs true hp hs hm
    have hp' := hp.del hs hm
    have hp'' := pow_pos (det_pos h T) (degree true T.card)
    have hz := scale_pos true (show 0 < T.card-1 by omega)
    obtain ⟨h1,h2⟩ := local_det h T hm
    change _ ^ degree true T.card ≤ _ at h1
    change _ ^ degree true T.card = _ ↔ _ at h2
    rw [← Real.log_le_log_iff hp'' hp',a,b,mul_le_mul_iff_right₀ hz] at h1
    have logEq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
        Real.log x = Real.log y ↔ x = y := ⟨Real.log_injOn_pos hx hy,congrArg Real.log⟩
    rw [← logEq hp'' hp',a,b,mul_right_inj' hz.ne'] at h2
    exact ⟨h1,h2⟩
  rw [he,sum_eq_sum_iff_of_le (fun T ht => (each T ht).1)]
  constructor
  · intro he' i hi j hj hij
    obtain ⟨T,hs,ht,hcard⟩ := exists_subsuperset_card_eq (show ({i,j}:Finset α) ⊆ U by
      exact insert_subset hi (singleton_subset_iff.mpr hj)) (by rw [card_pair hij]; omega : ({i,j}:Finset α).card ≤ k+1) hn
    have ht' := mem_powersetCard.mpr ⟨ht,hcard⟩
    exact (each T ht').2.mp (he' T ht') i (hs (by simp)) j (hs (by simp)) hij
  exact fun hd T ht => (each T ht).2.mpr (fun a ha b hb =>
    hd a ((mem_powersetCard.mp ht).1 ha) b ((mem_powersetCard.mp ht).1 hb))

end Gyires.Spectral
