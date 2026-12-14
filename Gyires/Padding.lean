import Gyires.Reality
import Gyires.Cross
import Gyires.Correlation

/-! Isolated coordinates preserve the deletion ratio. -/
open Finset Matrix
open scoped ComplexOrder
noncomputable section
namespace Gyires
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {A : Matrix α α ℂ} {B : Matrix β β ℂ}

lemma principal_map (e : α ↪ β) (he : ∀ i j, B (e i) (e j) = A i j) (S : Finset α) :
    principal B (S.map e) = principal A S := by
  let f : ↥S → ↥(S.map e) := fun i => ⟨e i.val,mem_map.mpr ⟨_,i.property,rfl⟩⟩
  let u := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)),by simp⟩)
  let P := B.submatrix (fun i : ↥(S.map e) => i.val) (fun j : ↥(S.map e) => j.val)
  have hx : P.submatrix u u = A.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val) := by
    ext i j; exact he i.val j.val
  change P.permanent = _
  rw [← Words.perm_equiv u P,hx]
  rfl

lemma ratio_map (e : α ↪ β) (he : ∀ i j, B (e i) (e j) = A i j) (S : Finset α) :
    ratio (realPer B) (S.map e) = ratio (realPer A) S := by
  unfold ratio deletion realPer
  rw [card_map,prod_map]
  simp_rw [← map_erase,principal_map e he]

lemma isolated {i : α} {S : Finset α} (hi : i ∉ S)
    (hx : ∀ j, A i j = if i = j then 1 else 0) :
    principal A (insert i S) = principal A S := by
  rw [Minors.principal_eq,Minors.row _ (mem_insert_self _ _),sum_eq_single i,hx,
    if_pos rfl,one_mul,erase_insert hi,Minors.principal_eq]
  · intro j _ hn; rw [hx,if_neg (Ne.symm hn),zero_mul]
  simp

theorem padding {S T : Finset α} (hs : S ⊆ T) (hn : S.Nonempty)
    (hp : 0 < realPer A S)
    (hx : ∀ i ∈ T, i ∉ S → ∀ j, A i j = if i = j then 1 else 0) :
    ratio (realPer A) T = ratio (realPer A) S ∧ realPer A T = realPer A S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : S = T
    · subst S; exact ⟨rfl,rfl⟩
    obtain ⟨i,hi,hin⟩ := exists_of_ssubset (show S ⊂ T from
      ⟨hs,fun hh => he (Subset.antisymm hs hh)⟩)
    let W := T.erase i
    have hw : S ⊆ W := subset_erase.mpr ⟨hs,hin⟩
    obtain ⟨hr,heq⟩ := ih W (erase_ssubset hi) hw (fun j hj => hx j (mem_erase.mp hj).2)
    have hi' : i ∉ W := notMem_erase _ _
    have h0 (V : Finset α) (hv : i ∉ V) : realPer A (insert i V) = realPer A V :=
      congrArg Complex.re (isolated hv (hx i hi hin))
    have he' : insert i W = T := insert_erase hi
    have hn' : 1 ≤ W.card := card_pos.mpr (hn.mono hw)
    rw [← he']
    refine ⟨Eq.trans ?_ hr,(h0 W hi').trans heq⟩
    have he'' (j) (_hj : j ∈ W) :
        realPer A ((insert i W).erase j) = realPer A (W.erase j) := by
      have hne : i ≠ j := fun hh => hi' (hh ▸ _hj)
      rw [erase_insert_of_ne hne,h0 _ (fun hh => hi' (mem_erase.mp hh).2)]
    unfold ratio deletion
    rw [h0 W hi',card_insert_of_notMem hi',prod_insert hi',erase_insert hi',
      prod_congr rfl he'',Nat.add_sub_cancel,
      show (realPer A W)^W.card = realPer A W * (realPer A W)^(W.card-1) by
        rw [← pow_succ',Nat.sub_add_cancel hn'],
      mul_div_mul_left _ _ (show realPer A W ≠ 0 by rw [heq]; exact hp.ne')]

theorem normalize_correlation [Fintype α] (ha : A.PosDef) (d : α → ℝ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, A i i = (d i:ℂ)) :
    ∃ M : Matrix α α ℂ, M.PosDef ∧ (∀ i, M i i = 1) ∧
      ratio (realPer M) univ = ratio (realPer A) univ := by
  let v := fun i => ((Real.sqrt (d i))⁻¹ : ℂ)
  have hv (i : α) : v i ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (hd i)).ne')
  let M := twoSided A v (fun i => star (v i))
  have h1 : M = diagonal v * A * (diagonal v)ᴴ := by
    have hstar : (diagonal v)ᴴ = diagonal (fun i => star (v i)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      simp [conjTranspose_apply,diagonal_apply_ne _ hij,diagonal_apply_ne _ (Ne.symm hij)]
    rw [hstar]
    ext i j
    rw [mul_diagonal,diagonal_mul]
    simp [M,twoSided,mul_right_comm]
  refine ⟨M,?_,?_,diagonal_invariance A v hv⟩
  · rw [h1]
    apply ha.mul_mul_conjTranspose_same
    intro x y h
    funext i
    have hh := congrFun h i
    simp only [vecMul_diagonal] at hh
    exact mul_right_cancel₀ (hv i) hh
  intro i
  simp only [M,twoSided,he,v,Complex.star_def,map_inv₀,Complex.conj_ofReal]
  rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt (hd i).le,inv_mul_cancel₀
    (Complex.ofReal_ne_zero.mpr (hd i).ne')]

theorem target_embed [Fintype α] [Fintype β] [Nonempty α] (e : α ↪ β)
    (a : α → ℂ) {D m : ℝ} (hd : 0 < D) (hm : 0 < m) :
    ∃ M : Matrix β β ℂ, M.PosDef ∧ (∀ i, M i i = 1) ∧
      ratio (realPer M) univ = ratio (realPer (target a D m)) univ := by
  let x := Function.extend e a (fun _ => 0)
  let y := Function.extend e (fun _ => (D:ℂ)) (fun _ => 0)
  let d := Function.extend e (diagonal2 a D) (fun _ => 1)
  let B : Matrix β β ℂ := m • (vecMulVec x (star x) + vecMulVec y (star y)) +
    diagonal (fun i => (d i:ℂ))
  have hd' (i) : 0 < d i := by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      simpa [d,e.injective.extend_apply] using diagonal2_pos a hd j
    simp [d,Function.extend_apply' _ _ _ h]
  have hb : B.PosDef := by
    unfold B
    rw [add_comm]
    exact (PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (hd' i))).add_posSemidef
      (((posSemidef_vecMulVec_self_star x).add (posSemidef_vecMulVec_self_star y)).smul hm.le)
  have he (i j) : B (e i) (e j) = target a D m i j := by
    simp [B,x,y,d,target,gram2,vecMulVec,diagonal_apply,e.injective.extend_apply,e.injective.eq_iff]
  let S := (univ : Finset α).map e
  have hs : 0 < realPer B S := by
    rw [realPer,principal_map e he]
    exact target_pos a hd hm univ
  have hx : ∀ i ∈ (univ : Finset β), i ∉ S → ∀ j, B i j = if i = j then 1 else 0 := by
    intro i _ hi j
    have hn : ¬∃ a, e a = i := by simpa [S] using hi
    simp [B,x,y,d,Function.extend_apply' _ _ _ hn,vecMulVec,diagonal_apply]
  have hr := (padding (subset_univ S) univ_nonempty.map hs hx).1.trans (ratio_map e he univ)
  let b := fun i => m*(Complex.normSq (x i) + Complex.normSq (y i)) + d i
  have hpos : ∀ i, 0 < b i := fun i => add_pos_of_nonneg_of_pos
    (mul_nonneg hm.le (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))) (hd' i)
  have hdiag : ∀ i, B i i = (b i : ℂ) := by
    intro i
    simp [B,b,vecMulVec,Complex.real_smul,Complex.mul_conj,mul_add]
  obtain ⟨M,hpd,hu,hr'⟩ := normalize_correlation hb b hpos hdiag
  exact ⟨M,hpd,hu,hr'.trans hr⟩

end Gyires
