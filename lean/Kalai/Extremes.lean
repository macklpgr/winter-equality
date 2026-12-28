import Kalai.Exposed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp

/-!
# Two intermediate exposed faces

On the indices outside A but inside Y, divide a separating linear form
by an exposing form of A. The minimum and maximum ratios are distinct.
Their level sets yield the two intermediate faces needed for a diamond.
-/

noncomputable section
open Finset Module Submodule
open scoped Classical
namespace Kalai.Exposed

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E) {A Y : Face v}

private theorem variation (hr : rank v A + 2 ≤ rank v Y) :
    ∃ (p q : ι) (h : E →ₗ[ℝ] ℝ), p ∈ Y.val ∧ p ∉ A.val ∧ q ∈ Y.val ∧ q ∉ A.val ∧
      space v A ≤ LinearMap.ker h ∧ h (v p) = 0 ∧ h (v q) ≠ 0 := by
  obtain ⟨p,hp,ho⟩ := exists_outside v (show rank v A < rank v Y by omega)
  let S := space v A ⊔ ℝ ∙ v p
  have e : finrank ℝ S = rank v A + 1 := finrank_sup_span_singleton ho
  have nl : ¬ space v Y ≤ S := by
    intro le
    have lt := finrank_mono le
    change rank v Y ≤ finrank ℝ S at lt
    omega
  have nq : ∃ q ∈ Y.val, v q ∉ S := by
    by_contra! hn
    apply nl
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hn i hi
  obtain ⟨q,hq,hoq⟩ := nq
  obtain ⟨h,hn,hs⟩ := exists_le_ker_of_notMem hoq
  have ha : space v A ≤ S := le_sup_left
  have hb : ℝ ∙ v p ≤ S := le_sup_right
  exact ⟨p,q,h,hp,fun h => ho (mem_space v h),hq,fun h => hoq (ha (mem_space v h)),
    ha.trans hs,LinearMap.mem_ker.mp (hs (hb (mem_span_singleton_self _))),hn⟩

theorem extremes (h : A ≤ Y) (hr : rank v A + 2 ≤ rank v Y) :
    ∃ Z W : Face v, A < Z ∧ Z < Y ∧ A < W ∧ W < Y ∧ Z ≠ W := by
  obtain ⟨p,q,g,hp,hpa,hq,hqa,hg,gp,gq⟩ := variation v hr
  obtain ⟨f,hf,hA⟩ := A.property
  let U := univ.filter (fun i => i ∈ Y.val ∧ i ∉ A.val)
  let t (i : ι) := g (v i) / f (v i)
  have pv : ∀ i, i ∉ A.val → 0 < f (v i) :=
    fun i hi => lt_of_le_of_ne (hf i) (Ne.symm (mt (hA i).mpr hi))
  have pu : p ∈ U := mem_filter.mpr ⟨mem_univ _,hp,hpa⟩
  have qu : q ∈ U := mem_filter.mpr ⟨mem_univ _,hq,hqa⟩
  obtain ⟨a,ha,low⟩ := U.exists_min_image t ⟨p,pu⟩
  obtain ⟨b,hb,high⟩ := U.exists_max_image t ⟨p,pu⟩
  have lt : t a < t b := by
    have ne : t p ≠ t q := by
      unfold t
      rw [gp,zero_div]
      exact (div_ne_zero gq (pv q hqa).ne').symm
    exact (low _ hb).lt_of_ne (fun he =>
      ne ((le_antisymm (high p pu) (he ▸ low p pu)).trans
        (le_antisymm (high q qu) (he ▸ low q qu)).symm))
  have zero (i : ι) (hi : i ∈ A.val) : g (v i) = 0 :=
    LinearMap.mem_ker.mp (hg (mem_space v hi))
  have L (i : ι) (hi : i ∈ Y.val) : 0 ≤ (g - t a • f) (v i) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases ha : i ∈ A.val
    · simp [zero i ha,(hA i).mp ha]
    exact sub_nonneg.mpr ((le_div_iff₀ (pv i ha)).mp
      (low _ (mem_filter.mpr ⟨mem_univ _,hi,ha⟩)))
  have H (i : ι) (hi : i ∈ Y.val) : 0 ≤ (t b • f - g) (v i) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases ha : i ∈ A.val
    · simp [zero i ha,(hA i).mp ha]
    exact sub_nonneg.mpr ((div_le_iff₀ (pv i ha)).mp
      (high _ (mem_filter.mpr ⟨mem_univ _,hi,ha⟩)))
  obtain ⟨Z,hZ⟩ := relative v _ L
  obtain ⟨W,hW⟩ := relative v _ H
  obtain ⟨hay,haa⟩ := (mem_filter.mp ha).2
  obtain ⟨hby,hba⟩ := (mem_filter.mp hb).2
  have az : a ∈ Z.val := (hZ _).mpr ⟨hay,by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,t,
      div_mul_cancel₀ _ (pv a haa).ne',sub_self]⟩
  have bw : b ∈ W.val := (hW _).mpr ⟨hby,by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,t,
      div_mul_cancel₀ _ (pv b hba).ne',sub_self]⟩
  have bz : b ∉ Z.val := by
    intro e
    have u := (hZ b).mp e |>.2
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at u
    exact (sub_pos.mpr ((lt_div_iff₀ (pv b hba)).mp lt)).ne' u
  have aw : a ∉ W.val := by
    intro e
    have u := (hW a).mp e |>.2
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at u
    exact (sub_pos.mpr ((div_lt_iff₀ (pv a haa)).mp lt)).ne' u
  have lz : A ≤ Z := fun i hi =>
    (hZ _).mpr ⟨h hi,by simp [zero i hi,(hA i).mp hi]⟩
  have lw : A ≤ W := fun i hi =>
    (hW _).mpr ⟨h hi,by simp [zero i hi,(hA i).mp hi]⟩
  have zy : Z ≤ Y := fun i hi => ((hZ _).mp hi).1
  have wy : W ≤ Y := fun i hi => ((hW _).mp hi).1
  exact ⟨Z,W,lz.lt_of_not_ge (fun e => haa (e az)), zy.lt_of_not_ge (fun e => bz (e hby)),
    lw.lt_of_not_ge (fun e => hba (e bw)), wy.lt_of_not_ge (fun e => aw (e hay)),
    fun e => aw (e ▸ az)⟩

end Kalai.Exposed
