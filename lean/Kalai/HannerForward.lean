import Kalai.HannerLift

/-! # Nonempty exposed Hanner faces from intrinsic models -/
noncomputable section
open scoped Classical Pointwise
open Set Module Submodule
namespace Kalai.Classification

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V A B : Set E} {K S : Set F} {L T : Set G} {c : E}

private def liftAffine (f : E →ᵃ[ℝ] F) : E × ℝ →ₗ[ℝ] F :=
  f.linear.comp (LinearMap.fst ℝ E ℝ) + (LinearMap.snd ℝ E ℝ).smulRight (f 0)

private theorem liftAffine_apply (f : E →ᵃ[ℝ] F) (x : E) : liftAffine f (x,1) = f x := by
  change f.linear x + (1:ℝ) • f 0 = f x
  simpa only [one_smul,vadd_eq_add,add_zero] using f.map_vadd (0 : E) x |>.symm

private theorem join_maps (h : Joins V A B) (fa : E →ᵃ[ℝ] F) (fb : E →ᵃ[ℝ] G) :
    ∃ f : E →ᵃ[ℝ] (F × G),
      (∀ x ∈ A, f x = (fa x,0)) ∧ (∀ x ∈ B, f x = (0,fb x)) := by
  obtain ⟨p,ha,hb⟩ := independent_projection h.disjoint
  let l := ((liftAffine fa).comp p).prod ((liftAffine fb).comp (LinearMap.id-p))
  let f := (l.comp (LinearMap.inl ℝ E ℝ)).toAffineMap + AffineMap.const ℝ E (l (0,1))
  have e (x : E) : f x = l (x,1) := by
    change l (x,0) + l (0,1) = _
    rw [← map_add]
    simp
  refine ⟨f,fun x hx => ?_,fun x hx => ?_⟩
  · rw [e]
    change (liftAffine fa (p (x,1)),liftAffine fb ((x,1) - p (x,1))) = _
    rw [ha _ (hom_mem hx),sub_self,map_zero,liftAffine_apply]
  rw [e]
  change (liftAffine fa (p (x,1)),liftAffine fb ((x,1) - p (x,1))) = _
  rw [hb _ (hom_mem hx),sub_zero,map_zero,liftAffine_apply]

private def frontMap (g : F →ᵃ[ℝ] E) (a : F →ₗ[ℝ] ℝ) : F →ₗ[ℝ] E :=
  g.linear + a.smulRight (g 0)

private theorem frontMap_apply (g : F →ᵃ[ℝ] E) (a : F →ₗ[ℝ] ℝ) (x : F)
    (h : a x = 1) : frontMap g a x = g x := by
  change g.linear x + a x • g 0 = _
  rw [h,one_smul]
  simpa only [vadd_eq_add,add_zero] using g.map_vadd (0 : F) x |>.symm

theorem Joins.realized (h : Joins V A B) (ha : RealizedFace A) (hb : RealizedFace B) :
    RealizedFace V := by
  obtain ⟨F,hF,nF,dF,K,S,hK,hS,fa,ga,rfl,iA⟩ := ha
  obtain ⟨G,hG,nG,dG,L,T,hL,hT,fb,gb,rfl,iB⟩ := hb
  obtain ⟨a,ha'⟩ := hS.normal
  obtain ⟨b,hb'⟩ := hT.normal
  obtain ⟨f,hfa,hfb⟩ := join_maps h fa fb
  let g := ((frontMap ga a).coprod (frontMap gb b)).toAffineMap
  refine ⟨F × G,inferInstance,inferInstance,inferInstance,_,_,hK.axisUnion hL,
    hS.axis hT ha' hb',f,g,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [h.eq] at hx
      rcases hx with hx|hx
      · exact Or.inl ⟨_,mem_image_of_mem fa hx,(hfa _ hx).symm⟩
      exact Or.inr ⟨_,mem_image_of_mem fb hx,(hfb _ hx).symm⟩
    rintro (⟨_,⟨x,hx,rfl⟩,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · exact ⟨x,h.sub hx,hfa x hx⟩
    exact ⟨x,h.symm.sub hx,hfb x hx⟩
  intro x hx
  rw [h.eq] at hx
  rcases hx with hx|hx
  · have hx' := mem_image_of_mem fa hx
    rw [hfa x hx]
    change frontMap ga a (fa x) + frontMap gb b 0 = _
    rw [frontMap_apply _ _ _ ((ha' _ (hS.sub hx')).2.mp hx'),iA _ hx,map_zero,add_zero]
  have hx' := mem_image_of_mem fb hx
  rw [hfb x hx]
  change frontMap ga a 0 + frontMap gb b (fb x) = _
  rw [frontMap_apply _ _ _ ((hb' _ (hT.sub hx')).2.mp hx'),iB _ hx,map_zero,zero_add]

variable [FiniteDimensional ℝ E]

/-- Crossing with a segment allows the whole Hanner polytope to be used
as a proper face in a subsequent join. -/
theorem HannerGen.realized_shift (hc : HannerGen (moved c V)) : RealizedFace V := by
  let K := moved c V
  let I := ({1,-1} : Set ℝ)
  have s : HannerGen I := HannerGen.segment one_ne_zero
  let f := (AffineMap.id ℝ E - AffineMap.const ℝ E c).prod (AffineMap.const ℝ E (1:ℝ))
  let g : E × ℝ →ᵃ[ℝ] E := AffineMap.fst + AffineMap.const ℝ (E × ℝ) c
  refine ⟨E × ℝ,inferInstance,inferInstance,inferInstance,_,K ×ˢ {1},hc.cartesian s,?_,f,g,?_,?_⟩
  · refine ⟨prod_mono le_rfl (by simp [I]),hc.nonempty.prod (singleton_nonempty _),
      LinearMap.snd ℝ E ℝ,?_⟩
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t ≤ 1 ∧ ((x ∈ K ∧ t ∈ ({1} : Set ℝ)) ↔ t = 1)
    change x ∈ K at hx
    simp only [I,mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl <;> norm_num [hx]
  · ext ⟨x,t⟩
    constructor
    · rintro ⟨y,hy,e⟩
      have he : (y-c,(1:ℝ)) = (x,t) := e
      exact he ▸ (show (y-c,(1:ℝ)) ∈ K ×ˢ {1} from ⟨⟨y,hy,rfl⟩,rfl⟩)
    rintro ⟨⟨y,hy,e⟩,ht⟩
    exact ⟨y,hy,Prod.ext e (show t = 1 from ht).symm⟩
  intro x _
  exact sub_add_cancel x c

theorem Model.realizedFace (h : Model V) : RealizedFace V := by
  induction h with
  | point x => exact RealizedFace.point x
  | grid h _ _ ia ib => exact h.realized ia ib
  | join h _ _ ia ib => exact h.realized ia ib
  | @free V A B c h a b _ _ =>
    have hs : Centered V c := by
      rw [h.eq]
      exact fun x hx => hx.imp (h.left_symm x) (h.right_symm x)
    obtain ⟨x,hx,hn⟩ := h.left
    exact ((Model.free h a b).centeredGen hs ⟨x,h.sub hx,hn⟩).realized_shift

theorem Model.hannerFace (h : Model V) : HannerFace (hull V) := h.realizedFace.hulls

end Kalai.Classification
