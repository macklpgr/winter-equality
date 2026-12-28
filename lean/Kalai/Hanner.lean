import Kalai.HannerForward
import Kalai.HannerSection

/-!
# The geometric Hanner-face criterion

Difference sections pass to exposed faces of a finite polytope and
pull back under an affine equivalence on the sets themselves. Together
with the intrinsic model construction, these lemmas give the two
geometric implications needed for Winter's equality criterion.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Submodule
namespace Kalai.Classification

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P X V : Set E} {Q : Set F}

theorem AffinelyEqual.sections [FiniteDimensional ℝ F] (h : AffinelyEqual P Q)
    (hs : Heights.Sections Q) : Heights.Sections P := by
  obtain ⟨f,g,rfl,he⟩ := h
  intro X hx hne
  have hx' : IsExposed ℝ (f '' P) (f '' X) := by
    intro _
    obtain ⟨l,hl⟩ := hx hne
    let q := (l.toLinearMap.comp g.linear).toContinuousLinearMap
    have eq (x) (hp : x ∈ P) : q (f x) = l x - l (g 0) := by
      have e : g.linear (f x - 0) = g (f x) - g 0 := g.linear_apply_vsub (f x) 0
      rw [sub_zero,he _ hp] at e
      change l (g.linear (f x)) = _
      rw [e,map_sub]
    refine ⟨q,?_⟩
    ext z
    constructor
    · rintro ⟨x,hx',rfl⟩
      rw [hl] at hx'
      refine ⟨mem_image_of_mem _ hx'.1,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      rw [eq _ hy,eq _ hx'.1]
      linarith only [hx'.2 y hy]
    rintro ⟨⟨x,hx',rfl⟩,hmax⟩
    refine ⟨x,?_,rfl⟩
    rw [hl]
    refine ⟨hx',fun y hy => ?_⟩
    have hh := hmax (f y) (mem_image_of_mem f hy)
    rw [eq _ hx',eq _ hy] at hh
    linarith only [hh]
  have hm : directions X ≤ (directions (f '' X)).comap f.linear := by
    apply span_le.mpr
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hw
    change f.linear (a-b) ∈ directions (f '' X)
    rw [show f.linear (a-b) = f a - f b from f.linear_apply_vsub a b]
    exact dir_mem (mem_image_of_mem f ha) (mem_image_of_mem f hb)
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz,hspan⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hz
    have hdir : f a - f b ∈ directions (f '' X) := by
      rw [← show f.linear (a-b) = f a - f b from f.linear_apply_vsub a b]
      exact hm hspan
    have hd : f a - f b ∈ (f '' X) - (f '' X) := by
      rw [← hs _ hx' (hne.image f)]
      exact ⟨Set.mem_sub.mpr ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb,rfl⟩,hdir⟩
    obtain ⟨_,⟨x,h₁,rfl⟩,_,⟨y,h₂,rfl⟩,heq⟩ := Set.mem_sub.mp hd
    have ge (x) (hx : x ∈ P) (y) (hy : y ∈ P) : g.linear (f x - f y) = x - y := by
      rw [show g.linear (f x - f y) = g (f x) - g (f y) from g.linear_apply_vsub _ _,
        he x hx,he y hy]
    refine Set.mem_sub.mpr ⟨x,h₁,y,h₂,?_⟩
    rw [← ge x (hx.isExtreme.subset h₁) y (hx.isExtreme.subset h₂),heq,ge _ ha _ hb]
  intro z hz
  refine ⟨?_,subset_span hz⟩
  obtain ⟨x,ha,y,hb,rfl⟩ := Set.mem_sub.mp hz
  exact Set.mem_sub.mpr ⟨x,hx.isExtreme.subset ha,y,hx.isExtreme.subset hb,rfl⟩

theorem HannerFace.sections (h : HannerFace P) : Heights.Sections P := by
  obtain ⟨W,hW,hN,hD,Q,X,hQ,hX,_,ha⟩ := h
  apply ha.sections
  have hs := hQ.sections
  obtain ⟨V,hV,rfl⟩ := hQ
  let := hV.finite.fintype
  intro Y hy hn
  have hi := hX.isExtreme.trans hy.isExtreme
  have hc := hy.convex (hX.convex (convex_convexHull _ _))
  have hx : IsExposed ℝ (hull V) Y := by
    have ht := Hull.isExposed_of_extreme (fun x : V => x.val) (S := Y)
      (by simpa [hull] using hi) hc
    simpa [hull] using ht
  refine Set.Subset.antisymm ?_ ?_
  · apply Set.Subset.trans _ (hs _ hx hn).subset
    exact inter_subset_inter_left _ (Set.sub_subset_sub hX.isExtreme.subset hX.isExtreme.subset)
  intro z hz
  refine ⟨?_,subset_span hz⟩
  obtain ⟨x,ha,y,hb,rfl⟩ := Set.mem_sub.mp hz
  exact Set.mem_sub.mpr ⟨x,hy.isExtreme.subset ha,y,hy.isExtreme.subset hb,rfl⟩

theorem Model.origin_hanner (h : Model V) (hc : Centered V 0)
    (hne : ∃ x ∈ V, x ≠ 0) : Hanner (hull V) := by
  simpa using h.centered hc hne

theorem Model.sections [FiniteDimensional ℝ E] (h : Model V) : Heights.Sections (hull V) :=
  h.hannerFace.sections

end Kalai.Classification
