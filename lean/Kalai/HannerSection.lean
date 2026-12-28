import Kalai.HannerBound

/-!
# Exact difference sections of Hanner polytopes

Translate the range of a row on a face to center it about zero.
Linear extension with that absolute bound then preserves its
oscillation. Separation of compact convex difference bodies gives
the section identity without choosing a Euclidean structure.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Submodule
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V X P : Set E}

theorem HannerGen.row_extension (h : HannerGen V)
    (hx : IsExposed ℝ (hull V) X) (hne : X.Nonempty) (f : E →ₗ[ℝ] ℝ) :
    ∃ (g : E →ₗ[ℝ] ℝ) (a b : E), a ∈ X ∧ b ∈ X ∧
      (∀ z ∈ directions X, g z = f z) ∧ ∀ x ∈ hull V, ∀ y ∈ hull V, g x - g y ≤ f a - f b := by
  let S := X ∩ V
  have hs : Patch V S := patch_of_exposed hx
  have he : hull S = X := recover hx
  have sn : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at he
    exact hne.ne_empty (he.symm.trans convexHull_empty)
  obtain ⟨a,ha,hhi⟩ := finite_max (h.finite.subset hs.sub) sn f
  obtain ⟨b,hb,hlo⟩ := finite_min (h.finite.subset hs.sub) sn f
  let m := (f a + f b)/2
  let w := (f a - f b)/2
  have hm (e : S = V) : -m = 0 := by
    have lo := hlo (-a) (e.symm ▸ h.symmetric _ (e ▸ ha))
    have hi := hhi (-b) (e.symm ▸ h.symmetric _ (e ▸ hb))
    rw [map_neg] at lo hi
    unfold m
    linarith only [lo,hi]
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr (hlo _ ha)) (by norm_num)
  obtain ⟨q,hq⟩ := hs.shift_row h f (-m) hm
  obtain ⟨g,hg,bound⟩ := h.extends_rows S hs q w hw (by
    intro t ht
    rw [hq _ ht,abs_le]
    unfold m w
    constructor <;> linarith only [hlo _ ht,hhi _ ht])
  have cg : ∀ t ∈ X, ((g-f).toAffineMap t) = -m := by
    rw [← he]
    apply aff_eq_hull
    intro t ht
    change g t - f t = -m
    rw [hg ht,hq _ ht]
    ring
  have hv : directions X ≤ LinearMap.ker (g-f) := dir_const cg
  refine ⟨g,a,b,ha.1,hb.1,fun z hz => sub_eq_zero.mp (hv hz),?_⟩
  have hl : ∀ t ∈ hull V, -w ≤ g t :=
    aff_ge_hull (f:=g.toAffineMap) (fun t ht => (abs_le.mp (bound _ ht)).1)
  have hu : ∀ t ∈ hull V, g t ≤ w :=
    aff_le_hull (f:=g.toAffineMap) (fun t ht => (abs_le.mp (bound _ ht)).2)
  intro x hx y hy
  unfold w at hl hu
  linarith only [hu x hx,hl y hy]

theorem Hanner.sections (h : Hanner P) : Heights.Sections P := by
  obtain ⟨V,h,rfl⟩ := h
  intro X hx hne
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz,hspan⟩
    by_contra hn
    have hv := hx.convex (convex_convexHull _ _)
    have hc : IsCompact X := (recover hx) ▸
      ((h.finite.subset (show X ∩ V ⊆ V from inter_subset_right)).isCompact_convexHull ℝ)
    have hcl : IsClosed (X-X) := by
      have e : (fun q : E × E => q.1-q.2) '' (X ×ˢ X) = X-X := by
        ext w
        constructor
        · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
          exact Set.mem_sub.mpr ⟨x,hx,y,hy,rfl⟩
        intro hw
        obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hw
        exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
      rw [← e]
      exact ((hc.prod hc).image continuous_sub).isClosed
    obtain ⟨f,c,hf,hz'⟩ := geometric_hahn_banach_closed_point (hv.sub hv) hcl hn
    obtain ⟨g,a,b,ha,hb,he,hg⟩ := h.row_extension hx hne f.toLinearMap
    have hlt : g z < c := by
      obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hz
      rw [map_sub]
      apply lt_of_le_of_lt (hg _ hx _ hy)
      rw [← map_sub]
      exact hf _ (Set.mem_sub.mpr ⟨a,ha,b,hb,rfl⟩)
    exact hz'.not_ge ((he z hspan).symm.le.trans hlt.le)
  intro z hz
  refine ⟨?_,subset_span hz⟩
  obtain ⟨x,ha,y,hb,rfl⟩ := Set.mem_sub.mp hz
  exact Set.mem_sub.mpr ⟨x,hx.isExtreme.subset ha,y,hx.isExtreme.subset hb,rfl⟩

end Kalai.Classification
