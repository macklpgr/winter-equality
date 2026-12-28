import Kalai.Hanner
import Kalai.WinterBase
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Passing from finite polytopes to intrinsic vertex configurations

Krein–Milman applies to the compact convex body. Its extreme points
form a finite set, so their convex hull already is closed. Reflection
preserves that set regardless of which generators were originally used.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Funk
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Centered.extreme {P : Set E} {c : E} (hc : Centered P c) :
    Centered (P.extremePoints ℝ) c := by
  intro x hx
  refine mem_extremePoints_iff_left.mpr ⟨hc x hx.1,fun a ha b hb h => ?_⟩
  let R := (AffineEquiv.pointReflection ℝ c).toAffineMap
  have e (y) : R y = c+c-y := by
    change c-y+c = _
    abel
  have hh : x ∈ openSegment ℝ (c+c-a) (c+c-b) := by
    rw [← e a,← e b,← image_openSegment ℝ R]
    exact ⟨_,h,by rw [e]; abel⟩
  have := hx.2 (hc a ha) (hc b hb) hh
  rw [← this]
  abel

variable {n : ℕ} {P : Set (Space n)}

theorem finite_extremes (hp : IsFinitePolytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨S,rfl⟩ := hp
  exact S.finite_toSet.subset extremePoints_convexHull_subset

theorem hull_extremes (hp : IsFinitePolytope P) : hull (P.extremePoints ℝ) = P := by
  have hc : Convex ℝ P := by obtain ⟨S,rfl⟩ := hp; exact convex_convexHull _ _
  have he := closure_convexHull_extremePoints (finitePolytope_isCompact hp) hc
  rwa [((finite_extremes hp).isCompact_convexHull ℝ).isClosed.closure_eq] at he

theorem finite_config (hp : IsFinitePolytope P) (hne : P.Nonempty)
    (hs : Heights.Sections P) : Config (P.extremePoints ℝ) := by
  refine ⟨finite_extremes hp,?_,?_,?_⟩
  · by_contra hn
    have he := hull_extremes hp
    rw [not_nonempty_iff_eq_empty.mp hn,hull,convexHull_empty] at he
    exact hne.ne_empty he.symm
  · rw [hull_extremes hp]
    exact fun _ hx => hx
  rwa [hull_extremes hp]

theorem nonzero_extreme (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (hn : 0 < n) : ∃ x ∈ P.extremePoints ℝ, x ≠ 0 := by
  by_contra! hz
  have sub : P ⊆ {(0 : Space n)} := by
    have s : P.extremePoints ℝ ⊆ {(0 : Space n)} := fun x hx => hz x hx
    exact (hull_extremes hp).symm.subset.trans ((convexHull_mono s).trans (convexHull_singleton _).subset)
  have he : affineSpan ℝ ({(0 : Space n)}) = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hi) ▸ affineSpan_mono ℝ (interior_subset.trans sub))
  have e := congrArg (fun a : AffineSubspace ℝ (Space n) => finrank ℝ a.direction) he
  change finrank ℝ (affineSpan ℝ ({(0 : Space n)})).direction = finrank ℝ (⊤ : AffineSubspace ℝ (Space n)).direction at e
  rw [direction_affineSpan,vectorSpan_singleton,AffineSubspace.direction_top,finrank_bot,
    finrank_top,finrank_fin_fun] at e
  exact hn.ne e

theorem hannerFace_of_extremes (hp : IsFinitePolytope P)
    (h : Model (P.extremePoints ℝ)) : HannerFace P := by
  simpa only [hull_extremes hp] using h.hannerFace

theorem hanner_of_extremes (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (hn : 0 < n) (hs : ∀ x ∈ P, -x ∈ P) (h : Model (P.extremePoints ℝ)) :
    Hanner P := by
  have hc : Centered P 0 := fun x hx => by simpa using hs x hx
  simpa only [hull_extremes hp] using h.origin_hanner hc.extreme (nonzero_extreme hp hi hn)

end Kalai.Classification
