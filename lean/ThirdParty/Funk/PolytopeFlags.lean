-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.PolytopeFaces
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Faces of a finite convex hull are finite convex hulls, hence compact. -/

open Set

namespace Funk

noncomputable section

theorem polytopeFace_isFinitePolytope {n : ℕ} {P : Set (Space n)}
    (hP : IsFinitePolytope P) (F : PolytopeFace P) : IsFinitePolytope F.val := by
  obtain ⟨vertices, rfl⟩ := hP
  exact ⟨faceVertexCode vertices F.val,
    face_eq_convexHull_code vertices F.val F.property.1 F.property.2⟩

theorem finitePolytope_isCompact {n : ℕ} {P : Set (Space n)}
    (hP : IsFinitePolytope P) : IsCompact P := by
  obtain ⟨vertices, rfl⟩ := hP
  exact vertices.finite_toSet.isCompact_convexHull ℝ

theorem polytopeFace_isCompact {n : ℕ} {P : Set (Space n)}
    (hP : IsFinitePolytope P) (F : PolytopeFace P) : IsCompact F.val :=
  finitePolytope_isCompact (polytopeFace_isFinitePolytope hP F)

end
end Funk
