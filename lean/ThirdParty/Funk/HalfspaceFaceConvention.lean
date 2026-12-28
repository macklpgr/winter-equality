-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.FlagConvention
import Funk.PolytopeExposed

/-! A nonempty face of full dimension is the whole polytope. -/

open Set Topology Filter

namespace Funk
noncomputable section

/-- An n-dimensional nonempty actual face in Space n is the whole polytope. -/
theorem face_eq_of_full_dimension {n : ℕ} {P F : Set (Space n)}
    (hc : Convex ℝ F) (he : IsExtreme ℝ P F) (hn : F.Nonempty)
    (hdim : Module.finrank ℝ (affineSpan ℝ F).direction = n) : F = P := by
  have hd : (affineSpan ℝ F).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hdim.trans (Module.finrank_fin_fun ℝ).symm)
  have hA : affineSpan ℝ F = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (hn.mono (subset_affineSpan ℝ F))).mp hd
  rw [← face_inter_affineSpan hc he, hA]
  simp

end
end Funk
