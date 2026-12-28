-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.HalfspaceFaceConvention
import Mathlib.Logic.Equiv.Fin.Basic

/-! Affine dimension is strictly monotone on faces. -/

open Set Topology

namespace Funk
noncomputable section

/-- Inclusion plus equal affine dimensions cannot hide a larger subset of the parent body. -/
theorem face_eq_of_subset_of_dimension_eq {n : ℕ} {P F G : Set (Space n)}
    (hc : Convex ℝ F) (he : IsExtreme ℝ P F) (hn : F.Nonempty)
    (hFG : F ⊆ G) (hGP : G ⊆ P)
    (hd : Module.finrank ℝ (affineSpan ℝ F).direction =
      Module.finrank ℝ (affineSpan ℝ G).direction) : F = G := by
  have hspan : affineSpan ℝ F ≤ affineSpan ℝ G := affineSpan_mono ℝ hFG
  have heq : affineSpan ℝ F = affineSpan ℝ G :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hspan) hd)
      (hn.mono (subset_affineSpan ℝ F)) hspan
  apply Set.Subset.antisymm hFG
  intro x hx
  rw [← face_inter_affineSpan hc he]
  exact ⟨hGP hx, heq.symm ▸ subset_affineSpan ℝ G hx⟩

/-- Genuine strict face inclusion strictly increases affine dimension. -/
theorem face_dimension_lt_of_ssubset {n : ℕ} {P : Set (Space n)}
    (F G : PolytopeFace P) (hn : F.val.Nonempty) (hFG : F.val ⊂ G.val) :
    Module.finrank ℝ (affineSpan ℝ F.val).direction <
      Module.finrank ℝ (affineSpan ℝ G.val).direction := by
  have hle := Submodule.finrank_mono
    (AffineSubspace.direction_le (affineSpan_mono ℝ hFG.subset))
  apply lt_of_le_of_ne hle
  intro hd
  exact hFG.ne (face_eq_of_subset_of_dimension_eq F.property.1 F.property.2 hn
    hFG.subset G.property.2.subset hd)

end
end Funk
