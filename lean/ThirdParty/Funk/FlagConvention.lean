-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.PolytopeFlags
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Fin.Tuple.Basic

/-! Complete flags of faces of dimensions 0,...,n, ending in the whole polytope. -/

open Set

namespace Funk
noncomputable section

/-- Geometric flag including the full body as its n-dimensional final face. -/
structure FullFlagWithTop {n : ℕ} (P : Set (Space n)) where
  faces : Fin (n + 1) → Set (Space n)
  nonempty : ∀ i, (faces i).Nonempty
  convex : ∀ i, Convex ℝ (faces i)
  extreme : ∀ i, IsExtreme ℝ P (faces i)
  dimension : ∀ i, Module.finrank ℝ (affineSpan ℝ (faces i)).direction = i.val
  chain : StrictMono faces
  top : faces (Fin.last n) = P

theorem fullFlagWithTop_ext {n : ℕ} {P : Set (Space n)} {F G : FullFlagWithTop P}
    (h : F.faces = G.faces) : F = G := by
  cases F
  cases G
  cases h
  rfl

end
end Funk
