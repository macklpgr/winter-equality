-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.RelativeBoundaryFaces
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Strict chains of nonempty faces. Chains can skip dimensions. -/

open Set MeasureTheory

namespace Funk
noncomputable section

def IsFaceChain {n : ℕ} {P : Set (Space n)} (s : Finset (PolytopeFace P)) : Prop :=
  (∀ F ∈ s, F.val.Nonempty) ∧
    ∀ F ∈ s, ∀ G ∈ s, F ≠ G → F.val ⊂ G.val ∨ G.val ⊂ F.val

/-- All actual face chains form a finite type, before imposing any length bound. -/
theorem faceChain_finite {n : ℕ} {P : Set (Space n)} (hp : IsFinitePolytope P) :
    Finite {s : Finset (PolytopeFace P) // IsFaceChain s} := by
  let : Finite (PolytopeFace P) := polytopeFace_finite hp
  infer_instance

end
end Funk
