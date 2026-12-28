-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate space, the coordinate polar and translation. -/

namespace Funk

noncomputable section

abbrev Space (n : ℕ) := Fin n → ℝ

/-- The ordinary coordinate polar, with threshold one. -/
def coordinatePolar {n : ℕ} (K : Set (Space n)) : Set (Space n) :=
  {y | ∀ x ∈ K, dotProduct y x ≤ 1}

/-- Translation by `-x`, expressed as an image to keep membership concrete. -/
def translate {n : ℕ} (K : Set (Space n)) (x : Space n) : Set (Space n) :=
  (fun z => z - x) '' K

end
end Funk
