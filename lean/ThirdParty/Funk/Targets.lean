-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.Polar
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Finite convex hulls. The hull may have redundant generators and may be empty. -/

open MeasureTheory
open scoped ENNReal

namespace Funk

noncomputable section

def IsFinitePolytope {n : ℕ} (P : Set (Space n)) : Prop :=
  ∃ vertices : Finset (Space n), P = convexHull ℝ (vertices : Set (Space n))

end
end Funk
