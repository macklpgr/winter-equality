-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.SimplexCertificate
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Coordinate boxes. -/

open Set MeasureTheory
open scoped ENNReal

namespace Funk

noncomputable section

def coordinateBox (n : ℕ) (a b : ℝ) : Set (Space n) :=
  Set.pi Set.univ (fun _ => Icc a b)

theorem mem_coordinateBox {n : ℕ} {a b : ℝ} {x : Space n} :
    x ∈ coordinateBox n a b ↔ ∀ i, a ≤ x i ∧ x i ≤ b := by
  simp only [coordinateBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]

end
end Funk
