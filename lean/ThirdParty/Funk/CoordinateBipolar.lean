-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.FunkFinite
import Mathlib.Analysis.LocallyConvex.Separation

/-! Coordinate polar compactness and bipolarity for the exact dot-product
polar used in the frozen targets. -/

open Set

namespace Funk
noncomputable section

theorem isClosed_coordinatePolar {n : ℕ} (K : Set (Space n)) :
    IsClosed (coordinatePolar K) := by
  simp only [coordinatePolar, Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _
  exact isClosed_le (by fun_prop) continuous_const

theorem isCompact_coordinatePolar {n : ℕ} {K : Set (Space n)}
    (hv : Convex ℝ K) (hi : 0 ∈ interior K) : IsCompact (coordinatePolar K) := by
  obtain ⟨r, hr, haxis⟩ := exists_axis_radius hi
  have hbox : IsCompact (coordinateBox n (-(1 / r)) (1 / r)) := by
    rw [coordinateBox, Set.pi_univ_Icc]
    exact isCompact_Icc
  apply hbox.of_isClosed_subset (isClosed_coordinatePolar K)
  simpa [translate] using convex_polar_subset_box hv hr (τ := 0) (by norm_num)
    (by norm_num) haxis (interior_subset hi)

/-- Every real linear functional on coordinates has its explicit row vector. -/
theorem linearFunctional_eq_dotProduct {n : ℕ} (f : Space n →ₗ[ℝ] ℝ) (x : Space n) :
    f x = dotProduct (fun i => f (fun j => if i = j then 1 else 0)) x := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_eq_mul, mul_comm]

end
end Funk
