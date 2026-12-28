-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.CubeFunk

/-! The polar of a convex set with zero in its interior lies in a coordinate box. -/

open Set MeasureTheory
open scoped ENNReal

namespace Funk
noncomputable section

/-- Interior at zero supplies a uniform radius in every coordinate direction. -/
theorem exists_axis_radius {n : ℕ} {K : Set (Space n)} (hK : 0 ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n, ∀ a : ℝ, |a| ≤ r → Pi.single i a ∈ K := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  refine ⟨ε / 2, by positivity, ?_⟩
  intro i a ha
  apply hball
  rw [Metric.mem_ball, dist_zero_right, Pi.norm_single, Real.norm_eq_abs]
  linarith

/-- Convex interpolation transports each inner direction to any contracted point. -/
theorem axis_mem_translate {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K)
    {r τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hr : ∀ i : Fin n, ∀ a : ℝ, |a| ≤ r → Pi.single i a ∈ K)
    {X : Space n} (hX : X ∈ K) (i : Fin n) (a : ℝ) (ha : |a| ≤ r) :
    Pi.single i ((1 - τ) * a) ∈ translate K (τ • X) := by
  refine ⟨τ • X + (1 - τ) • Pi.single i a,
    hK hX (hr i a ha) hτ0 (by linarith) (by ring), ?_⟩
  ext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hji]

theorem convex_polar_subset_box {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K)
    {r τ : ℝ} (hr0 : 0 < r) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hr : ∀ i : Fin n, ∀ a : ℝ, |a| ≤ r → Pi.single i a ∈ K)
    {X : Space n} (hX : X ∈ K) :
    coordinatePolar (translate K (τ • X)) ⊆
      coordinateBox n (-(1 / ((1 - τ) * r))) (1 / ((1 - τ) * r)) := by
  intro y hy
  rw [mem_coordinateBox]
  intro i
  have hg : 0 < (1 - τ) * r := mul_pos (by linarith) hr0
  have hp := hy _ (axis_mem_translate hK hτ0 hτ1 hr hX i r (by rw [abs_of_pos hr0]))
  have hm := hy _ (axis_mem_translate hK hτ0 hτ1 hr hX i (-r) (by rw [abs_neg, abs_of_pos hr0]))
  rw [dotProduct_single] at hp hm
  refine ⟨?_, (le_div_iff₀ hg).mpr hp⟩
  have hn : -y i ≤ 1 / ((1 - τ) * r) := (le_div_iff₀ hg).mpr (by nlinarith)
  linarith

end
end Funk
