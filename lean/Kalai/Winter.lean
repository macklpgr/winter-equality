import Kalai.Classification
import Kalai.DropsExistence
import Kalai.HannerBridge
import Kalai.WinterVolume

/-!
# Equality in Winter's flag inequality

Full-dimensional polytopes in their own coordinates. The definition
of a Hanner face requires inverse affine maps on the face in a finite
dimensional real space. The Hanner property allows arbitrary independent
subspaces, not just orthogonal ones.
-/

noncomputable section
open Set Funk MeasureTheory Kalai.Classification
open scoped ENNReal Pointwise
namespace Kalai.Winter

variable {n : ℕ} {P : Set (Space n)}

/-- Winter, Conjecture 3. The polytope itself counts as a face. -/
theorem equality_iff_hannerFace (hp : IsFinitePolytope P) (hi : (interior P).Nonempty) :
    (volume P).toReal * (volume (coordinatePolar (P - P))).toReal =
      (Nat.card (FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 ↔ HannerFace P := by
  rw [equality_iff_sections hp hi]
  exact ⟨fun hs => hannerFace_of_extremes hp
    (classify (finite_config hp (hi.mono interior_subset) hs)), HannerFace.sections⟩

/-- Origin-symmetric equality cases in positive dimension. -/
theorem equality_iff_hanner (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (hn : 0 < n) (hs : ∀ x ∈ P, -x ∈ P) :
    (volume P).toReal * (volume (coordinatePolar (P - P))).toReal =
      (Nat.card (FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 ↔ Hanner P := by
  rw [equality_iff_sections hp hi]
  exact ⟨fun h => hanner_of_extremes hp hi hn hs
    (classify (finite_config hp (hi.mono interior_subset) h)), Hanner.sections⟩

theorem polar_rescale (hs : ∀ x ∈ P, -x ∈ P) :
    coordinatePolar P = (2 : ℝ) • coordinatePolar (P - P) := by
  rw [← widthBall_eq]
  ext u
  constructor
  · intro hu
    refine Set.mem_smul_set.mpr ⟨(2 : ℝ)⁻¹ • u, ?_, smul_inv_smul₀ (by norm_num) u⟩
    intro x hx y hy
    have hx' := hu x hx
    have hy' := hu _ (hs y hy)
    rw [dotProduct_neg] at hy'
    rw [dotProduct_smul, dotProduct_smul, dotProduct_comm x, dotProduct_comm y,
        smul_eq_mul, smul_eq_mul]
    linarith
  · rintro ⟨v,hv,rfl⟩ x hx
    have h := hv x hx _ (hs x hx)
    rw [neg_dotProduct, dotProduct_comm] at h
    rw [smul_dotProduct, smul_eq_mul]
    linarith

theorem polar_volume (hs : ∀ x ∈ P, -x ∈ P) :
    (volume (coordinatePolar P)).toReal =
      2^n * (volume (coordinatePolar (P-P))).toReal := by
  rw [polar_rescale hs, Measure.addHaar_smul_of_nonneg _ (by norm_num),
    Module.finrank_fin_fun, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Winter's Corollary 2, with the exact symmetric normalization. -/
theorem symmetric_bound (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (hs : ∀ x ∈ P, -x ∈ P) :
    (volume P).toReal * (volume (coordinatePolar P)).toReal ≤
      2^n * (Nat.card (FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 := by
  rw [polar_volume hs, mul_left_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (inequality hp hi) (by positivity)

/-- Winter, Conjecture 3(i). No geometric or flag bound is assumed. -/
theorem symmetric_equality_iff_hanner (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (hn : 0 < n) (hs : ∀ x ∈ P, -x ∈ P) :
    (volume P).toReal * (volume (coordinatePolar P)).toReal =
      2^n * (Nat.card (FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 ↔ Hanner P := by
  rw [polar_volume hs, mul_left_comm, mul_div_assoc, mul_right_inj' (by positivity)]
  exact equality_iff_hanner hp hi hn hs

end Kalai.Winter
