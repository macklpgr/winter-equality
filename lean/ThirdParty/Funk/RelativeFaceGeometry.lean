-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.BoundaryFaces
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.Isometry

/-! A compact convex face becomes a full-dimensional convex body in its own
vector direction space after translating an intrinsic-interior point to zero.
No symmetry is assumed. These are coordinate adapters, not a flag-cover proof. -/

open Set Topology

namespace Funk
noncomputable section

/-- The actual intrinsic vector space, embedded back into the frozen coordinates. -/
def relativeEmbedding {n : ℕ} (C : Set (Space n)) (p : affineSpan ℝ C) :
    (affineSpan ℝ C).direction →ᵃⁱ[ℝ] Space n := by
  let : Nonempty (affineSpan ℝ C) := ⟨p⟩
  exact (affineSpan ℝ C).subtypeₐᵢ.comp
    (AffineIsometryEquiv.vaddConst ℝ p).toAffineIsometry

/-- The original set expressed in the actual direction space, rather than ambient space. -/
def relativeBody {n : ℕ} (C : Set (Space n)) (p : affineSpan ℝ C) :
    Set (affineSpan ℝ C).direction := relativeEmbedding C p ⁻¹' C

theorem relativeEmbedding_range {n : ℕ} (C : Set (Space n)) (p : affineSpan ℝ C) :
    Set.range (relativeEmbedding C p) = affineSpan ℝ C := by
  let : Nonempty (affineSpan ℝ C) := ⟨p⟩
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ((AffineIsometryEquiv.vaddConst ℝ p) v).property
  · intro hx
    let x' : affineSpan ℝ C := ⟨x, hx⟩
    refine ⟨(AffineIsometryEquiv.vaddConst ℝ p).symm x', ?_⟩
    change ((AffineIsometryEquiv.vaddConst ℝ p)
      ((AffineIsometryEquiv.vaddConst ℝ p).symm x') : Space n) = x
    rw [AffineIsometryEquiv.apply_symm_apply]

theorem relativeBody_isCompact {n : ℕ} {C : Set (Space n)} (hk : IsCompact C)
    (p : affineSpan ℝ C) : IsCompact (relativeBody C p) := by
  apply (relativeEmbedding C p).isometry.isEmbedding.isInducing.isCompact_preimage'
  · exact hk
  · rw [relativeEmbedding_range]
    exact subset_affineSpan ℝ C

theorem relativeBody_convex {n : ℕ} {C : Set (Space n)} (hc : Convex ℝ C)
    (p : affineSpan ℝ C) : Convex ℝ (relativeBody C p) :=
  hc.affine_preimage (relativeEmbedding C p).toAffineMap

theorem relativeBody_image {n : ℕ} (C : Set (Space n)) (p : affineSpan ℝ C) :
    relativeEmbedding C p '' relativeBody C p = C := by
  apply Set.image_preimage_eq_of_subset
  rw [relativeEmbedding_range]
  exact subset_affineSpan ℝ C

theorem relativeBody_zero_interior {n : ℕ} {C : Set (Space n)}
    (p : affineSpan ℝ C) (hp : (p : Space n) ∈ intrinsicInterior ℝ C) :
    0 ∈ interior (relativeBody C p) := by
  let : Nonempty (affineSpan ℝ C) := ⟨p⟩
  obtain ⟨p', hp', hpp⟩ := hp
  have heq : p' = p := Subtype.ext hpp
  subst p'
  change 0 ∈ interior ((AffineIsometryEquiv.vaddConst ℝ p).toHomeomorph ⁻¹'
    ((↑) ⁻¹' C : Set (affineSpan ℝ C)))
  rw [← (AffineIsometryEquiv.vaddConst ℝ p).toHomeomorph.preimage_interior]
  simpa using hp'

theorem relativeEmbedding_frontier {n : ℕ} (C : Set (Space n)) (p : affineSpan ℝ C) :
    relativeEmbedding C p '' frontier (relativeBody C p) = intrinsicFrontier ℝ C := by
  let : Nonempty (affineSpan ℝ C) := ⟨p⟩
  change (Subtype.val ∘ (AffineIsometryEquiv.vaddConst ℝ p).toHomeomorph) ''
    frontier ((AffineIsometryEquiv.vaddConst ℝ p).toHomeomorph ⁻¹'
      ((↑) ⁻¹' C : Set (affineSpan ℝ C))) = _
  rw [Set.image_comp, ← (AffineIsometryEquiv.vaddConst ℝ p).toHomeomorph.preimage_frontier,
    (AffineIsometryEquiv.vaddConst ℝ p).toHomeomorph.image_preimage]
  rfl

end
end Funk
