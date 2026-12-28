import Kalai.Winter
import Funk.PolytopeExposed

/-!
The cited theorems with their definitions written out, and the axioms
behind them. The expected axioms are propext, Classical.choice and
Quot.sound.
-/

open Set MeasureTheory Kalai.Classification
open scoped Pointwise

/-- Winter's inequality. -/
example {n : ℕ} {P : Set (Fin n → ℝ)}
    (h : ∃ V : Finset (Fin n → ℝ), P = convexHull ℝ (V : Set (Fin n → ℝ)))
    (hi : (interior P).Nonempty) :
    (volume P).toReal * (volume {u : Fin n → ℝ | ∀ x ∈ P - P, u ⬝ᵥ x ≤ 1}).toReal ≤
      (Nat.card (Funk.FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 :=
  Kalai.Winter.inequality h hi

/-- Equality and the section condition for every nonempty face. -/
example {n : ℕ} {P : Set (Fin n → ℝ)}
    (h : ∃ V : Finset (Fin n → ℝ), P = convexHull ℝ (V : Set (Fin n → ℝ)))
    (hi : (interior P).Nonempty) :
    (volume P).toReal * (volume {u : Fin n → ℝ | ∀ x ∈ P - P, u ⬝ᵥ x ≤ 1}).toReal =
        (Nat.card (Funk.FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 ↔
      ∀ X : Set (Fin n → ℝ), Convex ℝ X → IsExtreme ℝ P X → X.Nonempty →
        (P - P) ∩ (Submodule.span ℝ (X - X) : Set (Fin n → ℝ)) = X - X := by
  refine (Kalai.Winter.equality_iff_sections h hi).trans ?_
  exact ⟨fun p X hv he ↦ p X ((Funk.finitePolytope_face_iff_exposed h).mp ⟨hv, he⟩),
    fun p X he ↦ p X (he.convex (by obtain ⟨V, rfl⟩ := h; exact convex_convexHull ℝ _))
      he.isExtreme⟩

/-- Winter's Conjecture 3(ii). -/
example {n : ℕ} {P : Set (Fin n → ℝ)}
    (h : ∃ V : Finset (Fin n → ℝ), P = convexHull ℝ (V : Set (Fin n → ℝ)))
    (hi : (interior P).Nonempty) :
    (volume P).toReal * (volume {u : Fin n → ℝ | ∀ x ∈ P - P, u ⬝ᵥ x ≤ 1}).toReal =
        (Nat.card (Funk.FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 ↔ HannerFace P :=
  Kalai.Winter.equality_iff_hannerFace h hi

/-- Winter's Conjecture 3(i). -/
example {n : ℕ} {P : Set (Fin n → ℝ)}
    (h : ∃ V : Finset (Fin n → ℝ), P = convexHull ℝ (V : Set (Fin n → ℝ)))
    (hi : (interior P).Nonempty) (hn : 0 < n) (hs : ∀ x ∈ P, -x ∈ P) :
    (volume P).toReal * (volume {u : Fin n → ℝ | ∀ x ∈ P, u ⬝ᵥ x ≤ 1}).toReal =
        2^n * (Nat.card (Funk.FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 ↔ Hanner P :=
  Kalai.Winter.symmetric_equality_iff_hanner h hi hn hs

#print Funk.FullFlagWithTop
#print Kalai.Classification.HannerGen
#print Kalai.Classification.Hanner
#print Kalai.Classification.HannerFace

#print axioms Kalai.Winter.inequality
#print axioms Kalai.Winter.symmetric_bound
#print axioms Kalai.Winter.equality_iff_sections
#print axioms Kalai.Winter.equality_iff_hannerFace
#print axioms Kalai.Winter.symmetric_equality_iff_hanner
#print axioms Kalai.Winter.drops_exists_unique
#print axioms Kalai.Heights.extreme_binary
#print axioms Kalai.Heights.extend_binary
#print axioms Kalai.Heights.two_level
