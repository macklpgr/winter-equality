import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Lattice

/-!
# Finite graded lattices

Ranks start at 0 at the bottom, and rank-two intervals have exactly two
interior elements.
-/

noncomputable section
open scoped Classical

namespace Kalai

/-- Rank data on a bounded lattice. The two local axioms concern
refinement of a strict comparison and the diamond property. -/
structure Grading (L : Type*) [Lattice L] [BoundedOrder L] (r : ℕ) where
  rk : L → ℕ
  bot : rk ⊥ = 0
  top : rk ⊤ = r
  strict : StrictMono rk
  step : ∀ {x y}, x < y → ∃ z, x < z ∧ z ≤ y ∧ rk z = rk x + 1
  diamond : ∀ {x y}, x ≤ y → rk y = rk x + 2 →
    ∃ a b, a ≠ b ∧ Set.Ioo x y = {a,b}

namespace Grading

variable {L : Type*} [Lattice L] [BoundedOrder L] {r : ℕ} (g : Grading L r)

theorem backStep {x y : L} (h : x < y) :
    ∃ z, x ≤ z ∧ z < y ∧ g.rk y = g.rk z + 1 := by
  obtain ⟨v, hx, hy, e⟩ := g.step h
  rcases hy.eq_or_lt with rfl | l
  · exact ⟨x, le_rfl, hx, e⟩
  obtain ⟨w, h₁, h₂, h₃⟩ := backStep l
  exact ⟨w, hx.le.trans h₁, h₂, h₃⟩
termination_by g.rk y - g.rk x
decreasing_by have := g.strict l; omega

end Grading
end Kalai
