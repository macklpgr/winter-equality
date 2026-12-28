import Funk.FlagSimplexCover
import Kalai.HeightsBase

/-!
# Width coordinates on a flag

We work in the ambient Cartesian space with coordinate Lebesgue measure.
No center is specified. The unit ball is the polar of the difference body.
-/

noncomputable section
open Set Funk
namespace Kalai.Winter

variable {n : ℕ} {P : Set (Space n)}

/-- The polar of the difference body in the coordinate pairing. -/
def widthBall (P : Set (Space n)) : Set (Space n) :=
  {u | ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ u - y ⬝ᵥ u ≤ 1}

/-- Minimum value on a compact nonempty face. -/
def low (X : Set (Space n)) (u : Space n) : ℝ :=
  sInf ((fun x => x ⬝ᵥ u) '' X)

/-- Consecutive drops of the minimum along a complete flag. -/
def drops (F : FullFlagWithTop P) (u : Space n) : Space n :=
  fun i => low (F.faces i.castSucc) u - low (F.faces i.succ) u

/-- Open part of the simplex of allowed drops. -/
def openDrops (n : ℕ) : Set (Space n) :=
  {a | (∀ i, 0 < a i) ∧ ∑ i, a i < 1}

def Fills (P : Set (Space n)) : Prop :=
  ∀ F : FullFlagWithTop P, openDrops n ⊆ drops F '' widthBall P

end Kalai.Winter

namespace Kalai.Winter
variable {n : ℕ} {X P : Set (Space n)}

theorem low_le (hc : IsCompact X) {x : Space n} (hx : x ∈ X) (u : Space n) :
    low X u ≤ x ⬝ᵥ u := by
  have h : Continuous (fun y : Space n => y ⬝ᵥ u) :=
    continuous_id.dotProduct continuous_const
  exact csInf_le (hc.image h).bddBelow (mem_image_of_mem _ hx)

theorem le_low (hne : X.Nonempty) {u : Space n} {a : ℝ}
    (h : ∀ x ∈ X, a ≤ x ⬝ᵥ u) : a ≤ low X u :=
  le_csInf (hne.image _) (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

theorem low_eq (hc : IsCompact X) {x : Space n} (hx : x ∈ X)
    {u : Space n} (h : ∀ y ∈ X, x ⬝ᵥ u ≤ y ⬝ᵥ u) : low X u = x ⬝ᵥ u :=
  le_antisymm (low_le hc hx u) (le_low ⟨x, hx⟩ h)

theorem low_attains (hc : IsCompact X) (hne : X.Nonempty) (u : Space n) :
    ∃ x ∈ X, low X u = x ⬝ᵥ u := by
  have h : Continuous (fun y : Space n => y ⬝ᵥ u) :=
    continuous_id.dotProduct continuous_const
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn hne h.continuousOn
  exact ⟨x, hx, low_eq hc hx (fun _ hy => hm hy)⟩

end Kalai.Winter
