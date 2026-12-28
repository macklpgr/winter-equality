import Kalai.Heights

/-!
# An intrinsic model for Hanner faces

The sets are vertex sets, in one fixed ambient real vector space.
Cartesian factors are realized as two slices through a common vertex.
Joins use homogeneous spans. Free sums use complementary direction
spaces and a common center, with both summands centrally symmetric.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev hull (V : Set E) := convexHull ℝ V

def directions (V : Set E) := Submodule.span ℝ (V - V)

def homSpace (V : Set E) := Submodule.span ℝ ((fun x : E => (x,(1:ℝ))) '' V)

def Centered (V : Set E) (c : E) : Prop := ∀ x ∈ V, c + c - x ∈ V

structure Config (V : Set E) : Prop where
  finite : V.Finite
  nonempty : V.Nonempty
  vertices : ∀ x ∈ V, x ∈ (hull V).extremePoints ℝ
  sections : Heights.Sections (hull V)

/-- Vertex sets of exposed faces, including both improper faces. -/
structure Patch (V A : Set E) : Prop where
  sub : A ⊆ V
  expose : ∃ h : E →ᵃ[ℝ] ℝ, ∀ x ∈ V, 0 ≤ h x ∧ (x ∈ A ↔ h x = 0)

def Bits (V : Set E) (f : E →ᵃ[ℝ] ℝ) : Prop := ∀ x ∈ V, Heights.Binary (f x)

/-- Cartesian product in two independent direction spaces, with
both factors represented by vertex slices through o. -/
structure Grid (V A B : Set E) (o : E) : Prop where
  left : o ∈ A
  right : o ∈ B
  left_extra : ∃ a ∈ A, a ≠ o
  right_extra : ∃ b ∈ B, b ≠ o
  disjoint : Disjoint (directions A) (directions B)
  eq : V = {x | ∃ a ∈ A, ∃ b ∈ B, x = a + b - o}

/-- Join in independent homogeneous spans. -/
structure Joins (V A B : Set E) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  disjoint : Disjoint (homSpace A) (homSpace B)
  eq : V = A ∪ B

/-- Centered free sum of two positive-dimensional polytopes. -/
structure Free (V A B : Set E) (c : E) : Prop where
  left : ∃ a ∈ A, a ≠ c
  right : ∃ b ∈ B, b ≠ c
  left_symm : Centered A c
  right_symm : Centered B c
  disjoint : Disjoint (directions A) (directions B)
  eq : V = A ∪ B

/-- Recursive affine description of the vertex sets of Hanner faces. -/
inductive Model : Set E → Prop
  | point (x : E) : Model {x}
  | grid {V A B : Set E} {o : E} (h : Grid V A B o)
      (a : Model A) (b : Model B) : Model V
  | join {V A B : Set E} (h : Joins V A B)
      (a : Model A) (b : Model B) : Model V
  | free {V A B : Set E} {c : E} (h : Free V A B c)
      (a : Model A) (b : Model B) : Model V

end Kalai.Classification
