import Kalai.ClassificationNegative

/-!
# Difference sections force the recursive Hanner-face model

The classification works in the given ambient space, without a spanning
assumption. All leaves are points, all Cartesian products and centered free
sums have independent direction spaces, and joins have independent
homogeneous spans.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable [FiniteDimensional ℝ E]

theorem Facet.split {t : Aff E} (h : Facet V A t) (m : Model A) : Split V := by
  cases m with
  | point x =>
    apply h.centered_split (c := x)
    rintro _ rfl
    simp
  | grid g _ _ => exact h.grid_split g
  | free k _ _ => exact h.centered_split k.center
  | join k a b =>
    by_contra ns
    obtain ⟨R,d,s|s⟩ := h.sign k ns
    · exact ns (s.split h k a b)
    exact ns (s.split h k)

/-- Every nonempty finite vertex set satisfying all difference sections
is obtained from points by the three operations of the Hanner-face model. -/
theorem classify (h : Config V) : Model V := by
  suffices aux : ∀ n : ℕ, ∀ W : Set E, W.ncard = n → Config W → Model W from
    aux _ V rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W eq k
    have smaller (U : Set E) (lt : U ⊂ W) (c : Config U) : Model U :=
      ih U.ncard ((Set.ncard_lt_ncard lt k.finite).trans_eq eq) U rfl c
    by_cases ne : W.Nontrivial
    · obtain ⟨F,t,f⟩ := k.facet ne
      exact (f.split (smaller F f.proper f.bottom)).model k smaller
    obtain ⟨x,hx⟩ := k.nonempty
    rw [(Set.not_nontrivial_iff.mp ne).eq_singleton_of_mem hx]
    exact Model.point x

/-- A version for a finite family of vertices. Repetitions are harmless. -/
theorem classify_range {ι : Type} [Finite ι] [Nonempty ι] (p : ι → E)
    (hp : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
    (hs : Heights.Sections (convexHull ℝ (Set.range p))) : Model (Set.range p) :=
  classify ⟨Set.finite_range p,Set.range_nonempty p,by rintro _ ⟨i,rfl⟩;exact hp i,hs⟩

end Kalai.Classification
