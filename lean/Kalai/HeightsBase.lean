import Kalai.Hull

/-!
# Difference sections and bounded maps on a finite configuration

We work with homogeneous lifts. Indices need not be distinct.
The section condition uses ordinary pointwise differences of convex sets.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Kalai.Exposed
namespace Kalai.Heights

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every nonempty exposed face realizes every difference in its direction space. -/
def Sections (P : Set E) : Prop :=
  ∀ X : Set E, IsExposed ℝ P X → X.Nonempty →
    (P - P) ∩ (Submodule.span ℝ (X - X) : Set E) = X - X

def Binary (t : ℝ) : Prop := t = 0 ∨ t = 1

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × ℝ →ₗ[ℝ] ℝ

variable (p : ι → E)

abbrev Cell := Face (lift p)
abbrev body := convexHull ℝ (range p)

def OnUnit (Y : Cell p) (h : Form E) : Prop :=
  ∀ i ∈ Y.val, h (lift p i) ∈ Icc (0:ℝ) 1

def Contacts (Y : Cell p) (h : Form E) :=
  {i ∈ Y.val | Binary (h (lift p i))}

/-- The contacts of the form linearly span the homogeneous face. -/
def Full (Y : Cell p) (h : Form E) : Prop :=
  space (lift p) Y ≤ Submodule.span ℝ (lift p '' Contacts p Y h)

def homogeneous (h : E →ᵃ[ℝ] ℝ) : Form E :=
  h.linear.comp (LinearMap.fst ℝ E ℝ) + h 0 • LinearMap.snd ℝ E ℝ

def dehom (h : Form E) : E →ᵃ[ℝ] ℝ :=
  (h.comp (LinearMap.inl ℝ E ℝ)).toAffineMap + AffineMap.const ℝ E (h (0,1))

@[simp] theorem homogeneous_apply (h : E →ᵃ[ℝ] ℝ) (x : E) :
    homogeneous h (x,1) = h x := by
  change h.linear x + h 0 * 1 = h x
  simpa only [mul_one, vadd_eq_add, add_zero] using (h.map_vadd (0 : E) x).symm

@[simp] theorem dehom_apply (h : Form E) (x : E) : dehom h x = h (x,1) := by
  change h (x,0) + h (0,1) = h (x,1)
  rw [← map_add]
  simp

theorem lift_mem (i : ι) : p i ∈ body p :=
  subset_convexHull ℝ _ (mem_range_self i)

theorem binary_unit {t : ℝ} (h : Binary t) : t ∈ Icc (0:ℝ) 1 := by
  rcases h with rfl|rfl <;> simp

theorem outside {A Y : Cell p} (h : A < Y) : ∃ i ∈ Y.val, i ∉ A.val := by
  by_contra! hn
  exact h.not_ge (fun i hi => hn i hi)

theorem slack_pos {A : Cell p} {f : Form E} (hn : ∀ i, 0 ≤ f (lift p i))
    (he : ∀ i, i ∈ A.val ↔ f (lift p i) = 0) {i : ι} (hi : i ∉ A.val) :
    0 < f (lift p i) :=
  lt_of_le_of_ne (hn i) (Ne.symm (mt (he _).mpr hi))

variable [FiniteDimensional ℝ E]
open Submodule

/-- Spanning after adding a point outside a facet. -/
theorem whole {A Y : Cell p} (h : A ≤ Y)
    (hr : rank (lift p) Y = rank (lift p) A + 1)
    (U : Submodule ℝ (E × ℝ)) (ha : space (lift p) A ≤ U)
    {i : ι} (hi : i ∈ Y.val) (hout : i ∉ A.val) (hu : lift p i ∈ U) :
    space (lift p) Y ≤ U := by
  have ht : space (lift p) A < space (lift p) Y ⊓ U := by
    refine (le_inf (space_mono _ h) ha).lt_of_not_ge ?_
    exact fun he => hout ((mem_iff_space _).mpr (he ⟨mem_space _ hi,hu⟩))
  have hl := finrank_lt_finrank_of_lt ht
  unfold rank at hr
  have e : space (lift p) Y ⊓ U = space (lift p) Y :=
    eq_of_le_of_finrank_le inf_le_left (by omega)
  exact e.ge.trans inf_le_right

theorem facet_space {A Y : Cell p} (h : A < Y)
    (hr : rank (lift p) Y = rank (lift p) A + 1)
    {f : Form E} (he : ∀ i, i ∈ A.val ↔ f (lift p i) = 0)
    (ha : space (lift p) A ≤ LinearMap.ker f) :
    space (lift p) A = space (lift p) Y ⊓ LinearMap.ker f := by
  refine eq_of_le_of_finrank_le (le_inf (space_mono _ h.le) ha) ?_
  have lt : space (lift p) Y ⊓ LinearMap.ker f < space (lift p) Y := by
    refine (inf_le_left : space (lift p) Y ⊓ LinearMap.ker f ≤ space (lift p) Y).lt_of_not_ge ?_
    obtain ⟨i,hi,ho⟩ := outside p h
    exact fun hle => ho ((he _).mpr (hle (mem_space _ hi)).2)
  have := finrank_lt_finrank_of_lt lt
  unfold rank at hr
  omega

variable [Fintype ι]

/-- There is a facet above a face which still misses a given vector. -/
theorem facet_avoiding {A Y : Cell p} {x : E × ℝ} (hay : A < Y)
    (hx : x ∉ space (lift p) A) :
    ∃ Z : Cell p, A ≤ Z ∧ Z < Y ∧ rank (lift p) Y = rank (lift p) Z + 1 ∧
      x ∉ space (lift p) Z := by
  obtain ⟨Z,haz,hzy,hr⟩ := (grading (lift p) rfl).backStep hay
  change rank (lift p) Y = rank (lift p) Z + 1 at hr
  by_cases hz : x ∈ space (lift p) Z
  · have lt : A < Z := haz.lt_of_not_ge (fun he => hx (space_mono _ he hz))
    obtain ⟨B,hab,hbz,hb,hxb⟩ := facet_avoiding lt hx
    obtain ⟨D,Q,ne,eq⟩ := diamond (lift p) (hbz.le.trans hzy.le)
      (show rank (lift p) Y = rank (lift p) B + 2 by omega)
    have other : ∃ W : Cell p, W ≠ Z ∧ B < W ∧ W < Y := by
      have d : D ∈ Set.Ioo B Y := by rw [eq]; simp
      have q : Q ∈ Set.Ioo B Y := by rw [eq]; simp
      by_cases he : D = Z
      · exact ⟨Q,he ▸ ne.symm,q⟩
      exact ⟨D,he,d⟩
    obtain ⟨W,hw,hbw,hwy⟩ := other
    have w1 := rank_strict (lift p) hbw
    have w2 := rank_strict (lift p) hwy
    have rwz : rank (lift p) W = rank (lift p) Z := by omega
    refine ⟨W,hab.trans hbw.le,hwy,by omega,?_⟩
    intro hxx
    have lt' : space (lift p) B < space (lift p) Z ⊓ space (lift p) W :=
      (le_inf (space_mono _ hbz.le) (space_mono _ hbw.le)).lt_of_not_ge
        (fun he => hxb (he ⟨hz,hxx⟩))
    have hd := finrank_lt_finrank_of_lt lt'
    unfold rank at hb
    have e : space (lift p) Z ⊓ space (lift p) W = space (lift p) Z :=
      eq_of_le_of_finrank_le inf_le_left (by omega)
    have le : Z ≤ W := fun i hi => (mem_iff_space _).mpr
      (e.ge.trans inf_le_right (mem_space _ hi))
    exact hw (le.eq_of_not_lt (fun h => (rank_strict _ h).ne rwz.symm)).symm
  exact ⟨Z,haz,hzy,hr,hz⟩
termination_by rank (lift p) Y
decreasing_by exact rank_strict _ hzy

end Kalai.Heights
