import Kalai.Diamond

/-!
# The homogeneous lift of a finite point configuration

Points are embedded as vectors of height one.
-/
noncomputable section
open scoped Classical
open Module
namespace Kalai.Exposed

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]

variable (p : ι → E)

/-- Embed affine points as vectors of height one. -/
def lift (i : ι) : E × ℝ := (p i,1)

instance : Fact (∃ f : E × ℝ →ₗ[ℝ] ℝ, ∀ i, 0 < f (lift p i)) :=
  ⟨LinearMap.snd ℝ E ℝ,fun _ => zero_lt_one⟩

omit [Fintype ι] in
theorem isFace_lift (S : Set ι) :
    IsFace (lift p) S ↔ ∃ (f : E →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ i, f (p i) ≤ b) ∧ ∀ i, i ∈ S ↔ f (p i) = b := by
  constructor
  · rintro ⟨h,hn,he⟩
    refine ⟨-(h.comp (LinearMap.inl ℝ E ℝ)),h (0,1),fun i => ?_,fun i => ?_⟩
    · have eq : lift p i = (p i,0) + (0,1) := by simp [lift]
      change -h (p i,0) ≤ _
      have k := hn i
      rw [eq,map_add] at k
      linarith only [k]
    · have eq : lift p i = (p i,0) + (0,1) := by simp [lift]
      rw [he,eq,map_add]
      change h (p i,0) + h (0,1) = 0 ↔ -h (p i,0) = h (0,1)
      constructor <;> intro k <;> linarith only [k]
  rintro ⟨f,b,hn,he⟩
  refine ⟨b • LinearMap.snd ℝ E ℝ - f.comp (LinearMap.fst ℝ E ℝ),fun i => ?_,fun i => ?_⟩
  · change 0 ≤ b*1 - f (p i)
    rw [mul_one]
    exact sub_nonneg.mpr (hn i)
  · rw [he]
    change f (p i) = b ↔ b*1 - f (p i) = 0
    rw [mul_one,sub_eq_zero,eq_comm]

variable [FiniteDimensional ℝ E]

omit [Fintype ι] in
theorem rank_lift (hp : Submodule.span ℝ (Set.range (lift p)) = ⊤) :
    rank (lift p) ⊤ = finrank ℝ E + 1 := by
  rw [rank,space,top_val,Set.image_univ,hp,finrank_top,finrank_prod,finrank_self]

end Kalai.Exposed
