import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Exposed faces of a finite vector configuration

Faces are zero sets of linear forms nonnegative on all generating
vectors. The span dimension is their rank. A strictly positive form
makes the empty set the bottom face, as for the homogeneous lift
of a finite point set.
-/

noncomputable section
open scoped Classical

namespace Kalai.Exposed

variable {ι E : Type} [AddCommGroup E] [Module ℝ E]
    (v : ι → E)

def IsFace (S : Set ι) : Prop :=
  ∃ f : E →ₗ[ℝ] ℝ, (∀ i, 0 ≤ f (v i)) ∧ ∀ i, i ∈ S ↔ f (v i) = 0

def Face := {S : Set ι // IsFace v S}

instance [Fintype ι] : Fintype (Face v) := by unfold Face; infer_instance

instance : PartialOrder (Face v) := by unfold Face; infer_instance

def space (S : Face v) := Submodule.span ℝ (v '' S.val)

def rank (S : Face v) := Module.finrank ℝ (space v S)

theorem mem_space {X : Face v} {i : ι} (hi : i ∈ X.val) : v i ∈ space v X :=
  Submodule.subset_span (Set.mem_image_of_mem v hi)

theorem space_mono : Monotone (space v) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono h)

theorem ker_of_face (X : Face v) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ i, 0 ≤ f (v i)) ∧
      (∀ i, i ∈ X.val ↔ f (v i) = 0) ∧ space v X ≤ LinearMap.ker f := by
  obtain ⟨f,hn,he⟩ := X.property
  refine ⟨f,hn,he,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact (he i).mp hi

theorem mem_iff_space {X : Face v} {i : ι} : i ∈ X.val ↔ v i ∈ space v X := by
  obtain ⟨_,_,he,hk⟩ := ker_of_face v X
  exact ⟨mem_space v,fun h => (he i).mpr (hk h)⟩

section
variable [FiniteDimensional ℝ E]

theorem rank_strict : StrictMono (rank v) := by
  intro X Y h
  apply Submodule.finrank_lt_finrank_of_lt
  refine (space_mono v h.le).lt_of_not_ge (fun he => h.not_ge ?_)
  intro i hi
  exact (mem_iff_space v).mpr (he (mem_space v hi))

theorem exists_outside {X Y : Face v} (h : rank v X < rank v Y) :
    ∃ i ∈ Y.val, v i ∉ space v X := by
  by_contra! hn
  apply h.not_ge
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact hn i hi

end

instance : OrderTop (Face v) where
  top := ⟨Set.univ,0,by simp⟩
  le_top X := Set.subset_univ _

@[simp] theorem top_val : (⊤ : Face v).val = Set.univ := rfl

private theorem intersect (A B : Face v) : IsFace v (A.val ∩ B.val) := by
  obtain ⟨f,hf,ef⟩ := A.property
  obtain ⟨g,hg,eg⟩ := B.property
  refine ⟨f+g,fun i => add_nonneg (hf i) (hg i),fun i => ?_⟩
  rw [Set.mem_inter_iff,ef,eg,LinearMap.add_apply]
  constructor
  · rintro ⟨a,b⟩;rw [a,b,add_zero]
  · intro h
    constructor <;> linarith only [hf i,hg i,h]

instance : SemilatticeInf (Face v) where
  inf A B := ⟨A.val ∩ B.val,intersect v A B⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h k := Set.subset_inter h k

section
variable [Fintype ι]
open Finset

private def uppers (A B : Face v) :=
  univ.filter (fun Y : Face v => A ≤ Y ∧ B ≤ Y)

instance : Lattice (Face v) where
  sup A B := (uppers v A B).inf id
  le_sup_left _ _ := Finset.le_inf (fun _ h => (mem_filter.mp h).2.1)
  le_sup_right _ _ := Finset.le_inf (fun _ h => (mem_filter.mp h).2.2)
  sup_le _ _ _ h k := Finset.inf_le (f := id) (mem_filter.mpr ⟨mem_univ _,h,k⟩)
  inf := (· ⊓ ·)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

/-- A form nonnegative on a face cuts out a face of the entire configuration. -/
theorem relative {Y : Face v} (f : E →ₗ[ℝ] ℝ) (hf : ∀ i ∈ Y.val, 0 ≤ f (v i)) :
    ∃ Z : Face v, ∀ i, i ∈ Z.val ↔ i ∈ Y.val ∧ f (v i) = 0 := by
  obtain ⟨g,hg,e⟩ := Y.property
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => -f (v i) / g (v i))).bddAbove
  have pos (i : ι) (hi : i ∉ Y.val) : 0 < (f + (c+1) • g) (v i) := by
    have hp := lt_of_le_of_ne (hg i) (Ne.symm (mt (e i).mpr hi))
    have l : -f (v i) / g (v i) < c+1 :=
      lt_of_le_of_lt (hc (Set.mem_range_self i)) (lt_add_one c)
    rw [LinearMap.add_apply, LinearMap.smul_apply,smul_eq_mul]
    linarith only [(div_lt_iff₀ hp).mp l]
  have elt : IsFace v {i | i ∈ Y.val ∧ f (v i) = 0} := by
    refine ⟨f + (c+1) • g, fun i => ?_, fun i => ?_⟩
    · by_cases h : i ∈ Y.val
      · simpa only [LinearMap.add_apply, LinearMap.smul_apply, (e i).mp h, smul_zero,
          add_zero] using hf i h
      exact (pos i h).le
    · by_cases h : i ∈ Y.val
      · simp [h,(e i).mp h]
      exact ⟨fun e => (h e.1).elim, fun he => ((pos i h).ne' he).elim⟩
  exact ⟨⟨_,elt⟩,fun _ => Iff.rfl⟩

end

variable [Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))]

private theorem empty_face : IsFace v ∅ := by
  obtain ⟨f,hf⟩ := (Fact.out : ∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))
  exact ⟨f,fun i => (hf i).le,fun i => by simp [(hf i).ne']⟩

instance : BoundedOrder (Face v) where
  top := ⊤
  le_top _ := le_top
  bot := ⟨∅,empty_face v⟩
  bot_le _ := Set.empty_subset _

@[simp] theorem bot_val : (⊥ : Face v).val = ∅ := rfl
@[simp] theorem rank_bot : rank v ⊥ = 0 := by
  rw [rank,space,bot_val,Set.image_empty,Submodule.span_empty]
  simp

end Kalai.Exposed
