import Kalai.ClassificationLinear

/-! # Proper faces of a free summand and recursive reduction -/

noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

open Submodule

theorem Centered.in_dir {c : E} (h : Centered A c) (hx : x ∈ A) :
    x - c ∈ directions A := by
  have d := dir_mem hx (h x hx)
  rw [show x-c = (2:ℝ)⁻¹ • (x-(c+c-x)) by module]
  exact (directions A).smul_mem _ d

theorem Free.symm {c : E} (h : Free V A B c) : Free V B A c :=
  ⟨h.right,h.left,h.right_symm,h.left_symm,h.disjoint.symm,h.eq.trans (union_comm _ _)⟩

theorem Free.sub {c : E} (h : Free V A B c) : A ⊆ V := h.eq.symm ▸ Set.subset_union_left

theorem Free.proper {c : E} (h : Free V A B c) : A ⊂ V := by
  obtain ⟨b,hb,hn⟩ := h.right
  refine ⟨h.sub,fun e => hn (sub_eq_zero.mp ?_)⟩
  exact Submodule.disjoint_def.mp h.disjoint _ (h.left_symm.in_dir (e (h.symm.sub hb)))
    (h.right_symm.in_dir hb)

theorem Free.proper_patch {c : E} (h : Free V A B c) (p : Patch A C) (hne : C ≠ A) :
    Patch V C := by
  obtain ⟨f,hf⟩ := p.expose
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ A, x ∉ C := by
    by_contra! hn
    exact hne (p.sub.antisymm hn)
  have fx := (hf x hx).1.lt_of_ne (fun e => hx' ((hf _ hx).2.mpr e.symm))
  have fc : 0 < f c := by
    have fp := (hf _ (h.left_symm _ hx)).1
    rw [aff_add_sub] at fp
    linarith only [fp,fx]
  obtain ⟨l,hl₁,hl₂⟩ := independent_forms h.disjoint f.linear 0
  let g := l.toAffineMap + AffineMap.const ℝ E (f c - l c)
  have agrees (a) (ha : a ∈ A) : g a = f a := by
    have e := hl₁ _ (h.left_symm.in_dir ha)
    rw [map_sub,aff_sub] at e
    change l a + (f c - l c) = f a
    linarith only [e]
  refine ⟨p.sub.trans h.sub,g,fun a ha => ?_⟩
  rw [h.eq] at ha
  rcases ha with ha|ha
  · rw [agrees _ ha]
    exact hf a ha
  have e := hl₂ _ (h.right_symm.in_dir ha)
  change l (a-c) = 0 at e
  rw [map_sub] at e
  have pos : 0 < g a := by
    change 0 < l a + (f c - l c)
    linarith only [fc,e]
  exact ⟨pos.le,⟨fun hc => (agrees _ (p.sub hc)).trans ((hf _ (p.sub hc)).2.mp hc),
    fun hz => (pos.ne' hz).elim⟩⟩

variable [FiniteDimensional ℝ E]

theorem Free.config {c : E} (h : Free V A B c) (k : Config V) : Config A := by
  obtain ⟨a,ha,_⟩ := h.left
  refine k.subconfig h.sub ⟨a,ha⟩ ?_
  intro X hx he
  have hp := h.proper_patch (patch_of_exposed hx) (fun e => he ((recover hx).symm.trans (congrArg hull e)))
  rw [← recover hx]
  exact hp.exposed

/-- One step of the classification. -/
inductive Split (V : Set E) : Prop
  | grid {A B : Set E} {o : E} (h : Grid V A B o)
  | join {A B : Set E} (h : Joins V A B)
  | free {A B : Set E} {c : E} (h : Free V A B c)

theorem Split.model (s : Split V) (h : Config V)
    (ih : ∀ W : Set E, W ⊂ V → Config W → Model W) : Model V := by
  cases s with
  | grid g =>
    exact Model.grid g
      (ih _ g.proper (h.patch (g.patch h) ⟨_,g.left⟩))
      (ih _ g.symm.proper (h.patch (g.symm.patch h) ⟨_,g.right⟩))
  | join j =>
    exact Model.join j (ih _ j.proper (h.patch j.patch j.left))
      (ih _ j.symm.proper (h.patch j.symm.patch j.right))
  | free f =>
    exact Model.free f (ih _ f.proper (f.config h))
      (ih _ f.symm.proper (f.symm.config h))

end Kalai.Classification
