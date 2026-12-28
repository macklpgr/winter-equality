import Kalai.ClassificationLayer

/-! # Width across an adjacent facet -/

noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable [FiniteDimensional ℝ E] {t f u : Aff E}

theorem hull_cut {f : Aff E} (hf : ∀ x ∈ V, 0 ≤ f x) :
    hull {x ∈ V | f x = 0} = {x ∈ hull V | f x = 0} :=
  (Cut V f hf).hull_eq (f := f) (fun _ hx => ⟨hf _ hx,and_iff_right hx⟩)

theorem Facet.hull_eq (h : Facet V A t) :
    hull A = {x ∈ hull V | t x = 0} :=
  h.patch.hull_eq (f := t) (fun _ hx => ⟨(h.bits.bound hx).1,h.cut _ hx⟩)

theorem Facet.far_hull (h : Facet V A t) :
    hull (Far V t) = {x ∈ hull V | t x = 1} := by
  have e := h.far_patch.hull_eq (f := complBit t)
    (fun x hx => ⟨(h.bits.compl.bound hx).1,by
      change (x ∈ V ∧ t x = 1) ↔ 1-t x = 0
      rw [and_iff_right hx,sub_eq_zero,eq_comm]⟩)
  simpa only [complBit_apply,sub_eq_zero,eq_comm (a := (1:ℝ))] using e

omit [FiniteDimensional ℝ E] in
theorem dir_congr {f g : Aff E} (he : EqOn f g A) (hx : x ∈ directions A) :
    f.linear x = g.linear x := by
  have hv : directions A ≤ LinearMap.ker (f-g).linear :=
    dir_const (r := 0) (fun _ ha => sub_eq_zero.mpr (he ha))
  exact sub_eq_zero.mp (show f.linear x - g.linear x = 0 from hv hx)

omit [FiniteDimensional ℝ E] in
theorem Facet.adjacent (h : Facet V A t) (k : Facet A B f)
    (hu : Bits V u) (he : EqOn u f A) (hz : z ∈ Far V t) (hz' : u z = 0) :
    Facet V {x ∈ V | u x = 0} u := by
  let D := {x ∈ V | u x = 0}
  have sub : B ⊆ D := fun _ hx => ⟨h.sub (k.sub hx),(he (k.sub hx)).trans (k.zero hx)⟩
  obtain ⟨x,hx⟩ := k.far
  refine ⟨h.cfg,k.ne.mono sub,hu,sep_subset _ _,fun _ hx => and_iff_right hx,
    ⟨x,h.sub hx.1,(he hx.1).trans hx.2⟩,?_⟩
  obtain ⟨a,ha⟩ := k.ne
  have m : z-a ∈ directions D := dir_mem ⟨hz.1,hz'⟩ (sub ha)
  have sub' : directions D ≤ directions V := dir_mono (sep_subset _ _)
  intro w hw hw'
  let q := t.linear w
  have inA : w - q • (z-a) ∈ directions A := by
    apply h.dir _ ((directions V).sub_mem hw ((directions V).smul_mem q (sub' m)))
    rw [map_sub,map_smul,aff_sub,hz.2,h.zero (k.sub ha),sub_zero,smul_eq_mul,mul_one]
    exact sub_self _
  have inB : w - q • (z-a) ∈ directions B := by
    apply k.dir _ inA
    rw [← dir_congr he inA,map_sub,map_smul,aff_sub,hz',(sub ha).2,hw']
    simp
  have mem := (directions D).add_mem (dir_mono sub inB) ((directions D).smul_mem q m)
  rwa [sub_add_cancel] at mem

/-- If a binary extension of a facet slack takes both values on the opposite
layer, an equal-height difference can be represented on its zero sets. -/
theorem Facet.cross (h : Facet V A t) (k : Facet A B f)
    (hu : Bits V u) (he : EqOn u f A) (hz : ∃ z ∈ Far V t, u z = 0)
    (hx : x ∈ A) (hx' : f x = 1) (hy : y ∈ Far V t) (hy' : u y = 1) :
    ∃ w ∈ hull {w ∈ Far V t | u w = 0}, ∃ b ∈ hull B, y-x = w-b := by
  obtain ⟨z,hz,hz'⟩ := hz
  have adj := h.adjacent k hu he hz hz'
  obtain ⟨w,hw,b,hb,eq⟩ := adj.width hy.1 (h.sub hx) (hy'.trans ((he hx).trans hx').symm)
  rw [adj.hull_eq] at hw hb
  have e := congrArg t.linear eq
  rw [aff_sub,aff_sub,hy.2,h.zero hx] at e
  have le := (h.bits.on_hull hw.1).2
  have ge := (h.bits.on_hull hb.1).1
  have wb : t w = 1 := by linarith only [le,ge,e]
  have bb : t b = 0 := by linarith only [le,ge,e]
  have ba : b ∈ hull A := by rw [h.hull_eq];exact ⟨hb.1,bb⟩
  refine ⟨w,?_,b,?_,eq⟩
  · rw [hull_cut (V := Far V t) (f := u) (fun _ ha => (hu.bound ha.1).1),h.far_hull]
    exact ⟨⟨hw.1,wb⟩,hw.2⟩
  rw [k.hull_eq]
  exact ⟨ba,(aff_agree_hull he ba).symm.trans hb.2⟩

end Kalai.Classification
