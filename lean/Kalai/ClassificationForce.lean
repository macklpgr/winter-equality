import Kalai.ClassificationMixed

/-! # Restricting the support on a single join block -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable [FiniteDimensional ℝ E] {H R : Set E} {d r : E} {t f : Aff E}

/-- A binary map on one block taking value one on every selected point
rules out displacements at those points parallel to its zero face. -/
theorem Shift.force (s : Shift V H R t d) (h : Facet V H t) (j : Joins H A B)
    (ns : ¬ Split V) (hf : Bits A f) (one : ∀ w ∈ R ∩ A, f w = 1)
    (hr : r ∈ R ∩ A) (hx : x ∈ A) (dir : r-x ∈ directions {w ∈ A | f w = 0}) :
    r = x := by
  obtain ⟨b,hb⟩ := s.touches h j.symm ns
  obtain ⟨u,hu,ua,ub⟩ := h.extend_left j hf
  have eval := s.eval hu hr.1 hb.1 ((ua hr.2).trans (one _ hr)) (ub b hb.2)
  let W := {w ∈ V | u w = 0}
  have sub : {w ∈ A | f w = 0} ⊆ W :=
    fun _ hw => ⟨h.sub (j.sub hw.1),(ua hw.1).trans hw.2⟩
  have bz : b ∈ W := ⟨h.sub (j.symm.sub hb.2),ub _ hb.2⟩
  have tz : d+b ∈ W := ⟨(s.top hb.1).1,(eval b).trans bz.2⟩
  have m : d+r-x ∈ directions W := by
    rw [show d+r-x = (d+b-b)+(r-x) by abel]
    exact (directions W).add_mem (dir_mem tz bz) (dir_mono sub dir)
  obtain ⟨z,hz,q,hq,e⟩ := h.mixed hu (s.top hr.1) (j.sub hx) ⟨b,bz⟩ m
  have zm : z-d ∈ hull B := by
    apply affine_hull_map (AffineMap.id ℝ E - AffineMap.const ℝ E d) _ hz
    rintro y ⟨hy,ey⟩
    obtain ⟨a,ha,rfl⟩ := s.parts hy
    have ea := s.1 ha
    rw [j.eq] at ea
    change d+a-d ∈ B
    rw [add_comm,add_sub_cancel_right]
    exact ea.resolve_left (fun k => one_ne_zero
      (((eval _).trans ((ua k).trans (one _ ⟨ha,k⟩))).symm.trans ey))
  apply j.cancel h.bottom (sub_hull _ hr.2) (sub_hull _ hx) zm hq
  rw [show r-x = (d+r-x)-d by abel,e]
  abel

/-- In the reflected case, every facet slack positive somewhere on
the selected part has its entire support in the selected part. -/
theorem Twist.force (s : Twist V H R t d) (h : Facet V H t) (j : Joins H A B)
    (ns : ¬ Split V) (k : Facet A C f)
    (hr : r ∈ R ∩ A) (er : f r = 1) (hx : x ∈ A) (ex : f x = 1) : x ∈ R := by
  obtain ⟨b,hb⟩ := s.touches h j.symm ns
  obtain ⟨u,hu,ua,ub⟩ := h.extend_left j k.bits
  have eval := s.eval hu hr.1 hb.1 ((ua hr.2).trans er) (ub b hb.2)
  let W := {w ∈ V | u w = 0}
  have sub : C ⊆ W :=
    fun _ hw => ⟨h.sub (j.sub (k.sub hw)),(ua (k.sub hw)).trans (k.zero hw)⟩
  have bz : b ∈ W := ⟨h.sub (j.symm.sub hb.2),ub _ hb.2⟩
  have tz : d-r ∈ W := ⟨(s.top hr.1).1,by rw [eval,ua hr.2,er,sub_self]⟩
  have m : d-b-x ∈ directions W := by
    rw [show d-b-x = (d-r-b)+(r-x) by abel]
    exact (directions W).add_mem (dir_mem tz bz)
      (dir_mono sub (k.parallel ⟨hr.2,er⟩ ⟨hx,ex⟩))
  obtain ⟨z,hz,q,hq,e⟩ := h.mixed hu (s.top hb.1) (j.sub hx) ⟨b,bz⟩ m
  have zm : d-z ∈ hull (R ∩ A) := by
    apply affine_hull_map (AffineMap.const ℝ E d - AffineMap.id ℝ E) _ hz
    rintro y ⟨hy,ey⟩
    obtain ⟨a,ha,rfl⟩ := s.parts hy
    have ea := s.1 ha
    rw [j.eq] at ea
    change d-(d-a) ∈ R ∩ A
    rw [sub_sub_cancel]
    refine ⟨ha,ea.resolve_right (fun k => ?_)⟩
    rw [eval,ub a k,sub_zero] at ey
    exact one_ne_zero ey
  have eq : d-z = x := by
    apply j.cancel h.bottom (convexHull_mono inter_subset_right zm)
      (sub_hull _ hx) (sub_hull _ hb.2) hq
    rw [show d-z-x = b + (d-b-x) - z by abel,e]
    abel
  rw [eq] at zm
  have m' : x ∈ hull R ∩ H := ⟨convexHull_mono inter_subset_left zm,j.sub hx⟩
  rwa [h.bottom.hull_inter s.1] at m'

end Kalai.Classification
