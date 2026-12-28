import Kalai.ClassificationSign

/-! # Mixed sections without a codimension assumption -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {H R : Set E} {d a b r : E} {t f u : Aff E}

theorem aff_reflect (f : Aff E) (d x : E) : f (d-x) = f d + f 0 - f x := by
  simpa only [add_zero] using aff_add_sub f d 0 x

theorem Shift.eval (s : Shift V H R t d) 
    (hf : Bits V f) (hr : r ∈ R) (hb : b ∈ R)
    (er : f r = 1) (eb : f b = 0) (x : E) : f (d+x) = f x := by
  have lo := (hf.bound (s.top hb).1).1
  have hi := (hf.bound (s.top hr).1).2
  rw [aff_translate,eb] at lo
  rw [aff_translate,er] at hi
  rw [aff_translate]
  linarith only [lo,hi]

theorem Twist.eval (s : Twist V H R t d) 
    (hf : Bits V f) (hr : r ∈ R) (hb : b ∈ R)
    (er : f r = 1) (eb : f b = 0) (x : E) : f (d-x) = 1 - f x := by
  have lo := (hf.bound (s.top hr).1).1
  have hi := (hf.bound (s.top hb).1).2
  rw [aff_reflect,eb] at hi
  rw [aff_reflect,er] at lo
  rw [aff_reflect]
  linarith only [lo,hi]

theorem affine_hull_map (p : E →ᵃ[ℝ] E) (h : ∀ x ∈ A, p x ∈ B) (hx : x ∈ hull A) :
    p x ∈ hull B := by
  have sub : p '' A ⊆ B := by rintro _ ⟨x,hx,rfl⟩;exact h _ hx
  apply convexHull_mono sub
  rw [← p.image_convexHull]
  exact Set.mem_image_of_mem _ hx

variable [FiniteDimensional ℝ E]

theorem Joins.cancel (j : Joins H A B) (h : Config H)
    (ha : a ∈ hull A) (hr : r ∈ hull A) (hb : b ∈ hull B)
    (hx : x ∈ hull H) (e : a-r = b-x) : a = r := by
  obtain ⟨m,ma,mb⟩ := j.glue (AffineMap.const ℝ E 1) 0
  have k : Mass H A B m := ⟨j,fun _ hy => ma hy,fun _ hy => mb hy⟩
  have q := congrArg m.linear e
  rw [aff_sub,aff_sub,aff_eq_hull k.one _ ha,aff_eq_hull k.one _ hr,
    aff_eq_hull k.zero _ hb] at q
  have xb := k.zero_hull hx (by linarith only [q])
  apply h.bits_ext
  intro f _
  obtain ⟨g,ga,gb⟩ := j.glue f 0
  have z : ∀ y ∈ B, g y = 0 := fun _ hy => gb hy
  have eq := congrArg g.linear e
  rw [aff_sub,aff_sub,aff_agree_hull ga ha,aff_agree_hull ga hr,aff_eq_hull z _ hb,
    aff_eq_hull z _ xb,sub_self] at eq
  exact sub_eq_zero.mp eq

theorem Facet.mixed (h : Facet V H t) (hu : Bits V u)
    (hy : y ∈ Far V t) (hx : x ∈ H) (hn : ∃ z ∈ V, u z = 0)
    (dir : y-x ∈ directions {w ∈ V | u w = 0}) :
    ∃ z ∈ hull {w ∈ Far V t | u w = 0}, ∃ b ∈ hull H, y-x = z-b := by
  let W := {w ∈ V | u w = 0}
  have patch : Patch V W := Cut V u (fun _ hw => (hu.bound hw).1)
  have n : W.Nonempty := hn
  have hk := h.cfg.sections _ patch.exposed (n.mono (sub_hull W))
  have w : y-x ∈ hull W - hull W := by
    rw [← hk]
    exact ⟨Set.mem_sub.mpr ⟨y,sub_hull V hy.1,x,sub_hull V (h.sub hx),rfl⟩,
      dir_mono (sub_hull W) dir⟩
  obtain ⟨z,hz,b,hb,e⟩ := Set.mem_sub.mp w
  have sub : hull W ⊆ hull V := convexHull_mono patch.sub
  have q := congrArg t.linear e
  rw [aff_sub,aff_sub,hy.2,h.zero hx] at q
  have le := (h.bits.on_hull (sub hz)).2
  have ge := (h.bits.on_hull (sub hb)).1
  refine ⟨z,?_,b,?_,e.symm⟩
  · rw [hull_cut (V := Far V t) (f := u) (fun _ ha => (hu.bound ha.1).1),h.far_hull]
    exact ⟨⟨sub hz,by linarith only [le,ge,q]⟩,aff_eq_hull
      (A := W) (f := u) (t := 0) (fun _ h => h.2) _ hz⟩
  rw [h.hull_eq]
  exact ⟨sub hb,by linarith only [le,ge,q]⟩

end Kalai.Classification
