import Kalai.ClassificationFans

/-! # The opposite layer over a product facet is a product -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {o d : E} {t f : Aff E} {H G U R S : Set E}

/-- Product coordinates, allowing a singleton factor. -/
structure Rectangle (V A B : Set E) (o : E) : Prop where
  left : o ∈ A
  right : o ∈ B
  eq : V = {x | ∃ a ∈ A, ∃ b ∈ B, x = a + b - o}

theorem Grid.rect (g : Grid V A B o) : Rectangle V A B o := ⟨g.left,g.right,g.eq⟩

omit [NormedSpace ℝ E] in
theorem Rectangle.symm (h : Rectangle V A B o) : Rectangle V B A o := by
  refine ⟨h.right,h.left,h.eq.trans ?_⟩
  ext x
  exact ⟨fun ⟨a,ha,b,hb,e⟩ => ⟨b,hb,a,ha,by rw [e,add_comm]⟩,
    fun ⟨b,hb,a,ha,e⟩ => ⟨a,ha,b,hb,by rw [e,add_comm]⟩⟩

omit [NormedSpace ℝ E] in
theorem Rectangle.mem (h : Rectangle V A B o) (ha : x ∈ A) (hb : y ∈ B) : x + y - o ∈ V :=
  h.eq.symm ▸ (show x + y - o ∈ {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b - o} from ⟨x,ha,y,hb,rfl⟩)

omit [NormedSpace ℝ E] in
theorem Rectangle.sub (h : Rectangle V A B o) : A ⊆ V := fun _ hx => by
  simpa using h.mem hx h.right

omit [NormedSpace ℝ E] in
theorem Rectangle.parts (h : Rectangle V A B o) (hx : x ∈ V) :
    ∃ a ∈ A, ∃ b ∈ B, x = a + b - o := by rw [h.eq] at hx; exact hx

theorem Rectangle.dirs (h : Rectangle V A B o) :
    directions V ≤ directions A ⊔ directions B := by
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_sub.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := h.parts hy
  obtain ⟨p,hp,q,hq,rfl⟩ := h.parts hz
  exact Submodule.mem_sup.mpr ⟨a-p,dir_mem ha hp,b-q,dir_mem hb hq,by abel⟩

theorem Rectangle.flat (h : Rectangle V A B o) (hf : Bits V f) (hv : Varies A f) :
    ¬ Varies B f := by
  intro hu
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hv.both (hf.mono h.sub)
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := hu.both (hf.mono h.symm.sub)
  have lo := (hf.bound (h.mem ha hp)).1
  have hi := (hf.bound (h.mem hb hq)).2
  rw [aff_add_sub,ea,ep] at lo
  rw [aff_add_sub,eb,eq] at hi
  linarith only [lo,hi]

theorem Rectangle.tracks (h : Rectangle V A B o) (s : V ⊆ U) : Tracks U V A := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := h.parts hx
  refine ⟨a,ha,?_⟩
  intro f hf hv
  rw [aff_add_sub,same_of_not_varies (h.flat (hf.mono s) hv) hb h.right,add_sub_cancel_right]

def Slice (G A : Set E) (d : E) := {x ∈ G | x-d ∈ directions A}

theorem slice_dirs (G A : Set E) (d : E) : directions (Slice G A d) ≤ directions A := by
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_sub.mp hx
  rw [show y-z = (y-d)-(z-d) by abel]
  exact (directions A).sub_mem hy.2 hz.2

theorem varies_of_dirs (h : directions R ≤ directions A) (hv : Varies R f) :
    Varies A f := by
  obtain ⟨a,ha,b,hb,hne⟩ := hv
  by_contra hn
  exact hne (sub_eq_zero.mp ((aff_sub f a b).symm.trans
    (zero_of_not_varies hn (h (dir_mem ha hb)))))

variable [FiniteDimensional ℝ E]

private theorem corner (h : Facet V H t) (g : Grid H A B o) (hd : d ∈ Far V t)
    (ha : x ∈ directions A) (hb : y ∈ directions B)
    (hs : d+x+y ∈ Far V t) : d+x ∈ Far V t := by
  constructor
  · apply h.cfg.mem_of_bits
    intro f hf
    by_cases he : Varies A f
    · have eq : f (d+x+y) = f (d+x) := by
        rw [add_comm,aff_translate,zero_of_not_varies (g.rect.flat (hf.mono h.sub) he) hb,zero_add]
      rw [← eq]
      exact hf _ hs.1
    rw [add_comm,aff_translate,zero_of_not_varies he ha,zero_add]
    exact hf _ hd.1
  have e : t.linear x = 0 := h.ker (dir_mono g.sub ha)
  rw [add_comm,aff_translate,e,zero_add,hd.2]

theorem Facet.rectangle (h : Facet V H t) (g : Grid H A B o) (hd : d ∈ Far V t) :
    Rectangle (Far V t) (Slice (Far V t) A d) (Slice (Far V t) B d) d := by
  refine ⟨⟨hd,by simp⟩,⟨hd,by simp⟩,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (g.rect.dirs (h.parallel hx hd))
    have eq : d+u+w = x := by rw [add_assoc,e];abel
    exact ⟨d+u,⟨corner h g hd hu hw (eq.symm ▸ hx),by simpa⟩,
      d+w,⟨corner h g.symm hd hw hu (by rw [add_right_comm,eq];exact hx),by simpa⟩,
      by rw [show d+u+(d+w)-d = d+u+w by abel,eq]⟩
  rintro ⟨a,ha,b,hb,rfl⟩
  refine ⟨h.cfg.mem_of_bits ?_,by rw [aff_add_sub,ha.1.2,hb.1.2,hd.2,add_sub_cancel_right]⟩
  intro f hf
  rw [aff_add_sub]
  by_cases hv : Varies A f
  · have e := zero_of_not_varies (g.rect.flat (hf.mono h.sub) hv) hb.2
    rw [aff_sub,sub_eq_zero] at e
    rw [e,add_sub_cancel_right]
    exact hf _ ha.1.1
  have e := zero_of_not_varies hv ha.2
  rw [aff_sub,sub_eq_zero] at e
  rw [e,add_sub_cancel_left]
  exact hf _ hb.1.1

end Kalai.Classification
