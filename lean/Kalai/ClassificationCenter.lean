import Kalai.ClassificationPrism

/-! # Centrally symmetric bottom layer -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {t f : Aff E} {c : E}

theorem Facet.bottom_varies (h : Facet V A t) (hv : Varies (Far V t) f) :
    Varies A f := by
  obtain ⟨a,ha,b,hb,hne⟩ := hv
  by_contra hc
  exact hne (sub_eq_zero.mp ((aff_sub f a b).symm.trans
    (zero_of_not_varies hc (h.parallel ha hb))))

/-- A nonconstant binary slack defines a facet if all variations of the
opposite layer are parallel to its zero layer. -/
theorem facet_of_parallel (h : Config V) (hf : Bits V f)
    (hn : A.Nonempty) (hs : A ⊆ V) (he : ∀ x ∈ V, x ∈ A ↔ f x = 0)
    (hy : y ∈ Far V f) (hp : ∀ x ∈ Far V f, x-y ∈ directions A) : Facet V A f := by
  refine ⟨h,hn,hf,hs,he,⟨y,hy⟩,?_⟩
  obtain ⟨a,ha⟩ := hn
  let p : E →ₗ[ℝ] E := LinearMap.id - f.linear.smulRight (y-a)
  have m (x) (hx : x ∈ V) : p (x-a) ∈ directions A := by
    change x-a - f.linear (x-a) • (y-a) ∈ directions A
    rw [aff_sub,(he _ (hs ha)).mp ha,sub_zero]
    rcases hf x hx with e|e
    · rw [e,zero_smul,sub_zero]
      exact dir_mem ((he x hx).mpr e) ha
    rw [e,one_smul,sub_sub_sub_cancel_right]
    exact hp _ ⟨hx,e⟩
  have le : directions V ≤ (directions A).comap p := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨x,hx,w,hw,rfl⟩ := Set.mem_sub.mp hz
    change p (x-w) ∈ directions A
    rw [show x-w = (x-a)-(w-a) by abel,map_sub]
    exact (directions A).sub_mem (m _ hx) (m _ hw)
  intro u hu hz
  have hmem : u - f.linear u • (y-a) ∈ directions A := le hu
  rwa [hz,zero_smul,sub_zero] at hmem

theorem Centered.flip (h : Centered A c) (hf : Bits A f) (hv : Varies A f) (x : E) :
    f (c+c-x) = 1-f x := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hv.both hf
  have lo := (hf.bound (h b hb)).1
  have hi := (hf.bound (h a ha)).2
  rw [aff_add_sub,eb] at lo
  rw [aff_add_sub,ea] at hi
  rw [aff_add_sub]
  linarith only [lo,hi]

theorem Centered.facet (h : Centered A c) (k : Config A) (hf : Bits A f) (hv : Varies A f) :
    Facet A {x ∈ A | f x = 0} f := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hv.both hf
  apply facet_of_parallel (A := {x ∈ A | f x = 0}) k hf ⟨a,ha,ea⟩ (sep_subset _ _) (fun _ hx => and_iff_right hx)
    (y := b) ⟨hb,eb⟩
  intro x hx
  have m {z} (hz : z ∈ Far A f) : c+c-z ∈ {x ∈ A | f x = 0} := by
    exact ⟨h z hz.1,by rw [h.flip hf hv,hz.2,sub_self]⟩
  rw [show x-b = (c+c-b)-(c+c-x) by abel]
  exact dir_mem (m ⟨hb,eb⟩) (m hx)

variable [FiniteDimensional ℝ E]

/-- A minimizer on the opposite layer agrees with the unique minimizer
on the centered layer on all varying binary coordinates. -/
private theorem agree (h : Facet V A t) (hc : Centered A c) (hx : x ∈ A)
    (hy : y ∈ Far V t) (p : Aff E) (hp : ∀ a ∈ A, 0 ≤ p a ∧ (a = x ↔ p a = 0))
    (hq : ∀ a ∈ Far V t, p y ≤ p a)
    (hf : Bits V f) (hv : Varies (Far V t) f) (hx' : f x = 0) : f y = 0 := by
  rcases hf _ hy.1 with r|r
  · exact r
  exfalso
  have hv' := h.bottom_varies hv
  have hb := hf.mono h.sub
  have k := hc.facet h.bottom hb hv'
  have flip := hc.flip hb hv'
  obtain ⟨z,hz,b,hb',e⟩ := h.cross k hf (fun _ _ => rfl)
    (hv.both (hf.mono (sep_subset _ _))).1 (hc _ hx) (by rw [flip,hx',sub_zero]) hy r
  have yz := aff_ge_hull hq z (convexHull_mono (sep_subset _ _) hz)
  obtain ⟨m,hm,mm⟩ := finite_max k.bottom.finite k.ne p
  have le := aff_le_hull mm b hb'
  have ne : c+c-m ≠ x := by
    intro e
    have eq := flip m
    rw [e,hx',hm.2] at eq
    norm_num at eq
  have lt := (hp _ (hc m hm.1)).1.lt_of_ne (Ne.symm (mt (hp _ (hc m hm.1)).2.mpr ne))
  have pq := congrArg p.linear e
  rw [aff_sub,aff_sub,aff_add_sub,(hp x hx).2.mp rfl] at pq
  rw [aff_add_sub] at lt
  linarith only [pq,yz,le,lt]

theorem Facet.centered_split (h : Facet V A t) (hc : Centered A c) : Split V := by
  apply h.match_far
  intro x hx
  obtain ⟨p,hp⟩ := (h.bottom.vertex hx).expose
  obtain ⟨y,hy,hq⟩ := finite_min h.top.finite h.far p
  refine ⟨y,hy,?_⟩
  intro f hf hv
  rcases hf x (h.sub hx) with he|he
  · exact he.trans (agree h hc hx hy p hp hq hf hv he).symm
  have eq := agree h hc hx hy p hp hq hf.compl hv.compl (by rw [complBit_apply,he,sub_self])
  rw [complBit_apply] at eq
  exact he.trans (sub_eq_zero.mp eq)

end Kalai.Classification
