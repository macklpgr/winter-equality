import Kalai.ClassificationForce

/-! # The translated case. No proper subset survives -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {H R : Set E} {d r c o : E} {t f : Aff E}

theorem Free.center (k : Free V A B c) : Centered V c := by
  rw [k.eq]
  exact fun _ hx => hx.imp (k.left_symm _) (k.right_symm _)

private theorem high (h : Centered V c) (hf : Bits V f) (hv : Varies V f)
    (k : Centered A c) (ne : A.Nonempty) (s : A ⊆ V) :
    ∃ a ∈ A, f a = 1 := by
  obtain ⟨a,ha⟩ := ne
  rcases hf _ (s ha) with e|e
  · exact ⟨c+c-a,k _ ha,by rw [h.flip hf hv,e,sub_zero]⟩
  exact ⟨a,ha,e⟩

theorem Free.two_high (k : Free V A B c) (hf : Bits V f) (hv : Varies V f) :
    (Far V f).Nontrivial := by
  obtain ⟨a,ha,_⟩ := k.left
  obtain ⟨b,hb,_⟩ := k.right
  obtain ⟨x,hx,ex⟩ := high k.center hf hv k.left_symm ⟨a,ha⟩ k.sub
  obtain ⟨y,hy,ey⟩ := high k.center hf hv k.right_symm ⟨b,hb⟩ k.symm.sub
  refine ⟨x,⟨k.sub hx,ex⟩,y,⟨k.symm.sub hy,ey⟩,?_⟩
  rintro rfl
  have e := sub_eq_zero.mp (Submodule.disjoint_def.mp k.disjoint _
    (k.left_symm.in_dir hx) (k.right_symm.in_dir hy))
  have q := k.center.flip hf hv c
  rw [add_sub_cancel_right,← e,ex] at q
  norm_num at q

private theorem flat_displacement (g : Grid V A B o) (hx : x ∈ V) (ex : f x = 0)
    (hr : r ∈ V) (flat : ¬ Varies B f) :
    ∃ w ∈ V, r ≠ w ∧ r-w ∈ directions {a ∈ V | f a = 0} := by
  obtain ⟨a,ha,b,hb,rfl⟩ := g.parts hr
  obtain ⟨u,hu,v,hv,rfl⟩ := g.parts hx
  obtain ⟨b',hb',ne⟩ :=
    ((Set.nontrivial_iff_exists_ne g.right).mpr g.right_extra).exists_ne b
  have mem (z) (hz : z ∈ B) : u+z-o ∈ {a ∈ V | f a = 0} := by
    refine ⟨g.mem hu hz,?_⟩
    rw [aff_add_sub,same_of_not_varies flat hz hv,← aff_add_sub,ex]
  refine ⟨a+b'-o,g.mem ha hb',?_,?_⟩
  · intro eq
    exact ne (add_left_cancel (sub_left_inj.mp eq)).symm
  rw [show a+b-o-(a+b'-o) = u+b-o-(u+b'-o) by abel]
  exact dir_mem (mem _ hb) (mem _ hb')

theorem Grid.displacement (g : Grid V A B o) (hf : Bits V f)
    (hx : x ∈ V) (ex : f x = 0) (hr : r ∈ V) :
    ∃ w ∈ V, r ≠ w ∧ r-w ∈ directions {a ∈ V | f a = 0} := by
  by_cases v : Varies A f
  · exact flat_displacement g hx ex hr (g.rect.flat hf v)
  exact flat_displacement g.symm hx ex hr v

variable [FiniteDimensional ℝ E]

/-- For an omitted vertex the corresponding translated point fails a binary
test. The test is constant on all selected vertices. -/
theorem Shift.separator (s : Shift V H R t d) (h : Facet V H t)
    (hx : x ∈ H) (hn : x ∉ R) : ∃ f : Aff E, Bits H f ∧ f x = 0 ∧ ∀ a ∈ R, f a = 1 := by
  have miss : d+x ∉ V := by
    intro mem
    obtain ⟨b,hb⟩ := h.far
    obtain ⟨r,hr,rfl⟩ := s.parts hb
    have eq : t (d+x) = t (d+r) := by
      rw [aff_translate,aff_translate,h.zero hx,h.zero (s.1 hr)]
    obtain ⟨y,hy,e⟩ := s.parts (show d+x ∈ Far V t from ⟨mem,eq.trans hb.2⟩)
    exact hn ((add_left_cancel e : y = x) ▸ hy)
  obtain ⟨f,hf,he⟩ : ∃ f : Aff E, Bits V f ∧ ¬ Heights.Binary (f (d+x)) := by
    by_contra! h'
    exact miss (h.cfg.mem_of_bits h')
  have ne (a) (ha : a ∈ R) : f x ≠ f a := by
    intro eq
    apply he
    rw [aff_translate,eq,← aff_translate]
    exact hf _ (s.top ha).1
  rcases hf x (h.sub hx) with e|e
  · refine ⟨f,hf.mono h.sub,e,fun a ha => ?_⟩
    exact (hf _ (h.sub (s.1 ha))).resolve_left (fun u => ne _ ha (e.trans u.symm))
  refine ⟨complBit f,hf.compl.mono h.sub,by rw [complBit_apply,e,sub_self],fun a ha => ?_⟩
  have z := (hf _ (h.sub (s.1 ha))).resolve_right (fun u => ne _ ha (e.trans u.symm))
  rw [complBit_apply,z,sub_zero]

theorem Shift.covers (s : Shift V H R t d) (h : Facet V H t) (j : Joins H A B)
    (ns : ¬ Split V) (model : Model A) : A ⊆ R := by
  induction model generalizing B with
  | point x =>
    obtain ⟨a,ha,hx⟩ := s.touches h j ns
    rw [Set.mem_singleton_iff] at hx
    exact singleton_subset_iff.mpr (hx ▸ ha)
  | grid g _ _ _ _ =>
    intro x hx
    by_contra hn
    obtain ⟨r,hr⟩ := s.touches h j ns
    obtain ⟨f,hf,e,u⟩ := s.separator h (j.sub hx) hn
    have bits := hf.mono j.sub
    obtain ⟨w,hw,ne,dir⟩ := g.displacement bits hx e hr.2
    exact ne (s.force h j ns bits (fun _ hy => u _ hy.1) hr hw dir)
  | join k _ _ ih ik =>
    rw [k.eq]
    exact Set.union_subset (ih (j.reassoc k)) (ik (j.reassoc k.symm))
  | free k _ _ _ _ =>
    intro x hx
    by_contra hn
    obtain ⟨r,hr⟩ := s.touches h j ns
    obtain ⟨f,hf,e,u⟩ := s.separator h (j.sub hx) hn
    have bits := hf.mono j.sub
    have v : Varies _ f :=
      ⟨x,hx,r,hr.2,by rw [e,u _ hr.1];exact zero_ne_one⟩
    obtain ⟨w,hw,ne⟩ := (k.two_high bits v).exists_ne r
    have facet := k.center.facet (h.bottom.patch j.patch j.left) bits v
    have par := facet.parallel ⟨hr.2,u _ hr.1⟩ hw
    exact ne (s.force h j ns bits (fun _ hy => u _ hy.1) hr hw.1 par).symm

theorem Shift.split (s : Shift V H R t d) (h : Facet V H t) (j : Joins H A B)
    (ma : Model A) (mb : Model B) : Split V := by
  by_contra ns
  have eq : R = H := Set.Subset.antisymm s.1
    (j.eq.symm ▸ Set.union_subset (s.covers h j ns ma) (s.covers h j.symm ns mb))
  apply ns
  apply h.prism d
  rw [s.2,eq]
  ext y
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,(add_comm x d).trans e⟩,
    fun ⟨x,hx,e⟩ => ⟨x,hx,(add_comm d x).trans e⟩⟩

end Kalai.Classification
