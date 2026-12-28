import Kalai.ClassificationPositive

/-! # The reflected case. Splitting a twisted prism as a free sum -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {H K L R : Set E} {d c : E} {t : Aff E}

variable [FiniteDimensional ℝ E] in
theorem Config.join_of_supports (h : Config A) (hn : K.Nonempty) (hm : L.Nonempty)
    (sep : Disjoint K L) (eq : A = K ∪ L)
    (zero : ∀ C : Set E, ∀ f : Aff E, Facet A C f →
      (∀ x ∈ K, f x = 0) ∨ (∀ x ∈ L, f x = 0)) : Joins A K L := by
  refine ⟨hn,hm,?_,eq⟩
  apply Submodule.disjoint_def.mpr
  rintro ⟨x,r⟩ hk hl
  have hka : K ⊆ A := eq.symm ▸ Set.subset_union_left
  have hla : L ⊆ A := eq.symm ▸ Set.subset_union_right
  have same (a) (ha : a ∈ A) : x = r • a := by
    by_contra ne
    obtain ⟨C,f,k,hc,n⟩ := h.detect ha (hom_dir ha (hom_mono hka hk)) (sub_ne_zero.mpr ne)
    have q : Heights.homogeneous f (x,r) = 0 := by
      rcases zero C f k with z|z
      · exact hom_zero_aff z hk
      exact hom_zero_aff z hl
    have z := k.zero hc
    have e : f.linear a + f 0 = 0 := by
      simpa only [add_zero,z] using (aff_translate f a 0).symm
    change f.linear x + f 0 * r = 0 at q
    apply n
    rw [map_sub,map_smul,smul_eq_mul]
    linarith only [q,congrArg (fun y : ℝ => r*y) e]
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hm
  have p := same a (hka ha)
  have q := same b (hla hb)
  have r0 : r = 0 := by
    by_contra ne
    have e := smul_right_injective E ne (p.symm.trans q)
    exact Set.disjoint_left.mp sep ha (e.symm ▸ hb)
  rw [p,r0,zero_smul]
  rfl

variable [FiniteDimensional ℝ E] in
theorem Twist.covers (s : Twist V H R t d) (h : Facet V H t) (j : Joins H A B)
    (ns : ¬ Split V) : A ⊆ R := by
  by_contra hn
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hn
  have k : Joins A (A \ R) (R ∩ A) := by
    have he : A = (A \ R) ∪ (R ∩ A) := by ext; simp;tauto
    have sep : Disjoint (A \ R) (R ∩ A) := Set.disjoint_left.mpr (fun _ ha hb => ha.2 hb.1)
    apply (h.bottom.patch j.patch j.left).join_of_supports (K := A \ R)
      ⟨x,hx,hn⟩ (s.touches h j ns) sep he
    intro C f k
    by_cases e : ∀ y ∈ R ∩ A, f y = 0
    · exact Or.inr e
    push Not at e
    obtain ⟨r,hr,er⟩ := e
    left
    intro y hy
    exact (k.bits _ hy.1).resolve_right
      (fun ey => hy.2 (s.force h j ns k hr ((k.bits _ hr.2).resolve_left er) hy.1 ey))
  obtain ⟨a,ha,hb⟩ := s.touches h (j.reassoc k) ns
  exact hb.2 ha

def Double (A : Set E) (c : E) := A ∪ (fun a => c+c-a) '' A

omit [NormedSpace ℝ E] in
theorem Double.symm (A : Set E) (c : E) : Centered (Double A c) c := by
  rintro _ (ha|⟨a,ha,rfl⟩)
  · exact Or.inr ⟨_,ha,rfl⟩
  rw [sub_sub_cancel]
  exact Or.inl ha

private def recoverHom (t : Aff E) (c : E) : E →ₗ[ℝ] E × ℝ :=
  let f := (-2:ℝ) • t.linear
  (LinearMap.id + f.smulRight c).prod f

private theorem Double.dirs (c : E) (hc : t c + t c = 1)
    (ha : ∀ a ∈ A, t a = 0) : directions (Double A c) ≤
    (homSpace A).comap (recoverHom t c) := by
  have pos (a) (h : a ∈ A) : recoverHom t c (a-c) ∈ homSpace A := by
    have e : (-2:ℝ) * t.linear (a-c) = 1 := by
      rw [aff_sub,ha a h]
      linarith only [hc]
    change (a-c+((-2:ℝ) * t.linear (a-c)) • c,(-2:ℝ) * t.linear (a-c)) ∈ homSpace A
    rw [e,one_smul,sub_add_cancel]
    exact hom_mem h
  have mem (a) (h : a ∈ Double A c) : recoverHom t c (a-c) ∈ homSpace A := by
    rcases h with h|⟨b,hb,rfl⟩
    · exact pos _ h
    rw [show c+c-b-c = -(b-c) by abel,map_neg]
    exact (homSpace A).neg_mem (pos _ hb)
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hx
  change recoverHom t c (a-b) ∈ homSpace A
  rw [show a-b = (a-c)-(b-c) by abel,map_sub]
  exact (homSpace A).sub_mem (mem _ ha) (mem _ hb)

theorem Twist.full (s : Twist V H H t d) (h : Facet V H t) (j : Joins H A B) :
    Split V := by
  let c := (2:ℝ)⁻¹ • d
  have cd : c+c = d := by unfold c; module
  obtain ⟨a,ha⟩ := j.left
  obtain ⟨b,hb⟩ := j.right
  have hc : t c + t c = 1 := by
    have eq := (s.top (j.sub ha)).2
    rw [← cd,aff_add_sub,h.zero (j.sub ha),sub_zero] at eq
    exact eq
  have ne (x) (hx : x ∈ H) : x ≠ c := by
    rintro rfl
    rw [h.zero hx] at hc
    norm_num at hc
  refine .free (A := Double A c) (B := Double B c) (c := c)
    ⟨⟨a,Or.inl ha,ne _ (j.sub ha)⟩,⟨b,Or.inl hb,ne _ (j.symm.sub hb)⟩,
      Double.symm _ _,Double.symm _ _,?_,?_⟩
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    have z : recoverHom t c x = 0 := Submodule.disjoint_def.mp j.disjoint _
      (Double.dirs c hc (fun _ hu => h.zero (j.sub hu)) hx)
      (Double.dirs c hc (fun _ hu => h.zero (j.symm.sub hu)) hy)
    have e : (-2:ℝ) * t.linear x = 0 := congrArg Prod.snd z
    have e' : x + ((-2:ℝ) * t.linear x) • c = 0 := congrArg Prod.fst z
    rwa [e,zero_smul,add_zero] at e'
  refine h.union.trans ?_
  rw [s.2,j.eq,image_union,Double,Double,cd]
  exact Set.union_union_union_comm _ _ _ _

variable [FiniteDimensional ℝ E] in
theorem Twist.split (s : Twist V H R t d) (h : Facet V H t) (j : Joins H A B) :
    Split V := by
  by_contra ns
  have eq : R = H := Set.Subset.antisymm s.1
    (j.eq.symm ▸ Set.union_subset (s.covers h j ns) (s.covers h j.symm ns))
  subst R
  exact ns (s.full h j)

end Kalai.Classification
