import Kalai.ClassificationCross

/-! # Splitting off a factor by matching binary coordinates -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {f t : Aff E}

def Varies (A : Set E) (f : Aff E) : Prop := ∃ a ∈ A, ∃ b ∈ A, f a ≠ f b

theorem Varies.mono (h : Varies A f) (s : A ⊆ B) : Varies B f := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨a,s ha,b,s hb,he⟩

theorem Varies.compl (h : Varies A f) : Varies A (complBit f) := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨a,ha,b,hb,fun h => he (sub_right_inj.mp h)⟩

theorem Varies.both (h : Varies A f) (hf : Bits A f) :
    (∃ x ∈ A, f x = 0) ∧ (∃ x ∈ A, f x = 1) := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  rcases hf a ha with u|u <;> rcases hf b hb with v|v
  · exact (he (u.trans v.symm)).elim
  · exact ⟨⟨a,ha,u⟩,⟨b,hb,v⟩⟩
  · exact ⟨⟨b,hb,v⟩,⟨a,ha,u⟩⟩
  exact (he (u.trans v.symm)).elim

theorem same_of_not_varies (h : ¬ Varies A f) (hx : x ∈ A) (hy : y ∈ A) : f x = f y :=
  by_contra fun he => h ⟨x,hx,y,hy,he⟩

theorem zero_of_not_varies (h : ¬ Varies A f) (hx : x ∈ directions A) : f.linear x = 0 :=
  dir_zero (fun _ ha _ hb => same_of_not_varies h ha hb) hx

theorem binary_diff {a b c d : ℝ} (ha : Heights.Binary a) (hb : Heights.Binary b)
    (hc : Heights.Binary c) (hd : Heights.Binary d) (hne : a ≠ b)
    (he : a - b = c - d) : a = c ∧ b = d := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num at *

theorem bits_of_shift {g : Aff E} (hf : Bits A f) (hg : Bits A g) (hv : Varies A f)
    (he : ∀ x ∈ A, ∀ y ∈ A, f x - f y = g x - g y) : EqOn f g A := by
  obtain ⟨a,ha,b,hb,hne⟩ := hv
  have hu := (binary_diff (hf _ ha) (hf _ hb) (hg _ ha) (hg _ hb) hne (he _ ha _ hb)).1
  intro x hx
  have e := he _ ha _ hx
  rw [hu] at e
  exact sub_right_inj.mp e

theorem Facet.far_proper (h : Facet V A t) : Far V t ⊂ V := by
  obtain ⟨a,ha⟩ := h.ne
  exact ⟨sep_subset _ _,fun hu => h.not_mem (hu (h.sub ha)) ha⟩

theorem Facet.pyramid (h : Facet V A t) (h0 : ¬ (Far V t).Nontrivial) : Split V := by
  refine .join (B := Far V t) (A := A) ⟨h.ne,h.far,?_,h.union⟩
  obtain ⟨a,ha⟩ := h.far
  rw [(Set.not_nontrivial_iff.mp h0).eq_singleton_of_mem ha]
  apply Submodule.disjoint_def.mpr
  intro u hu hv
  rw [homSpace,Set.image_singleton] at hv
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have eq : Heights.homogeneous t (r • (a,(1:ℝ))) = 0 :=
    hom_zero_aff (fun _ hx => h.zero hx) hu
  rw [map_smul,Heights.homogeneous_apply,ha.2,smul_eq_mul,mul_one] at eq
  rw [eq,zero_smul]

variable [FiniteDimensional ℝ E]

/-- If each vertex matches some point of a proper slice on every coordinate
varying on that slice, then the slice is a Cartesian factor. -/
theorem Config.factor (h : Config V) (hp : A ⊂ V) (hn : A.Nontrivial)
    (hm : ∀ x ∈ V, ∃ a ∈ A, ∀ f : Aff E, Bits V f → Varies A f → f x = f a) :
    Split V := by
  obtain ⟨o,ho⟩ := hn.nonempty
  let B := {b ∈ V | ∀ f : Aff E, Bits V f → Varies A f → f b = f o}
  have ob : o ∈ B := ⟨hp.1 ho,fun _ _ _ => rfl⟩
  have parts (x) (hx : x ∈ V) : ∃ a ∈ A, ∃ b ∈ B, x = a+b-o := by
    obtain ⟨a,ha,he⟩ := hm x hx
    have b : x + o - a ∈ V := by
      apply h.mem_of_bits
      intro f hf
      rw [aff_add_sub]
      by_cases hv : Varies A f
      · rw [he f hf hv,add_sub_cancel_left]
        exact hf _ (hp.1 ho)
      rw [same_of_not_varies hv ho ha,add_sub_cancel_right]
      exact hf x hx
    refine ⟨a,ha,x+o-a,⟨b,?_⟩,by abel⟩
    intro f hf hv
    rw [aff_add_sub,he f hf hv,add_sub_cancel_left]
  refine .grid (A := A) (B := B) (o := o)
    ⟨ho,ob,hn.exists_ne o,?_,?_,Set.Subset.antisymm (fun _ hx => parts _ hx) ?_⟩
  · obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset hp
    obtain ⟨a,ha,b,hb,e⟩ := parts x hx
    exact ⟨b,hb,fun he => hx' (by rwa [e,he,add_sub_cancel_right])⟩
  · apply Submodule.disjoint_def.mpr
    intro u hu hv
    apply h.bits_zero
    intro f hf
    by_cases he : Varies A f
    · exact dir_const (A := B) (f := f) (r := f o) (fun _ hb => hb.2 f hf he) hv
    exact zero_of_not_varies he hu
  rintro x ⟨a,ha,b,hb,rfl⟩
  apply h.mem_of_bits
  intro f hf
  rw [aff_add_sub]
  by_cases he : Varies A f
  · rw [hb.2 f hf he,add_sub_cancel_right]
    exact hf _ (hp.1 ha)
  rw [same_of_not_varies he ha ho,add_sub_cancel_left]
  exact hf b hb.1

theorem Facet.match_far (h : Facet V A t)
    (hm : ∀ x ∈ A, ∃ a ∈ Far V t, ∀ f : Aff E, Bits V f → Varies (Far V t) f → f x = f a) :
    Split V := by
  by_cases hn : (Far V t).Nontrivial
  · apply h.cfg.factor h.far_proper hn
    intro v hv
    rcases h.cases hv with ha|ha
    · exact hm _ ha
    exact ⟨v,ha,fun _ _ _ => rfl⟩
  exact h.pyramid hn

theorem Facet.prism (h : Facet V A t) (d : E)
    (he : Far V t = (fun a => a + d) '' A) : Split V := by
  apply h.match_far
  intro x hx
  refine ⟨x+d,by rw [he];exact mem_image_of_mem _ hx,?_⟩
  intro f hf hv
  obtain ⟨y,hy,z,hz,ne⟩ := hv
  have h1 := hf _ hy.1
  have h2 := hf _ hz.1
  rw [he] at hy hz
  obtain ⟨a,ha,rfl⟩ := hy
  obtain ⟨b,hb,rfl⟩ := hz
  have eq : f (a+d) - f (b+d) = f a - f b := by
    rw [← aff_sub,add_sub_add_right_eq_sub,aff_sub]
  have q := (binary_diff h1 h2 (hf _ (h.sub ha)) (hf _ (h.sub hb)) ne eq).1
  have e : f (x+d) - f (a+d) = f x - f a := by
    rw [← aff_sub,add_sub_add_right_eq_sub,aff_sub]
  linarith only [q,e]

end Kalai.Classification
