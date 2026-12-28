import Kalai.ClassificationGrid

/-! # Homogeneous blocks and their mass coordinates -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

open Submodule
variable {H K L : Set E} {t m f : Aff E}

theorem Joins.indep (h : Joins H A B) : Disjoint (directions A) (directions B) := by
  apply disjoint_def.mpr
  intro w ha hb
  exact congrArg Prod.fst (disjoint_def.mp h.disjoint _ (dir_hom ha) (dir_hom hb))

theorem Joins.reassoc (h : Joins H A B) (k : Joins A K L) : Joins H K (L ∪ B) := by
  refine ⟨k.left,k.right.mono subset_union_left,?_,h.eq.trans (by rw [k.eq,Set.union_assoc])⟩
  rw [hom_union]
  apply disjoint_def.mpr
  intro z hz hu
  obtain ⟨l,hl,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
  have ma : b ∈ homSpace A := by
    have e := (homSpace A).sub_mem (hom_mono k.sub hz) (hom_mono k.symm.sub hl)
    simpa using e
  rw [disjoint_def.mp h.disjoint _ ma hb,add_zero] at hz ⊢
  exact disjoint_def.mp k.disjoint _ hz hl

theorem Facet.inactive (h : Facet V H t) (j : Joins H A B)
    (dir : directions (Far V t) ≤ directions A) : Split V := by
  refine .join (A := A ∪ Far V t) (B := B)
    ⟨j.left.mono subset_union_left,j.right,?_,?_⟩
  · rw [hom_union]
    apply disjoint_def.mpr
    intro w hw hb
    obtain ⟨a,ha,b,hb',rfl⟩ := Submodule.mem_sup.mp hw
    have ann : homSpace H ≤ LinearMap.ker (Heights.homogeneous t) :=
      hom_zero_aff (fun _ hx => h.zero hx)
    have eb : Heights.homogeneous t (a+b) = 0 := ann (hom_mono j.symm.sub hb)
    have ea : Heights.homogeneous t a = 0 := ann (hom_mono j.sub ha)
    rw [map_add,ea,zero_add] at eb
    have est : homSpace (Far V t) ≤
        LinearMap.ker (LinearMap.snd ℝ E ℝ - Heights.homogeneous t) := by
      apply hom_zero
      intro x hx
      rw [LinearMap.sub_apply,Heights.homogeneous_apply,hx.2]
      exact sub_self _
    have zero : b.2 - Heights.homogeneous t b = 0 := est hb'
    rw [eb,sub_zero] at zero
    have mem : b ∈ homSpace A := by
      have e : (b.1,(0:ℝ)) = b := Prod.ext rfl zero.symm
      have m : (b.1,(0:ℝ)) ∈ homSpace (Far V t) := e.symm ▸ hb'
      exact e ▸ dir_hom (dir (hom_dir_zero m))
    exact disjoint_def.mp j.disjoint _ ((homSpace A).add_mem ha mem) hb
  refine h.union.trans ?_
  rw [j.eq]
  exact Set.union_right_comm _ _ _

/-- The affine coordinate indicating the first block in a join. -/
structure Mass (H A B : Set E) (m : Aff E) : Prop where
  join : Joins H A B
  one : ∀ x ∈ A, m x = 1
  zero : ∀ x ∈ B, m x = 0

theorem Mass.symm (h : Mass H A B m) : Mass H B A (complBit m) :=
  ⟨h.join.symm,fun _ hx => by rw [complBit_apply,h.zero _ hx,sub_zero],
    fun _ hx => by rw [complBit_apply,h.one _ hx,sub_self]⟩

theorem Mass.bits (h : Mass H A B m) : Bits H m := by
  rw [h.join.eq]
  exact fun _ hx => hx.elim (fun ha => Or.inr (h.one _ ha)) (fun hb => Or.inl (h.zero _ hb))

theorem Mass.cut (h : Mass H A B m) (hx : x ∈ H) : x ∈ B ↔ m x = 0 := by
  refine ⟨h.zero x,fun he => ?_⟩
  rw [h.join.eq] at hx
  exact hx.resolve_left (fun ha => one_ne_zero ((h.one _ ha).symm.trans he))

theorem Mass.dir (h : Mass H A B m) (hu : x ∈ directions H) (he : m.linear x = 0) :
    x ∈ directions A ⊔ directions B := by
  have u := dir_hom hu
  rw [h.join.eq,hom_union] at u
  obtain ⟨⟨a,r⟩,ha,⟨b,s⟩,hb,eq⟩ := Submodule.mem_sup.mp u
  have ea : (LinearMap.snd ℝ E ℝ - Heights.homogeneous m) (a,r) = 0 := by
    apply LinearMap.mem_ker.mp
    refine hom_zero (A := A) (fun y hy => ?_) ha
    rw [LinearMap.sub_apply,Heights.homogeneous_apply,h.one _ hy]
    exact sub_self _
  have eb : Heights.homogeneous m (b,s) = 0 := hom_zero_aff h.zero hb
  have e := congrArg (Heights.homogeneous m) eq
  rw [map_add,eb,add_zero] at e
  rw [LinearMap.sub_apply,e] at ea
  change r - (m.linear x + m 0 * 0) = 0 at ea
  rw [he,mul_zero,zero_add,sub_zero] at ea
  have es : r+s = 0 := congrArg Prod.snd eq
  rw [ea,zero_add] at es
  subst r s
  exact Submodule.mem_sup.mpr ⟨a,hom_dir_zero ha,b,hom_dir_zero hb,congrArg Prod.fst eq⟩

variable [FiniteDimensional ℝ E]

theorem Mass.zero_hull (h : Mass H A B m) (hx : x ∈ hull H) (e : m x = 0) : x ∈ hull B := by
  rw [h.join.symm.patch.hull_eq (f := m) (fun _ hy => ⟨(h.bits.bound hy).1,h.cut hy⟩)]
  exact ⟨hx,e⟩

theorem Mass.one_hull (h : Mass H A B m) (hx : x ∈ hull H) (e : m x = 1) : x ∈ hull A :=
  h.symm.zero_hull hx (by rw [complBit_apply,e,sub_self])

theorem Facet.extend_blocks (h : Facet V H t) (j : Joins H A B)
    {f g : Aff E} (hf : Bits A f) (hg : Bits B g) :
    ∃ u : Aff E, Bits V u ∧ EqOn u f A ∧ EqOn u g B := by
  obtain ⟨p,ha,hb⟩ := j.glue f g
  have hp : Bits H p := by
    rw [j.eq]
    rintro x (hx|hx)
    · rw [ha hx];exact hf x hx
    rw [hb hx];exact hg x hx
  obtain ⟨u,e,hu⟩ := h.cfg.extend h.patch hp
  exact ⟨u,hu,(e.mono j.sub).trans ha,(e.mono j.symm.sub).trans hb⟩

theorem Facet.extend_left (h : Facet V H t) (j : Joins H A B)
    (hf : Bits A f) :
    ∃ u : Aff E, Bits V u ∧ EqOn u f A ∧ ∀ x ∈ B, u x = 0 :=
  h.extend_blocks j hf (g := 0) (fun _ _ => Or.inl rfl)

theorem Facet.mass (h : Facet V H t) (j : Joins H A B) :
    ∃ m : Aff E, Mass H A B m ∧ Bits V m := by
  obtain ⟨u,hu,ha,hb⟩ := h.extend_left j (f := AffineMap.const ℝ E 1)
    (fun _ _ => Or.inr rfl)
  exact ⟨u,⟨j,fun _ hx => ha hx,hb⟩,hu⟩

end Kalai.Classification
