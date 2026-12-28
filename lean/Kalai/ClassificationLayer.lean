import Kalai.ClassificationFree

/-! # Two-level facets, parallel widths and existence of detecting slacks -/

noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

open Submodule

def Far (V : Set E) (f : Aff E) := {x ∈ V | f x = 1}

structure Facet (V A : Set E) (f : Aff E) : Prop where
  cfg : Config V
  ne : A.Nonempty
  bits : Bits V f
  sub : A ⊆ V
  cut : ∀ x ∈ V, x ∈ A ↔ f x = 0
  far : (Far V f).Nonempty
  dir : ∀ u ∈ directions V, f.linear u = 0 → u ∈ directions A

variable {f g : Aff E}

theorem Facet.zero (h : Facet V A f) (hx : x ∈ A) : f x = 0 :=
  (h.cut x (h.sub hx)).mp hx

theorem Facet.patch (h : Facet V A f) : Patch V A :=
  ⟨h.sub,f,fun x hx => ⟨(h.bits.bound hx).1,h.cut x hx⟩⟩

theorem Facet.far_patch (h : Facet V A f) : Patch V (Far V f) := by
  refine ⟨sep_subset _ _,complBit f,fun x hx => ⟨(h.bits.compl.bound hx).1,?_⟩⟩
  change (x ∈ V ∧ f x = 1) ↔ 1 - f x = 0
  rw [and_iff_right hx,sub_eq_zero,eq_comm]

theorem Facet.cases (h : Facet V A f) (hx : x ∈ V) : x ∈ A ∨ x ∈ Far V f :=
  (h.bits x hx).imp ((h.cut x hx).mpr) (fun e => ⟨hx,e⟩)

theorem Facet.not_mem (h : Facet V A f) (hx : x ∈ Far V f) : x ∉ A :=
  fun a => one_ne_zero (hx.2.symm.trans (h.zero a))

theorem Facet.proper (h : Facet V A f) : A ⊂ V := by
  obtain ⟨a,ha⟩ := h.far
  exact ⟨h.sub,fun e => h.not_mem ha (e ha.1)⟩

theorem Facet.union (h : Facet V A f) : V = A ∪ Far V f :=
  Set.Subset.antisymm (fun _ hx => h.cases hx) (union_subset h.sub (sep_subset _ _))

theorem Facet.ker (h : Facet V A f) : directions A ≤ LinearMap.ker f.linear :=
  dir_const (fun _ hx => h.zero hx)

theorem Facet.hom (h : Facet V A f) {u : E × ℝ} (hu : u ∈ homSpace V)
    (hk : Heights.homogeneous f u = 0) : u ∈ homSpace A := by
  obtain ⟨a,ha⟩ := h.ne
  obtain ⟨w,r⟩ := u
  have mem := hom_dir (h.sub ha) hu
  have zero : f.linear (w-r • a) = 0 := by
    change f.linear w + f 0 * r = 0 at hk
    have e := h.zero ha
    have a0 : f a = f.linear a + f 0 := by simpa using aff_translate f a 0
    rw [map_sub,map_smul,smul_eq_mul]
    linarith only [hk,congrArg (fun t : ℝ => r * t) (a0.symm.trans e)]
  have m := dir_hom (h.dir _ mem zero)
  have hm := (homSpace A).add_mem m ((homSpace A).smul_mem r (hom_mem ha))
  simpa using hm

theorem Facet.parallel (h : Facet V A f) (hx : x ∈ Far V f) (hy : y ∈ Far V f) :
    x - y ∈ directions A :=
  h.dir _ (dir_mem hx.1 hy.1) (by rw [aff_sub,hx.2,hy.2,sub_self])

theorem Facet.shift (h : Facet V A f) {r s : Aff E} (he : EqOn r s A)
    (hx : x ∈ Far V f) (hy : y ∈ Far V f) : r x - r y = s x - s y := by
  have hv : directions A ≤ LinearMap.ker (r-s).linear :=
    dir_const (r := 0) (fun x hx => sub_eq_zero.mpr (he hx))
  have e : (r-s).linear (x-y) = 0 := hv (h.parallel hx hy)
  rw [aff_sub] at e
  change r x - s x - (r y - s y) = 0 at e
  linarith only [e]

variable [FiniteDimensional ℝ E]

theorem Facet.bottom (h : Facet V A f) : Config A := h.cfg.patch h.patch h.ne

theorem Facet.top (h : Facet V A f) : Config (Far V f) := h.cfg.patch h.far_patch h.far

theorem Facet.width (h : Facet V A f) (hx : x ∈ V) (hy : y ∈ V) (e : f x = f y) :
    ∃ a ∈ hull A, ∃ b ∈ hull A, x-y = a-b := by
  have ma : x-y ∈ directions A := h.dir _ (dir_mem hx hy) (by rw [aff_sub,e,sub_self])
  have hk := h.cfg.sections _ h.patch.exposed (h.ne.mono (sub_hull A))
  have w : x-y ∈ hull A - hull A := by
    rw [← hk]
    exact ⟨Set.mem_sub.mpr ⟨x,sub_hull V hx,y,sub_hull V hy,rfl⟩,
      dir_mono (sub_hull A) ma⟩
  obtain ⟨a,ha,b,hb,he⟩ := Set.mem_sub.mp w
  exact ⟨a,ha,b,hb,he.symm⟩

open Exposed

private theorem of_index_facet (h : Config V) {x : E} (hx : x ∈ V)
    {U : Heights.Cell (fun t : V => t.val)} (hux : (⟨x,hx⟩ : V) ∈ U.val)
    (hlt : U < ⊤)
    (hr : rank (lift (fun t : V => t.val)) ⊤ = rank (lift (fun t : V => t.val)) U + 1) :
    ∃ A : Set E, ∃ f : Aff E, Facet V A f ∧ x ∈ A ∧
      homSpace A = space (lift (fun t : V => t.val)) U := by
  let := h.finite.fintype
  let p := fun t : V => t.val
  have eq : Heights.body p = hull V := by simp [Heights.body,p,hull]
  have hp : ∀ i, p i ∈ (Heights.body p).extremePoints ℝ := by
    rw [eq]; exact fun i => h.vertices _ i.property
  let c : Heights.Form E := LinearMap.snd ℝ E ℝ
  have unit : Heights.OnUnit p U c := fun _ _ => ⟨zero_le_one,le_rfl⟩
  obtain ⟨g,hg,he,i,hi,ho,hz⟩ :=
    Heights.extend_step p (eq.symm ▸ h.sections) hlt hr ⟨_,hux⟩ c unit
  let q := c - g
  have qa (i) (hi : i ∈ U.val) : q (lift p i) = 0 := sub_eq_zero.mpr (he _ hi).symm
  have qi : q (lift p i) = 1 := by
    change 1-g (lift p i) = 1
    rw [hz,sub_zero]
  have on : Heights.OnUnit p ⊤ q := fun j hj =>
    ⟨sub_nonneg.mpr (hg j hj).2,sub_le_self _ (hg j hj).1⟩
  have full : Heights.Full p ⊤ q := by
    apply Heights.whole p hlt.le hr _ _ hi ho
    · exact subset_span (mem_image_of_mem _ (show i ∈ Heights.Contacts p ⊤ q from ⟨hi,Or.inr qi⟩))
    exact span_mono (image_mono (fun j hj => ⟨hlt.le hj,Or.inl (qa _ hj)⟩))
  have ch (j) : j ∈ U.val ↔ q (lift p j) = 0 := by
    refine ⟨qa j,fun heq => ?_⟩
    by_contra hn
    have k := Heights.whole p hlt.le hr _ (Heights.vanish p qa)
      (show j ∈ (⊤ : Heights.Cell p).val from Set.mem_univ j) hn heq
    exact one_ne_zero (qi.symm.trans (LinearMap.mem_ker.mp (k (mem_space _ hi))))
  let A := p '' U.val
  have inA {v} (hv : v ∈ V) : v ∈ A ↔ (⟨v,hv⟩ : V) ∈ U.val := by
    refine ⟨?_,fun hh => ⟨⟨v,hv⟩,hh,rfl⟩⟩
    rintro ⟨j,hj,rfl⟩
    exact hj
  have hA : homSpace A = space (lift p) U := by
    rw [homSpace,show A = p '' U.val from rfl,image_image]
    rfl
  have ht : homSpace V = space (lift p) ⊤ := by
    unfold space
    rw [top_val,image_univ]
    unfold homSpace
    congr 1
    ext v
    exact ⟨fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩,fun ⟨j,hj⟩ => ⟨j.val,j.property,hj⟩⟩
  have hv := (inA hx).mpr hux
  refine ⟨A,Heights.dehom q,⟨h,⟨x,hv⟩,?_,?_,?_,?_,?_⟩,hv,hA⟩
  · intro a ha
    rw [Heights.dehom_apply]
    exact Heights.full_binary p hp (eq.symm ▸ h.sections) on full
      (show (⟨a,ha⟩ : V) ∈ (⊤ : Heights.Cell p).val from Set.mem_univ _)
  · rintro _ ⟨j,_,rfl⟩
    exact j.property
  · intro a ha
    rw [Heights.dehom_apply,inA ha]
    exact ch ⟨a,ha⟩
  · exact ⟨i.val,i.property,(Heights.dehom_apply q i.val).trans qi⟩
  intro u hu hu'
  apply hom_dir_zero
  rw [hA,Heights.facet_space p hlt hr ch (Heights.vanish p qa)]
  refine ⟨ht ▸ dir_hom hu,?_⟩
  have e : q (u,0) = (Heights.dehom q).linear u := by
    have e := aff_sub (Heights.dehom q) u 0
    rw [sub_zero,Heights.dehom_apply,Heights.dehom_apply,← map_sub] at e
    simpa using e.symm
  exact LinearMap.mem_ker.mpr (e.trans hu')

/-- Given a nonzero direction, choose a facet through the given vertex
whose supporting hyperplane is not parallel to that direction. -/
theorem Config.detect (h : Config V) (hx : x ∈ V)
    (hy : y ∈ directions V) (hn : y ≠ 0) :
    ∃ A : Set E, ∃ f : Aff E, Facet V A f ∧ x ∈ A ∧ f.linear y ≠ 0 := by
  let := h.finite.fintype
  let p := fun t : V => t.val
  have eq : Heights.body p = hull V := by simp [Heights.body,p,hull]
  have hp : ∀ i, p i ∈ (Heights.body p).extremePoints ℝ := by
    rw [eq]; exact fun i => h.vertices _ i.property
  let i : V := ⟨x,hx⟩
  let D := Heights.vertexCell p hp i
  have hi : i ∈ D.val := (Heights.mem_vertexCell p hp i i).mpr rfl
  have ho : (y,(0:ℝ)) ∉ space (lift p) D := by
    have sub : space (lift p) D ≤ ℝ ∙ lift p i := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rw [show lift p j = lift p i from Prod.ext ((Heights.mem_vertexCell p hp i j).mp hj) rfl]
      exact mem_span_singleton_self _
    intro he
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (sub he)
    have hz : r * 1 = 0 := congrArg Prod.snd hr
    rw [mul_one] at hz
    rw [hz,zero_smul] at hr
    exact hn (congrArg Prod.fst hr.symm)
  have mem : (y,(0:ℝ)) ∈ space (lift p) ⊤ := by
    have le : homSpace V ≤ space (lift p) ⊤ := by
      apply span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      exact mem_space (lift p)
        (show (⟨a,ha⟩ : V) ∈ (⊤ : Heights.Cell p).val from Set.mem_univ _)
    exact le (dir_hom hy)
  have lt : D < ⊤ := lt_top_iff_ne_top.mpr (fun he => ho (he.symm ▸ mem))
  obtain ⟨U,hdu,hu,hr,hm⟩ := Heights.facet_avoiding p lt ho
  obtain ⟨A,f,k,ha,e⟩ := of_index_facet h hx (hdu hi) hu hr
  exact ⟨A,f,k,ha,fun he => hm (e ▸ dir_hom (k.dir _ hy he))⟩

theorem Config.facet (h : Config V) (hne : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) :
    ∃ A : Set E, ∃ f : Aff E, Facet V A f := by
  obtain ⟨x,hx,y,hy,he⟩ := hne
  obtain ⟨A,f,k,_⟩ := h.detect hx (dir_mem hx hy) (sub_ne_zero.mpr he)
  exact ⟨A,f,k⟩

end Kalai.Classification
