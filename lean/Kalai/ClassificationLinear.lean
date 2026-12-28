import Kalai.ClassificationBits

/-! # Linear tools for the intrinsic product and join coordinates -/

noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

open Submodule

theorem dir_mem (hx : x ∈ A) (hy : y ∈ A) : x - y ∈ directions A :=
  subset_span (Set.mem_sub.mpr ⟨x,hx,y,hy,rfl⟩)

theorem dir_mono (h : A ⊆ B) : directions A ≤ directions B :=
  span_mono (Set.sub_subset_sub h h)

theorem hom_mem (hx : x ∈ A) : (x,(1:ℝ)) ∈ homSpace A :=
  subset_span (Set.mem_image_of_mem _ hx)

theorem hom_mono (h : A ⊆ B) : homSpace A ≤ homSpace B :=
  span_mono (Set.image_mono h)

theorem hom_union (A B : Set E) : homSpace (A ∪ B) = homSpace A ⊔ homSpace B := by
  rw [homSpace,Set.image_union,span_union]; rfl

theorem hom_zero {f : Heights.Form E} (hf : ∀ x ∈ A, f (x,1) = 0) :
    homSpace A ≤ LinearMap.ker f := by
  apply span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact hf a ha

theorem hom_zero_aff {f : Aff E} (hf : ∀ x ∈ A, f x = 0) :
    homSpace A ≤ LinearMap.ker (Heights.homogeneous f) := by
  apply hom_zero
  intro x hx
  rw [Heights.homogeneous_apply,hf x hx]

theorem dir_zero {f : Aff E} (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    directions A ≤ LinearMap.ker f.linear := by
  apply span_le.mpr
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hz
  change f.linear (x-y) = 0
  rw [aff_sub,hf x hx y hy,sub_self]

theorem dir_const {f : Aff E} {r : ℝ} (hf : ∀ x ∈ A, f x = r) :
    directions A ≤ LinearMap.ker f.linear :=
  dir_zero (fun x hx y hy => (hf x hx).trans (hf y hy).symm)

theorem dir_hom (hx : x ∈ directions A) : (x,(0:ℝ)) ∈ homSpace A := by
  have l : directions A ≤ (homSpace A).comap (LinearMap.inl ℝ E ℝ) := by
    apply span_le.mpr
    intro u hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hu
    change (a - b,(0:ℝ)) ∈ homSpace A
    simpa using (homSpace A).sub_mem (hom_mem ha) (hom_mem hb)
  exact l hx

theorem hom_dir (hy : y ∈ A) {t : ℝ} (hx : (x,t) ∈ homSpace A) :
    x - t • y ∈ directions A := by
  let f := LinearMap.fst ℝ E ℝ - (LinearMap.snd ℝ E ℝ).smulRight y
  have le : homSpace A ≤ (directions A).comap f := by
    apply span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change u - (1:ℝ) • y ∈ directions A
    rw [one_smul]
    exact dir_mem hu hy
  exact le hx

theorem hom_dir_zero {x : E} (hx : (x,(0:ℝ)) ∈ homSpace A) : x ∈ directions A := by
  rcases A.eq_empty_or_nonempty with h|⟨a,ha⟩
  · subst A
    simp [homSpace] at hx
    simp [hx]
  simpa using hom_dir ha hx

theorem independent_projection {U W : Submodule ℝ E} (h : Disjoint U W) :
    ∃ p : E →ₗ[ℝ] E, (∀ x ∈ U, p x = x) ∧ ∀ x ∈ W, p x = 0 := by
  obtain ⟨Q,hq⟩ := Submodule.exists_isCompl (U ⊔ W)
  have hd : Disjoint U (W ⊔ Q) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨w,hw,q,hqq,rfl⟩ := Submodule.mem_sup.mp hx'
    have hq' : q ∈ U ⊔ W := by
      have s := (U ⊔ W).sub_mem ((le_sup_left : U ≤ U ⊔ W) hx)
        ((le_sup_right : W ≤ U ⊔ W) hw)
      simpa using s
    have eq := Submodule.disjoint_def.mp hq.disjoint _ hq' hqq
    rw [eq,add_zero] at hx ⊢
    exact Submodule.disjoint_def.mp h _ hx hw
  have hc : IsCompl U (W ⊔ Q) := ⟨hd,codisjoint_iff.mpr (by rw [← sup_assoc,hq.sup_eq_top])⟩
  refine ⟨U.projection _ hc,fun x hx => Submodule.projection_apply_left hc ⟨x,hx⟩,?_⟩
  exact fun x hx => Submodule.projection_apply_right hc ⟨x,(le_sup_left : W ≤ W ⊔ Q) hx⟩

theorem independent_forms {U W : Submodule ℝ E} (h : Disjoint U W)
    (f g : E →ₗ[ℝ] ℝ) : ∃ q : E →ₗ[ℝ] ℝ,
      (∀ x ∈ U, q x = f x) ∧ ∀ x ∈ W, q x = g x := by
  obtain ⟨p,hu,hw⟩ := independent_projection h
  refine ⟨g + (f-g).comp p,?_,?_⟩
  · intro x hx
    simp [hu x hx]
  intro x hx
  simp [hw x hx]

theorem Joins.glue (h : Joins V A B) (f g : Aff E) :
    ∃ q : Aff E, EqOn q f A ∧ EqOn q g B := by
  obtain ⟨l,ha,hb⟩ := independent_forms h.disjoint
    (Heights.homogeneous f) (Heights.homogeneous g)
  refine ⟨Heights.dehom l,fun x hx => ?_,fun x hx => ?_⟩
  · rw [Heights.dehom_apply,ha _ (hom_mem hx),Heights.homogeneous_apply]
  rw [Heights.dehom_apply,hb _ (hom_mem hx),Heights.homogeneous_apply]

theorem Joins.symm (h : Joins V A B) : Joins V B A :=
  ⟨h.right,h.left,h.disjoint.symm,h.eq.trans (union_comm _ _)⟩

theorem Joins.sub (h : Joins V A B) : A ⊆ V := h.eq.symm ▸ Set.subset_union_left

theorem Joins.not_right (h : Joins V A B) (hx : x ∈ A) : x ∉ B := by
  intro hb
  have e := Submodule.disjoint_def.mp h.disjoint _ (hom_mem hx) (hom_mem hb)
  exact one_ne_zero (congrArg Prod.snd e)

theorem Joins.proper (h : Joins V A B) : A ⊂ V := by
  obtain ⟨b,hb⟩ := h.right
  exact ⟨h.sub,fun e => h.not_right (e (h.symm.sub hb)) hb⟩

theorem Joins.patch (h : Joins V A B) : Patch V A := by
  obtain ⟨f,hf,hf'⟩ := h.glue 0 (AffineMap.const ℝ E 1)
  refine ⟨h.sub,f,fun x hx => ?_⟩
  rw [h.eq] at hx
  rcases hx with ha|hb
  · rw [show f x = 0 from hf ha]
    exact ⟨le_rfl,iff_of_true ha rfl⟩
  rw [show f x = 1 from hf' hb]
  exact ⟨zero_le_one,iff_of_false (h.symm.not_right hb) one_ne_zero⟩

theorem Grid.symm {o : E} (h : Grid V A B o) : Grid V B A o := by
  refine ⟨h.right,h.left,h.right_extra,h.left_extra,h.disjoint.symm,h.eq.trans ?_⟩
  ext x
  exact ⟨fun ⟨a,ha,b,hb,e⟩ => ⟨b,hb,a,ha,by rw [e,add_comm]⟩,
    fun ⟨b,hb,a,ha,e⟩ => ⟨a,ha,b,hb,by rw [e,add_comm]⟩⟩

theorem Grid.mem {o : E} (h : Grid V A B o) (ha : x ∈ A) (hb : y ∈ B) : x + y - o ∈ V :=
  h.eq.symm ▸ (show x + y - o ∈ {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b - o} from ⟨x,ha,y,hb,rfl⟩)

theorem Grid.sub {o : E} (h : Grid V A B o) : A ⊆ V := fun _ hx => by
  simpa using h.mem hx h.right

theorem Grid.proper {o : E} (h : Grid V A B o) : A ⊂ V := by
  obtain ⟨b,hb,hn⟩ := h.right_extra
  refine ⟨h.sub,fun e => hn (sub_eq_zero.mp ?_)⟩
  exact Submodule.disjoint_def.mp h.disjoint _ (dir_mem (e (h.symm.sub hb)) h.left)
    (dir_mem hb h.right)

theorem Grid.parts {o : E} (h : Grid V A B o) (hx : x ∈ V) :
    ∃ a ∈ A, ∃ b ∈ B, x = a + b - o := by rw [h.eq] at hx; exact hx

theorem Grid.glue {o : E} (h : Grid V A B o) (f g : Aff E) :
    ∃ l : Aff E, ∀ a ∈ A, ∀ b ∈ B, l (a+b-o) = f a + g b := by
  obtain ⟨p,ha,hb⟩ := independent_forms h.disjoint f.linear g.linear
  let l := p.toAffineMap + AffineMap.const ℝ E (f o + g o - p o)
  refine ⟨l,fun a h₁ b h₂ => ?_⟩
  have h₃ := ha _ (dir_mem h₁ h.left)
  have h₄ := hb _ (dir_mem h₂ h.right)
  rw [map_sub,aff_sub] at h₃ h₄
  change p (a+b-o) + (f o + g o - p o) = f a + g b
  rw [map_sub,map_add]
  linarith only [h₃,h₄]

variable [FiniteDimensional ℝ E]

theorem Grid.patch {o : E} (h : Grid V A B o) (c : Config V) : Patch V A := by
  obtain ⟨f,hf⟩ := (c.vertex (h.symm.sub h.right)).expose
  obtain ⟨l,hl⟩ := h.glue 0 f
  refine ⟨h.sub,l,fun x hx => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := h.parts hx
  rw [hl a ha b hb]
  change 0 ≤ 0 + f b ∧ (a + b - o ∈ A ↔ 0 + f b = 0)
  rw [zero_add]
  obtain ⟨hf₁,hf₂⟩ := hf b (h.symm.sub hb)
  refine ⟨hf₁,?_⟩
  rw [← hf₂,mem_singleton_iff]
  constructor
  · intro he
    have hz := Submodule.disjoint_def.mp h.disjoint _
      (show b-o ∈ directions A from by
        rw [show b-o = a+b-o-a by abel];exact dir_mem he ha)
      (dir_mem hb h.right)
    exact sub_eq_zero.mp hz
  rintro rfl
  simpa using ha

end Kalai.Classification
