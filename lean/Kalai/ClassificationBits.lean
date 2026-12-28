import Kalai.ClassificationPatch

/-! # Recovering a configuration from all its binary coordinates -/

noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

/-- Evaluation of affine functions is linear in the coefficients. -/
def ev (x : E) : Aff E →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem finite_max {S : Set E} (hf : S.Finite) (hne : S.Nonempty) (u : E → ℝ) :
    ∃ x ∈ S, ∀ y ∈ S, u y ≤ u x := by
  obtain ⟨x,hx,hh⟩ := hf.toFinset.exists_max_image u (hf.toFinset_nonempty.mpr hne)
  exact ⟨x,hf.mem_toFinset.mp hx,fun y hy => hh y (hf.mem_toFinset.mpr hy)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem finite_min {S : Set E} (hf : S.Finite) (hne : S.Nonempty) (u : E → ℝ) :
    ∃ x ∈ S, ∀ y ∈ S, u x ≤ u y := by
  obtain ⟨x,hx,hh⟩ := hf.toFinset.exists_min_image u (hf.toFinset_nonempty.mpr hne)
  exact ⟨x,hf.mem_toFinset.mp hx,fun y hy => hh y (hf.mem_toFinset.mpr hy)⟩

def Interior (V : Set E) (f : Aff E) := {x ∈ V | ¬ Heights.Binary (f x)}

def BoundedOn (V : Set E) (f : Aff E) : Prop := ∀ x ∈ V, f x ∈ Icc (0:ℝ) 1

theorem Bits.bounded {f : Aff E} (h : Bits V f) : BoundedOn V f := fun _ hx => h.bound hx

private theorem improve (h : Config V) {f g : Aff E} (hf : BoundedOn V f)
    (hg : ∀ x ∈ V, Heights.Binary (f x) → g x = 0) (hne : ∃ x ∈ V, g x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ BoundedOn V (f + t • g) ∧ Interior V (f + t • g) ⊂ Interior V f := by
  let U := {x ∈ V | g x ≠ 0}
  have ne : U.Nonempty := by
    obtain ⟨x,hx,he⟩ := hne
    exact ⟨x,hx,he⟩
  let s (x) := if 0 < g x then (1 - f x) / g x else -f x / g x
  have pos (x) (hx : x ∈ U) : 0 < s x := by
    have n : ¬ Heights.Binary (f x) := fun he => hx.2 (hg x hx.1 he)
    have b := hf x hx.1
    unfold s
    split
    · next hpos => exact div_pos (sub_pos.mpr (b.2.lt_of_ne (fun e => n (Or.inr e)))) hpos
    next hn =>
      exact div_pos_of_neg_of_neg (neg_neg_of_pos (b.1.lt_of_ne (fun e => n (Or.inl e.symm))))
        ((le_of_not_gt hn).lt_of_ne hx.2)
  obtain ⟨a,ha,le⟩ := finite_min (h.finite.subset (sep_subset _ _)) ne s
  have eq (x) : (f + s a • g) x = f x + s a * g x := rfl
  have fix (x) (hx : x ∈ V) (hb : Heights.Binary (f x)) : (f + s a • g) x = f x := by
    rw [eq,hg _ hx hb,mul_zero,add_zero]
  have hit : Heights.Binary ((f + s a • g) a) := by
    rw [eq]
    unfold s
    split
    · right
      rw [div_mul_cancel₀ _ ha.2]
      ring
    left
    rw [div_mul_cancel₀ _ ha.2]
    ring
  refine ⟨s a,pos a ha,?_,fun x hx => ⟨hx.1,fun e =>
    hx.2 (by rw [fix x hx.1 e]; exact e)⟩,fun k => ?_⟩
  · intro x hx
    rw [eq]
    obtain ⟨lo,hi⟩ := hf x hx
    rcases lt_trichotomy (g x) 0 with hn|hz|hp
    · have ht := le x ⟨hx,hn.ne⟩
      rw [show s x = -f x / g x from ite_eq_right hn.not_gt] at ht
      have ht' := (le_div_iff_of_neg hn).mp ht
      exact ⟨by linarith only [ht'],by linarith only [hi,mul_neg_of_pos_of_neg (pos a ha) hn]⟩
    · rw [hz,mul_zero,add_zero];exact ⟨lo,hi⟩
    have ht := le x ⟨hx,hp.ne'⟩
    rw [show s x = (1-f x) / g x from ite_eq_left hp] at ht
    have ht' := (le_div_iff₀ hp).mp ht
    exact ⟨add_nonneg lo (mul_pos (pos a ha) hp).le,by linarith only [ht']⟩
  exact (k (show a ∈ Interior V f from ⟨ha.1,fun e => ha.2 (hg _ ha.1 e)⟩)).2 hit

variable [FiniteDimensional ℝ E]

private theorem direction (h : Config V) {f : Aff E} (hf : BoundedOn V f)
    (hn : ¬ Bits V f) :
    ∃ g : Aff E, (∀ x ∈ V, Heights.Binary (f x) → g x = 0) ∧ ∃ x ∈ V, g x ≠ 0 := by
  let := h.finite.fintype
  let p := fun x : V => x.val
  have eq : Heights.body p = hull V := by simp [Heights.body,p,hull]
  have hp : ∀ i, p i ∈ (Heights.body p).extremePoints ℝ := by
    rw [eq]; exact fun i => h.vertices _ i.property
  let S := Submodule.span ℝ ((fun x : E => (x,(1:ℝ))) '' {x ∈ V | Heights.Binary (f x)})
  have outside : ∃ x ∈ V, (x,(1:ℝ)) ∉ S := by
    by_contra! he
    have full : Heights.Full p ⊤ (Heights.homogeneous f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,_,rfl⟩
      have sub : S ≤ Submodule.span ℝ (Exposed.lift p '' Heights.Contacts p ⊤ (Heights.homogeneous f)) := by
        apply Submodule.span_mono
        rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
        refine ⟨⟨x,hx⟩,⟨Set.mem_univ _,?_⟩,rfl⟩
        change Heights.Binary (Heights.homogeneous f (x,1))
        rwa [Heights.homogeneous_apply]
      exact sub (he _ i.property)
    have unit : Heights.OnUnit p ⊤ (Heights.homogeneous f) := by
      intro i _
      rw [Exposed.lift,Heights.homogeneous_apply]
      exact hf _ i.property
    apply hn
    intro x hx
    have bh := Heights.full_binary p hp (eq.symm ▸ h.sections) unit full
      (show (⟨x,hx⟩ : V) ∈ (⊤ : Heights.Cell p).val from Set.mem_univ _)
    rw [Exposed.lift,Heights.homogeneous_apply] at bh
    exact bh
  obtain ⟨x,hx,ho⟩ := outside
  obtain ⟨g,hg,hker⟩ := Submodule.exists_le_ker_of_notMem ho
  refine ⟨Heights.dehom g,fun y hy e => ?_,x,hx,?_⟩
  · rw [Heights.dehom_apply]
    exact hker (Submodule.subset_span (Set.mem_image_of_mem _
      (show y ∈ {z ∈ V | Heights.Binary (f z)} from ⟨hy,e⟩)))
  rwa [Heights.dehom_apply]

/-- Every bounded affine map can be replaced by a binary map without
increasing any one prescribed linear cost. -/
theorem Config.minimize (h : Config V) (u : Aff E →ₗ[ℝ] ℝ) (f : Aff E)
    (hf : BoundedOn V f) : ∃ g : Aff E, Bits V g ∧ u g ≤ u f := by
  by_cases hb : Bits V f
  · exact ⟨f,hb,le_rfl⟩
  obtain ⟨g,hg,x,hx,hn⟩ := direction h hf hb
  have oriented : ∃ l : Aff E, (∀ y ∈ V, Heights.Binary (f y) → l y = 0) ∧
      l x ≠ 0 ∧ u l ≤ 0 := by
    rcases le_total (u g) 0 with hh|hh
    · exact ⟨g,hg,hn,hh⟩
    exact ⟨-g,fun y hy he => by change -g y = 0; rw [hg y hy he,neg_zero],
      neg_ne_zero.mpr hn,by rw [map_neg];exact neg_nonpos.mpr hh⟩
  obtain ⟨l,hfrozen,hlx,hl⟩ := oriented
  obtain ⟨t,ht,hb',hs⟩ := improve h hf hfrozen ⟨x,hx,hlx⟩
  obtain ⟨w,hw,hle⟩ := h.minimize u _ hb'
  refine ⟨w,hw,hle.trans ?_⟩
  rw [map_add,map_smul,smul_eq_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hl)
termination_by (Interior V f).ncard
decreasing_by exact Set.ncard_lt_ncard hs (h.finite.subset (sep_subset _ _))

theorem Config.bits_separate (h : Config V) (he : x ≠ y) :
    ∃ f : Aff E, Bits V f ∧ f x < f y := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_point he
  obtain ⟨a,ha,lo⟩ := finite_min h.finite h.nonempty f
  obtain ⟨b,hb,hi⟩ := finite_max h.finite h.nonempty f
  let t := f b - f a + 1
  have ht : 0 < t := by unfold t; linarith only [lo _ hb]
  let g := t⁻¹ • (f.toLinearMap.toAffineMap - AffineMap.const ℝ E (f a))
  have eq (x) : g x = t⁻¹ * (f x - f a) := rfl
  have bd : BoundedOn V g := by
    intro v hv
    rw [eq]
    exact ⟨mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr (lo v hv)),
      (inv_mul_le_iff₀ ht).mpr (by unfold t;linarith only [hi v hv])⟩
  obtain ⟨l,hl,le⟩ := h.minimize (ev x - ev y) g bd
  have lt : g x < g y := by
    rw [eq,eq]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hf _) (inv_pos.mpr ht)
  change l x - l y ≤ g x - g y at le
  exact ⟨l,hl,by linarith only [lt,le]⟩

theorem Config.bits_ext (h : Config V) (he : ∀ f : Aff E, Bits V f → f x = f y) :
    x = y := by
  by_contra hn
  obtain ⟨f,hf,lt⟩ := h.bits_separate hn
  exact lt.ne (he _ hf)

theorem Config.bits_zero (h : Config V) (he : ∀ f : Aff E, Bits V f → f.linear x = 0) :
    x = 0 := by
  apply h.bits_ext
  intro f hf
  simpa only [add_zero,he f hf,zero_add] using aff_translate f x 0

theorem Config.hull_of_bits (h : Config V) (he : ∀ f : Aff E, Bits V f → 0 ≤ f x) :
    x ∈ hull V := by
  by_contra hn
  obtain ⟨f,s,hf,lo⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ V)
    (h.finite.isCompact_convexHull ℝ).isClosed hn
  obtain ⟨b,hb,hi⟩ := finite_max h.finite h.nonempty f
  let t := f b - s
  have ht : 0 < t := sub_pos.mpr (lo _ (sub_hull _ hb))
  let g := t⁻¹ • (f.toLinearMap.toAffineMap - AffineMap.const ℝ E s)
  have eq (x) : g x = t⁻¹ * (f x - s) := rfl
  have bd : BoundedOn V g := by
    intro v hv
    rw [eq]
    exact ⟨(mul_pos (inv_pos.mpr ht) (sub_pos.mpr (lo _ (sub_hull _ hv)))).le,
      (inv_mul_le_iff₀ ht).mpr (by unfold t;linarith only [hi v hv])⟩
  obtain ⟨l,hl,le⟩ := h.minimize (ev x) g bd
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr ht) (sub_neg.mpr hf)).not_ge ((he _ hl).trans le)

theorem Config.mem_of_bits (h : Config V)
    (he : ∀ f : Aff E, Bits V f → Heights.Binary (f x)) : x ∈ V := by
  have hx := h.hull_of_bits (x := x) (fun f hf => (Heights.binary_unit (he f hf)).1)
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  refine ⟨hx,?_⟩
  rintro y hy z hz ⟨a,b,ha,hb,hab,e⟩
  apply h.bits_ext
  intro f hf
  have value : f x = a * f y + b * f z := by
    have lin (x) : f x = f.linear x + f 0 := by simpa only [add_zero] using aff_translate f x 0
    rw [← e,lin,lin y,lin z,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith only [congrArg (fun t : ℝ => t * f 0) hab]
  obtain ⟨ly,uy⟩ := hf.on_hull hy
  obtain ⟨lz,uz⟩ := hf.on_hull hz
  apply mul_left_cancel₀ ha.ne'
  rcases he f hf with v|v
  · rw [v,mul_zero]
    linarith only [mul_nonneg ha.le ly,mul_nonneg hb.le lz,value,v]
  rw [v,mul_one]
  linarith only [mul_le_mul_of_nonneg_left uy ha.le,mul_le_mul_of_nonneg_left uz hb.le,
    value,v,hab]

end Kalai.Classification
