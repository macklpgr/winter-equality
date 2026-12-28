import Kalai.ClassificationBase

/-! # Vertex traces of exposed faces and inheritance of difference sections -/

noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

abbrev Aff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →ᵃ[ℝ] ℝ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem vertices_range (A : Set E) : range (fun x : A => x.val) = A := by
  ext x
  exact ⟨fun ⟨i,h⟩ => h ▸ i.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

theorem sub_hull (A : Set E) : A ⊆ hull A := subset_convexHull ℝ A

theorem aff_sub (f : Aff E) (a b : E) : f.linear (a - b) = f a - f b :=
  f.linear_apply_vsub _ _

theorem aff_translate (f : Aff E) (a b : E) : f (a + b) = f.linear a + f b :=
  f.map_vadd b a

theorem aff_add_sub (f : Aff E) (a b c : E) : f (a + b - c) = f a + f b - f c := by
  rw [show a + b - c = a - c + b by abel,aff_translate,aff_sub]
  ring

theorem aff_le_hull {f : Aff E} {t : ℝ} (h : ∀ a ∈ A, f a ≤ t) :
    ∀ a ∈ hull A, f a ≤ t := by
  have eq (a) : f a = f.linear a + f 0 := by simpa only [add_zero] using aff_translate f a 0
  have sub : hull A ⊆ {a | f.linear a ≤ t - f 0} := by
    apply convexHull_min _ (convex_halfSpace_le f.linear.isLinear _)
    intro a ha
    exact le_sub_iff_add_le.mpr ((eq a).ge.trans (h a ha))
  intro a ha
  rw [eq a]
  exact le_sub_iff_add_le.mp (sub ha)

theorem aff_ge_hull {f : Aff E} {t : ℝ} (h : ∀ a ∈ A, t ≤ f a) :
    ∀ a ∈ hull A, t ≤ f a := by
  intro a ha
  exact neg_le_neg_iff.mp (aff_le_hull (A := A) (f := -f) (t := -t)
    (fun b hb => neg_le_neg (h b hb)) a ha)

theorem aff_eq_hull {f : Aff E} {t : ℝ} (h : ∀ a ∈ A, f a = t) :
    ∀ a ∈ hull A, f a = t := fun a ha =>
  le_antisymm (aff_le_hull (fun b hb => (h b hb).le) a ha)
    (aff_ge_hull (fun b hb => (h b hb).ge) a ha)

theorem aff_agree_hull {f g : Aff E} (h : EqOn f g A) : EqOn f g (hull A) :=
  (AffineMap.eqOn_affineSpan h).mono (convexHull_subset_affineSpan A)

theorem Bits.bound {f : Aff E} (hf : Bits A f) {x} (hx : x ∈ A) : f x ∈ Icc (0:ℝ) 1 :=
  Heights.binary_unit (hf _ hx)

theorem Bits.on_hull {f : Aff E} (hf : Bits A f) {x} (hx : x ∈ hull A) :
    f x ∈ Icc (0:ℝ) 1 :=
  ⟨aff_ge_hull (fun _ h => (hf.bound h).1) _ hx,
    aff_le_hull (fun _ h => (hf.bound h).2) _ hx⟩

theorem Bits.mono {f : Aff E} (hf : Bits A f) (h : B ⊆ A) : Bits B f :=
  fun _ hx => hf _ (h hx)

def complBit (f : Aff E) : Aff E := AffineMap.const ℝ E (1:ℝ) - f

@[simp] theorem complBit_apply (f : Aff E) (x : E) : complBit f x = 1 - f x := rfl

theorem Bits.compl {f : Aff E} (hf : Bits A f) : Bits A (complBit f) := by
  intro a ha
  rcases hf a ha with h|h <;> simp [Heights.Binary,h]

theorem Cut (V : Set E) (f : Aff E) (hn : ∀ x ∈ V, 0 ≤ f x) :
    Patch V {x ∈ V | f x = 0} :=
  ⟨sep_subset _ _,f,fun _ hx => ⟨hn _ hx,and_iff_right hx⟩⟩

theorem Patch.refl (V : Set E) : Patch V V :=
  ⟨Set.Subset.rfl,0,fun _ h => ⟨le_rfl,iff_of_true h rfl⟩⟩

theorem Patch.inter (h : Patch V A) (k : Patch V B) : Patch V (A ∩ B) := by
  obtain ⟨f,hf⟩ := h.expose
  obtain ⟨g,hg⟩ := k.expose
  refine ⟨inter_subset_left.trans h.sub,f+g,fun x hx => ?_⟩
  obtain ⟨f₁,f₂⟩ := hf x hx
  obtain ⟨g₁,g₂⟩ := hg x hx
  refine ⟨add_nonneg f₁ g₁,?_⟩
  change (_ ∧ _) ↔ f x + g x = 0
  rw [f₂,g₂]
  constructor
  · rintro ⟨e₁,e₂⟩; rw [e₁,e₂,add_zero]
  intro e
  constructor <;> linarith only [e,f₁,g₁]

theorem recover {X : Set E} (h : IsExposed ℝ (hull V) X) : hull (X ∩ V) = X := by
  let p := fun x : V => x.val
  have hp : range p = V := vertices_range _
  have hx : IsExposed ℝ (convexHull ℝ (range p)) X := by rwa [hp]
  have := Hull.recover p hx.isExtreme (hx.convex (convex_convexHull _ _))
  rw [Set.image_preimage_eq_inter_range,hp] at this
  exact this

theorem patch_of_exposed {X : Set E} (h : IsExposed ℝ (hull V) X) :
    Patch V (X ∩ V) := by
  rcases X.eq_empty_or_nonempty with he|⟨a,ha⟩
  · subst X
    exact ⟨inter_subset_right,AffineMap.const ℝ E (1:ℝ),fun x _ => ⟨zero_le_one,by simp⟩⟩
  obtain ⟨g,hg⟩ := h ⟨a,ha⟩
  rw [hg] at ha
  refine ⟨inter_subset_right,AffineMap.const ℝ E (g a) - g.toLinearMap.toAffineMap,
    fun x hx => ⟨sub_nonneg.mpr (ha.2 x (sub_hull V hx)),?_⟩⟩
  change x ∈ X ∩ V ↔ g a - g x = 0
  rw [hg,mem_inter_iff,and_iff_left hx,sub_eq_zero]
  exact ⟨fun h => (ha.2 _ h.1).antisymm (h.2 _ ha.1) |>.symm,
    fun e => ⟨sub_hull V hx,fun y hy => (ha.2 _ hy).trans_eq e⟩⟩

variable [FiniteDimensional ℝ E]

theorem cut_exposed {f : Aff E} (hf : ∀ x ∈ V, 0 ≤ f x) :
    IsExposed ℝ (hull V) {x ∈ hull V | f x = 0} := by
  rintro ⟨a,ha,hz⟩
  refine ⟨-f.linear.toContinuousLinearMap,?_⟩
  have eq (x) : f x = f.linear x + f 0 := by simpa only [add_zero] using aff_translate f x 0
  ext x
  have pos := aff_ge_hull hf
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨hx,fun y hy => ?_⟩
    change -f.linear y ≤ -f.linear x
    linarith only [eq x,eq y,pos _ hy,he]
  rintro ⟨hx,hx'⟩
  have maxx : -f.linear a ≤ -f.linear x := hx' a ha
  exact ⟨hx,by linarith only [eq x,eq a,maxx,hz,pos _ hx]⟩

theorem Patch.hull_eq (h : Patch V A) {f : Aff E}
    (hf : ∀ x ∈ V, 0 ≤ f x ∧ (x ∈ A ↔ f x = 0)) :
    hull A = {x ∈ hull V | f x = 0} := by
  let X := {x ∈ hull V | f x = 0}
  have ex : IsExposed ℝ (hull V) X := cut_exposed (fun x hx => (hf x hx).1)
  have ea : X ∩ V = A := by
    ext x
    exact ⟨fun e => (hf x e.2).2.mpr e.1.2, fun e =>
      ⟨⟨sub_hull _ (h.sub e),(hf x (h.sub e)).2.mp e⟩,h.sub e⟩⟩
  exact ea ▸ recover ex

theorem Patch.exposed (h : Patch V A) : IsExposed ℝ (hull V) (hull A) := by
  obtain ⟨f,hf⟩ := h.expose
  rw [h.hull_eq hf]
  exact cut_exposed (fun x hx => (hf x hx).1)

omit [FiniteDimensional ℝ E] in
theorem Config.hull_inter (h : Config V) (s : A ⊆ V) : hull A ∩ V = A := by
  ext x
  refine ⟨fun hx => extremePoints_convexHull_subset (𝕜 := ℝ) ?_,fun hx => ⟨sub_hull A hx,s hx⟩⟩
  exact isExtreme_singleton.mp ((isExtreme_singleton.mpr (h.vertices x hx.2)).mono
    (convexHull_mono s) (singleton_subset_iff.mpr hx.1))

omit [FiniteDimensional ℝ E] in
theorem Config.patch_of_hull (h : Config V) (s : A ⊆ V) (ex : IsExposed ℝ (hull V) (hull A)) :
    Patch V A := by
  simpa only [h.hull_inter s] using patch_of_exposed ex

theorem Config.exposed_trans (h : Config V) (s : Patch V A)
    {X : Set E} (t : IsExposed ℝ (hull A) X) : IsExposed ℝ (hull V) X := by
  let := h.finite.fintype
  have hi : IsExtreme ℝ (hull V) X := s.exposed.isExtreme.trans t.isExtreme
  have he := Hull.isExposed_of_extreme (fun x : V => x.val) (S := X)
    (by simpa [hull] using hi) (t.convex (convex_convexHull _ _))
  simpa [hull] using he

theorem Config.trans (h : Config V) (s : Patch V A) (t : Patch A B) :
    Patch V B := h.patch_of_hull (t.sub.trans s.sub) (h.exposed_trans s t.exposed)

omit [FiniteDimensional ℝ E] in
theorem Config.subconfig (h : Config V) (s : A ⊆ V) (hne : A.Nonempty)
    (he : ∀ X : Set E, IsExposed ℝ (hull A) X → X ≠ hull A → IsExposed ℝ (hull V) X) :
    Config A := by
  refine ⟨h.finite.subset s,hne,fun x hx => ?_,fun X hX hn => ?_⟩
  · exact isExtreme_singleton.mp ((isExtreme_singleton.mpr (h.vertices x (s hx))).mono
      (convexHull_mono s) (singleton_subset_iff.mpr (sub_hull A hx)))
  apply Set.Subset.antisymm
  · by_cases ht : X = hull A
    · subst X
      exact inter_subset_left
    intro x hx
    rw [← h.sections X (he X hX ht) hn]
    exact ⟨Set.sub_subset_sub (convexHull_mono s) (convexHull_mono s) hx.1,hx.2⟩
  exact fun _ hx => ⟨Set.sub_subset_sub hX.subset hX.subset hx,Submodule.subset_span hx⟩

theorem Config.patch (h : Config V) (s : Patch V A) (hne : A.Nonempty) : Config A :=
  h.subconfig s.sub hne (fun _ t _ => h.exposed_trans s t)

theorem Config.vertex (h : Config V) (hx : x ∈ V) : Patch V {x} := by
  let := h.finite.fintype
  have hi : IsExtreme ℝ (hull V) {x} := isExtreme_singleton.mpr (h.vertices x hx)
  have he := Hull.isExposed_of_extreme (fun y : V => y.val) (S := {x})
    (by simpa [hull] using hi) (convex_singleton _)
  apply h.patch_of_hull (singleton_subset_iff.mpr hx)
  simpa [hull] using he

theorem Config.extend (h : Config V) (s : Patch V A) {f : Aff E} (hf : Bits A f) :
    ∃ g : Aff E, EqOn g f A ∧ Bits V g := by
  let := h.finite.fintype
  let p := fun x : V => x.val
  have eq : Heights.body p = hull V := by simp [Heights.body,p,hull]
  have hp : ∀ i, p i ∈ (Heights.body p).extremePoints ℝ := by
    rw [eq]; exact fun i => h.vertices _ i.property
  obtain ⟨g,he,hg⟩ := Heights.extend_binary p hp (eq.symm ▸ h.sections)
    (X := hull A) (by rw [eq];exact s.exposed) f (fun i hi => hf _
      (show p i ∈ A by rw [← h.hull_inter s.sub]; exact ⟨hi,i.property⟩))
  exact ⟨g,he.mono (sub_hull A),fun x hx => hg ⟨x,hx⟩⟩

end Kalai.Classification
