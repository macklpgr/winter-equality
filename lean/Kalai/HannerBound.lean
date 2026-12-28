import Kalai.HannerBase

/-!
# Extending linear functionals from Hanner faces

On a proper face the exposing affine slack is nonzero at the center.
Hence adding a constant on that face is possible with a linear map.
For a product face one summand is first centered on its range. The
other receives the complementary shift. The two absolute bounds add.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Submodule
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B V S T : Set E} {f : E →ₗ[ℝ] ℝ} {r : ℝ}

/-- A linear row on the exposed generators has a linear extension
with the same bound in absolute value on all generators. -/
def ExtendsRows (V : Set E) : Prop :=
  ∀ S, Patch V S → ∀ (f : E →ₗ[ℝ] ℝ) (r : ℝ), 0 ≤ r → (∀ x ∈ S, |f x| ≤ r) →
    ∃ g : E →ₗ[ℝ] ℝ, EqOn g f S ∧ ∀ x ∈ V, |g x| ≤ r

theorem Patch.shift_row (h : Patch V S) (hv : HannerGen V)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) (hc : S = V → c = 0) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ x ∈ S, g x = f x + c := by
  by_cases he : S = V
  · exact ⟨f,fun _ _ => by rw [hc he,add_zero]⟩
  obtain ⟨a,ha⟩ := h.expose
  obtain ⟨y,hy,hs⟩ : ∃ y ∈ V, y ∉ S := by
    by_contra! hn
    exact he (h.sub.antisymm hn)
  have hp := (ha y hy).1.lt_of_ne (fun h0 => hs ((ha _ hy).2.mpr h0.symm))
  have hm := (ha (-y) (hv.symmetric _ hy)).1
  have az : 0 < a 0 := by
    have h0 := aff_add_sub a 0 0 y
    rw [zero_add,zero_sub] at h0
    linarith only [hp,hm,h0]
  refine ⟨f - (c/a 0) • a.linear,fun x hx => ?_⟩
  have ax : a.linear x = -a 0 := by
    have h0 := aff_sub a x 0
    rw [sub_zero,(ha x (h.sub hx)).2.mp hx,zero_sub] at h0
    exact h0
  change f x - c/a 0 * a.linear x = _
  rw [ax,mul_neg,div_mul_cancel₀ _ az.ne',sub_neg_eq_add]

theorem Patch.factor_add (h : Patch (A+B) V) (hne : V.Nonempty) :
    ∃ S T, Patch A S ∧ Patch B T ∧ S.Nonempty ∧ T.Nonempty ∧ V = S+T := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp (h.sub hx)
  obtain ⟨l,hl⟩ := h.expose
  have hab (u) (hu : u ∈ A) (v) (hv : v ∈ B) :=
    hl (u+v) (Set.mem_add.mpr ⟨u,hu,v,hv,rfl⟩)
  have h0 := (hab a ha b hb).2.mp hx
  let lA := l.comp (AffineMap.id ℝ E + AffineMap.const ℝ E b)
  let lB := l.comp (AffineMap.const ℝ E a + AffineMap.id ℝ E)
  let S := {u ∈ A | lA u = 0}
  let T := {v ∈ B | lB v = 0}
  have eq (u v : E) : l (u+v) = lA u + lB v := by
    have h1 := aff_add_sub l (u+b) (a+v) (a+b)
    rw [show u+b+(a+v)-(a+b)=u+v by abel,h0,sub_zero] at h1
    exact h1
  refine ⟨S,T,Cut A lA (fun u hu => (hab u hu b hb).1),
    Cut B lB (fun v hv => (hab a ha v hv).1),⟨a,ha,h0⟩,⟨b,hb,h0⟩,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp (h.sub hx)
    have hz := (hab _ hu _ hv).2.mp hx
    rw [eq] at hz
    have hA : 0 ≤ lA u := (hab _ hu b hb).1
    have hB : 0 ≤ lB v := (hab a ha _ hv).1
    exact Set.mem_add.mpr ⟨u,⟨hu,by linarith⟩,v,⟨hv,by linarith⟩,rfl⟩
  intro hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hx
  exact (hab _ hu.1 _ hv.1).2.mpr (by rw [eq,hu.2,hv.2,add_zero])

private theorem product_bound (ha : HannerGen A) (hb : HannerGen B)
    (ia : ExtendsRows A) (ib : ExtendsRows B) (hd : Disjoint (span ℝ A) (span ℝ B))
    (hs : Patch A S) (ht : Patch B T) (sn : S.Nonempty) (tn : T.Nonempty)
    (htp : T ≠ B) (hf : ∀ x ∈ S+T, |f x| ≤ r) :
    ∃ g : E →ₗ[ℝ] ℝ, EqOn g f (S+T) ∧ ∀ x ∈ A+B, |g x| ≤ r := by
  obtain ⟨x,hx,hlo⟩ := finite_min (ha.finite.subset hs.sub) sn f
  obtain ⟨y,hy,hhi⟩ := finite_max (ha.finite.subset hs.sub) sn f
  let m := (f x + f y)/2
  let w := (f y - f x)/2
  have hsum (a) (ha : a ∈ S) (b) (hb : b ∈ T) :
      -r ≤ f a + f b ∧ f a + f b ≤ r := by
    rw [← map_add,← abs_le]
    exact hf _ (Set.mem_add.mpr ⟨a,ha,b,hb,rfl⟩)
  have hm (e : S = A) : -m = 0 := by
    have lo := hlo (-y) (e.symm ▸ ha.symmetric _ (e ▸ hy))
    have hi := hhi (-x) (e.symm ▸ ha.symmetric _ (e ▸ hx))
    rw [map_neg] at lo hi
    unfold m
    linarith only [lo,hi]
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr (hlo _ hy)) (by norm_num)
  have hw' : 0 ≤ r-w := by
    obtain ⟨v,hv⟩ := tn
    unfold w
    linarith only [(hsum _ hx _ hv).1,(hsum _ hy _ hv).2]
  obtain ⟨a,ea⟩ := hs.shift_row ha f (-m) hm
  obtain ⟨b,eb⟩ := ht.shift_row hb f m (fun e => (htp e).elim)
  obtain ⟨p,hp,hp'⟩ := ia S hs a w hw (by
    intro t ht
    rw [ea _ ht,abs_le]
    unfold m w
    constructor <;> linarith only [hlo t ht,hhi t ht])
  obtain ⟨q,hq,hq'⟩ := ib T ht b (r-w) hw' (by
    intro t ht
    rw [eb _ ht,abs_le]
    unfold m w
    constructor <;> linarith only [(hsum _ hx _ ht).1,(hsum _ hy _ ht).2])
  obtain ⟨g,hg,hg'⟩ := independent_forms hd p q
  refine ⟨g,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hz
    rw [map_add,map_add,hg _ (subset_span (hs.sub hu)),hg' _ (subset_span (ht.sub hv)),
      hp hu,hq hv,ea _ hu,eb _ hv]
    ring
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hz
  rw [map_add,hg _ (subset_span hu),hg' _ (subset_span hv)]
  exact (abs_add_le _ _).trans ((add_le_add (hp' _ hu) (hq' _ hv)).trans_eq (by ring))

theorem HannerGen.extends_rows (h : HannerGen V) : ExtendsRows V := by
  induction h with
  | @segment x hx =>
    intro S hs f r hr hf
    rcases S.eq_empty_or_nonempty with h0|⟨y,hy⟩
    · subst S
      exact ⟨0,by simp,by simp [hr]⟩
    have hfx : |f x| ≤ r := by
      have he := hs.sub hy
      simp only [mem_insert_iff,mem_singleton_iff] at he
      rcases he with rfl|rfl
      · exact hf _ hy
      simpa using hf _ hy
    refine ⟨f,fun _ _ => rfl,fun y hy => ?_⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · exact hfx
    simpa using hfx
  | @prod A B ha hb hd ia ib =>
    intro V h f r hr hf
    rcases V.eq_empty_or_nonempty with h0|hne
    · subst V
      exact ⟨0,by simp,by simp [hr]⟩
    obtain ⟨S,T,hs,ht,sn,tn,rfl⟩ := h.factor_add hne
    by_cases tb : T = B
    · by_cases sa : S = A
      · subst S T
        exact ⟨f,fun _ _ => rfl,hf⟩
      rw [add_comm] at hf
      rw [add_comm S T,add_comm A B]
      exact product_bound hb ha ib ia hd.symm ht hs tn sn sa hf
    exact product_bound ha hb ia ib hd hs ht sn tn tb hf
  | @free A B _ _ hd ia ib =>
    intro S hs f r hr hf
    obtain ⟨l,hl⟩ := hs.expose
    have pa : Patch A (A ∩ S) := ⟨inter_subset_left,l,fun x hx =>
      ⟨(hl x (Or.inl hx)).1,(and_iff_right hx).trans (hl x (Or.inl hx)).2⟩⟩
    have pb : Patch B (B ∩ S) := ⟨inter_subset_left,l,fun x hx =>
      ⟨(hl x (Or.inr hx)).1,(and_iff_right hx).trans (hl x (Or.inr hx)).2⟩⟩
    obtain ⟨p,hp,hp'⟩ := ia _ pa f r hr (fun x hx => hf x hx.2)
    obtain ⟨q,hq,hq'⟩ := ib _ pb f r hr (fun x hx => hf x hx.2)
    obtain ⟨g,hg,hg'⟩ := independent_forms hd p q
    refine ⟨g,?_,?_⟩
    · intro x hx
      rcases hs.sub hx with h|h
      · exact (hg x (subset_span h)).trans (hp ⟨h,hx⟩)
      exact (hg' x (subset_span h)).trans (hq ⟨h,hx⟩)
    intro x hx
    rcases hx with h|h
    · rw [hg x (subset_span h)]; exact hp' x h
    rw [hg' x (subset_span h)]; exact hq' x h

end Kalai.Classification
