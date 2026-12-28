import Kalai.HeightsBase

/-!
# Extending an affine interval across a facet

The interval for the one remaining coefficient is nonempty by comparing
two vertices at equal height. Choosing an endpoint gives an extra contact.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Kalai.Exposed
namespace Kalai.Heights

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → E)

def InBody (x : E × ℝ) : Prop := ∃ z ∈ body p, x = (z,1)

theorem point_in (i : ι) : InBody p (lift p i) := ⟨_, lift_mem p i,rfl⟩

theorem interp_in (i j : ι) {r : ℝ} (hr : 0 < r) (he : r ≤ 1) :
    InBody p (r • lift p i + (1-r) • lift p j) := by
  have hsum : r + (1-r) = 1 := by ring
  refine ⟨_, (convex_convexHull ℝ _) (lift_mem p i) (lift_mem p j) hr.le (sub_nonneg.mpr he) hsum, ?_⟩
  apply Prod.ext
  · rfl
  change r * 1 + (1-r) * 1 = 1
  ring

open Submodule

variable [FiniteDimensional ℝ E]

theorem bounded_difference (hs : Sections (body p)) {A : Cell p} (hne : A.val.Nonempty)
    (g : Form E) {m M : ℝ} (hg : ∀ i ∈ A.val, g (lift p i) ∈ Icc m M)
    {x y : E × ℝ} (hx : InBody p x) (hy : InBody p y)
    (hxy : x - y ∈ space (lift p) A) : g x - g y ≤ M - m := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  obtain ⟨S,hes⟩ := Hull.indices_surjective p A
  subst A
  change (p ⁻¹' S.val).Nonempty at hne
  obtain ⟨i,hi⟩ := hne
  have hn : S.val.Nonempty := ⟨p i,hi⟩
  let k : E × ℝ →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ -
    (LinearMap.snd ℝ E ℝ).smulRight (p i)
  have hk : space (lift p) (Hull.indices p S) ≤
      (span ℝ (S.val - S.val)).comap k := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change p j - (1:ℝ) • p i ∈ span ℝ (S.val - S.val)
    rw [one_smul]
    exact subset_span (Set.mem_sub.mpr ⟨_,hj,_,hi,rfl⟩)
  have hs' : u - w ∈ span ℝ (S.val - S.val) := by
    have := hk hxy
    rw [Submodule.mem_comap, map_sub] at this
    change (u - (1:ℝ) • p i) - (w - (1:ℝ) • p i) ∈ _ at this
    simpa only [sub_sub_sub_cancel_right] using this
  have heq := hs S.val S.property hn
  have hsub : u - w ∈ S.val - S.val := heq ▸
    (show u - w ∈ (body p - body p) ∩ (span ℝ (S.val - S.val) : Set E) from
      ⟨Set.mem_sub.mpr ⟨u,hu,w,hw,rfl⟩,hs'⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := Set.mem_sub.mp hsub
  have hr := Hull.recover p S.property.isExtreme (S.property.convex (convex_convexHull _ _))
  let f := g.comp (LinearMap.inl ℝ E ℝ)
  have hg' (z : E) : g (z,1) = f z + g (0,1) := by
    change _ = g (z,0) + _
    rw [← map_add]; simp
  have rr : S.val ⊆ {z | m - g (0,1) ≤ f z} ∩ {z | f z ≤ M - g (0,1)} := by
    refine hr.ge.trans (convexHull_min ?_ ((convex_halfSpace_ge f.isLinear _).inter
      (convex_halfSpace_le f.isLinear _)))
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨h₁,h₂⟩ := hg j hj
    change m ≤ g (p j,1) at h₁
    change g (p j,1) ≤ M at h₂
    rw [hg'] at h₁ h₂
    exact ⟨by change m - g (0,1) ≤ f (p j); linarith,
      by change f (p j) ≤ M - g (0,1); linarith⟩
  have e := congrArg f hab
  rw [map_sub,map_sub] at e
  have lo : m - g (0,1) ≤ f b := (rr hb).1
  have hi' : f a ≤ M - g (0,1) := (rr ha).2
  rw [hg' u,hg' w]
  linarith only [lo,hi',e]

variable [Fintype ι]

/-- If a form is nonnegative and touches zero outside a facet, the maximum
on the facet already bounds it on the whole face. -/
theorem upper_bound (hs : Sections (body p)) {A Y : Cell p} (h : A < Y)
    (hr : rank (lift p) Y = rank (lift p) A + 1) (hne : A.val.Nonempty)
    (g : Form E) (hn : ∀ j ∈ Y.val, 0 ≤ g (lift p j))
    (hb : ∀ j ∈ A.val, g (lift p j) ≤ 1)
    {i : ι} (hi : i ∈ Y.val) (ho : i ∉ A.val) (hz : g (lift p i) = 0) :
    OnUnit p Y g := by
  let U := Finset.univ.filter (fun j => j ∈ A.val)
  have mem (j : ι) : j ∈ U ↔ j ∈ A.val := by simp [U]
  have ne : U.Nonempty := by
    obtain ⟨a,ha⟩ := hne
    exact ⟨a, (mem _).mpr ha⟩
  obtain ⟨a,ha,hlo⟩ := U.exists_min_image (fun j => g (lift p j)) ne
  obtain ⟨b,hb',hhi⟩ := U.exists_max_image (fun j => g (lift p j)) ne
  have ga : 0 ≤ g (lift p a) := hn a (h.le ((mem _).mp ha))
  have gb : g (lift p b) ≤ 1 := hb b ((mem _).mp hb')
  have bounds (j) (hj : j ∈ A.val) : g (lift p j) ∈
      Icc (g (lift p a)) (g (lift p b)) :=
    ⟨hlo j ((mem _).mpr hj),hhi j ((mem _).mpr hj)⟩
  obtain ⟨f,hf,he,hk⟩ := ker_of_face (lift p) A
  have fi := slack_pos p hf he ho
  have fa := (he a).mp ((mem _).mp ha)
  have fb := (he b).mp ((mem _).mp hb')
  intro j hj
  refine ⟨hn j hj,?_⟩
  by_cases hj' : j ∈ A.val
  · exact hb _ hj'
  have fj := slack_pos p hf he hj'
  let S := space (lift p) Y
  have vi := mem_space (lift p) hi
  have vj := mem_space (lift p) hj
  have eq := facet_space p h hr he hk
  rcases le_total (f (lift p j)) (f (lift p i)) with hle|hle
  · let r := f (lift p j) / f (lift p i)
    have rp : 0 < r := div_pos fj fi
    have rl : r ≤ 1 := (div_le_one fi).mpr hle
    have va := mem_space (lift p) (h.le ((mem a).mp ha))
    have belong : lift p j - (r • lift p i + (1-r) • lift p a) ∈ space (lift p) A := by
      rw [eq]
      refine ⟨S.sub_mem vj (S.add_mem (S.smul_mem _ vi) (S.smul_mem _ va)),?_⟩
      simp [LinearMap.mem_ker,fa,r,div_mul_cancel₀ _ fi.ne']
    have res := bounded_difference p hs hne g bounds (point_in p j)
      (interp_in p i a rp rl) belong
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hz] at res
    linarith only [gb,res,mul_nonneg rp.le ga]
  · let r := f (lift p i) / f (lift p j)
    have rp : 0 < r := div_pos fi fj
    have rl : r ≤ 1 := (div_le_one fj).mpr hle
    have vb := mem_space (lift p) (h.le ((mem b).mp hb'))
    have belong : (r • lift p j + (1-r) • lift p b) - lift p i ∈ space (lift p) A := by
      rw [eq]
      refine ⟨S.sub_mem (S.add_mem (S.smul_mem _ vj) (S.smul_mem _ vb)) vi,?_⟩
      simp [LinearMap.mem_ker,fb,r,div_mul_cancel₀ _ fj.ne']
    have res := bounded_difference p hs hne g bounds (interp_in p j b rp rl)
      (point_in p i) belong
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hz] at res
    apply le_of_mul_le_mul_left _ rp
    linarith only [res,ga,mul_le_mul_of_nonneg_left gb rp.le]

/-- A bounded form on a facet extends across its parent and can be
chosen to attain zero at a new generator. -/
theorem extend_step (hs : Sections (body p)) {A Y : Cell p} (h : A < Y)
    (hr : rank (lift p) Y = rank (lift p) A + 1) (hne : A.val.Nonempty)
    (g : Form E) (hg : OnUnit p A g) :
    ∃ G : Form E, OnUnit p Y G ∧ (∀ i ∈ A.val, G (lift p i) = g (lift p i)) ∧
      ∃ i ∈ Y.val, i ∉ A.val ∧ G (lift p i) = 0 := by
  obtain ⟨f,hf,he,_⟩ := ker_of_face (lift p) A
  let W := Finset.univ.filter (fun i => i ∈ Y.val ∧ i ∉ A.val)
  have mem (i : ι) : i ∈ W ↔ i ∈ Y.val ∧ i ∉ A.val := by simp [W]
  have ne : W.Nonempty := by
    obtain ⟨i,hi,ho⟩ := outside p h
    exact ⟨i, (mem _).mpr ⟨hi,ho⟩⟩
  let ratio (i : ι) := -g (lift p i) / f (lift p i)
  obtain ⟨i,hi,hle⟩ := W.exists_max_image ratio ne
  obtain ⟨hiy,hia⟩ := (mem i).mp hi
  let G := g + ratio i • f
  have freeze (j) (hj : j ∈ A.val) : G (lift p j) = g (lift p j) := by
    simp [G,(he j).mp hj]
  have hz : G (lift p i) = 0 := by
    simp [G,ratio,div_mul_cancel₀ _ (slack_pos p hf he hia).ne']
  refine ⟨G,upper_bound p hs h hr hne G ?_ ?_ hiy hia hz,freeze,i,hiy,hia,hz⟩
  · intro j hj
    by_cases hj' : j ∈ A.val
    · rw [freeze _ hj']
      exact (hg _ hj').1
    have le : -g (lift p j) ≤ ratio i * f (lift p j) :=
      (div_le_iff₀ (slack_pos p hf he hj')).mp (hle j ((mem _).mpr ⟨hj,hj'⟩))
    change 0 ≤ g (lift p j) + ratio i * f (lift p j)
    linarith only [le]
  intro j hj
  rw [freeze _ hj]
  exact (hg _ hj).2

end Kalai.Heights
