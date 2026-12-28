import Kalai.HeightsCore

/-!
# Two-levelness from the ordinary difference-section condition

Here P is the convex hull of a finite indexed family of vertices in a
finite-dimensional real normed vector space. Repetitions are permitted,
and P need not span the ambient space.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Kalai.Exposed Submodule
namespace Kalai.Heights

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → E)

private theorem full_of_affine (f : E →ᵃ[ℝ] ℝ)
    (hc : affineSpan ℝ {x ∈ range p | Binary (f x)} = affineSpan ℝ (range p)) :
    Full p ⊤ (homogeneous f) := by
  apply span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  change lift p i ∈ span ℝ (lift p '' Contacts p ⊤ (homogeneous f))
  by_contra h
  obtain ⟨g,hg,hker⟩ := exists_le_ker_of_notMem h
  have eq : EqOn (dehom g) (⇑(0 : E →ᵃ[ℝ] ℝ)) {x ∈ range p | Binary (f x)} := by
    rintro _ ⟨⟨j,rfl⟩,hb⟩
    change dehom g (p j) = 0
    rw [dehom_apply]
    have hmem : j ∈ Contacts p ⊤ (homogeneous f) := by
      refine ⟨Set.mem_univ _,?_⟩
      simpa only [lift,homogeneous_apply] using hb
    exact hker (subset_span (Set.mem_image_of_mem _ hmem))
  have eq' := AffineMap.eqOn_affineSpan eq
  rw [hc] at eq'
  have e : dehom g (p i) = 0 := eq' (subset_affineSpan ℝ _ (Set.mem_range_self i))
  rw [dehom_apply] at e
  exact hg e

variable [FiniteDimensional ℝ E] [Fintype ι]

/-- An affine map bounded between zero and one whose contacts affinely span
the polytope is binary on all its vertices. -/
theorem extreme_binary (hp : ∀ i, p i ∈ (body p).extremePoints ℝ)
    (hs : Sections (body p)) (f : E →ᵃ[ℝ] ℝ)
    (hr : ∀ i, f (p i) ∈ Icc (0:ℝ) 1)
    (hc : affineSpan ℝ {x ∈ range p | Binary (f x)} = affineSpan ℝ (range p)) :
    ∀ i, Binary (f (p i)) := by
  have hm : OnUnit p ⊤ (homogeneous f) := by
    intro i _
    simpa only [lift,homogeneous_apply] using hr i
  intro i
  simpa only [lift,homogeneous_apply] using full_binary p hp hs hm (full_of_affine p f hc)
    (show i ∈ (⊤ : Cell p).val from Set.mem_univ i)

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem agree {X : Set E} (hx : IsExposed ℝ (body p) X)
    {f g : E →ᵃ[ℝ] ℝ} (h : ∀ i, p i ∈ X → f (p i) = g (p i)) :
    EqOn f g X := by
  have he : EqOn f g (p '' (p ⁻¹' X)) := by
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  intro x hxx
  apply AffineMap.eqOn_affineSpan he
  apply convexHull_subset_affineSpan
  rwa [Hull.recover p hx.isExtreme (hx.convex (convex_convexHull _ _))]

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem some_index {X : Set E} (hx : IsExposed ℝ (body p) X) (hne : X.Nonempty) :
    (Hull.indices p ⟨X,hx⟩).val.Nonempty := by
  change (p ⁻¹' X).Nonempty
  by_contra h
  have eq := Hull.recover p hx.isExtreme (hx.convex (convex_convexHull _ _))
  rw [not_nonempty_iff_eq_empty.mp h,image_empty,convexHull_empty] at eq
  exact hne.ne_empty eq.symm

/-- Every affine map with binary vertex values on an exposed face extends
to an affine map with binary vertex values on the whole polytope. -/
theorem extend_binary (hp : ∀ i, p i ∈ (body p).extremePoints ℝ)
    (hs : Sections (body p)) {X : Set E} (hx : IsExposed ℝ (body p) X)
    (f : E →ᵃ[ℝ] ℝ) (hb : ∀ i, p i ∈ X → Binary (f (p i))) :
    ∃ g : E →ᵃ[ℝ] ℝ, EqOn g f X ∧ ∀ i, Binary (g (p i)) := by
  rcases X.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,fun _ h => (Set.notMem_empty _ h).elim,fun _ => Or.inl rfl⟩
  let A := Hull.indices p ⟨X,hx⟩
  have bin (i) (hi : i ∈ A.val) : Binary (homogeneous f (lift p i)) := by
    simpa only [lift,homogeneous_apply] using hb i hi
  have full : Full p A (homogeneous f) :=
    span_mono (image_mono (fun i hi => ⟨hi,bin i hi⟩))
  have unit : OnUnit p A (homogeneous f) := fun i hi => binary_unit (bin i hi)
  obtain ⟨G,hG,hc,he⟩ := extend_full p hs (le_top (a := A)) (some_index p hx hne)
    _ unit full
  refine ⟨dehom G,agree p hx ?_,fun i => ?_⟩
  · intro i hi
    simpa only [lift,homogeneous_apply,dehom_apply] using he i hi
  simpa only [lift,dehom_apply] using
    full_binary p hp hs hG hc (show i ∈ (⊤ : Cell p).val from Set.mem_univ i)

omit [Fintype ι] in
private theorem dim_lt {X Y : Set E} (hx : IsExposed ℝ (body p) X)
    (hy : Y ⊆ body p) (hne : X.Nonempty) (hxy : X ⊂ Y) :
    finrank ℝ (affineSpan ℝ X).direction < finrank ℝ (affineSpan ℝ Y).direction := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine AffineSubspace.direction_lt_of_nonempty ?_ (hne.affineSpan ℝ)
  refine (affineSpan_mono ℝ hxy.1).lt_of_ne (fun he => hxy.2 ?_)
  intro x hh
  exact Hull.extreme_affine hx.isExtreme (hx.convex (convex_convexHull _ _)) hne (hy hh)
    (he.symm ▸ subset_affineSpan ℝ Y hh)

/-- A nonempty exposed face of affine codimension one is a coatom of
the lattice of exposed subsets of the generators. -/
theorem facet_rank {X : Set E} (hx : IsExposed ℝ (body p) X) (hn : X.Nonempty)
    (hd : finrank ℝ (affineSpan ℝ (body p)).direction =
      finrank ℝ (affineSpan ℝ X).direction + 1) :
    let A := Hull.indices p ⟨X,hx⟩
    A < ⊤ ∧ rank (lift p) ⊤ = rank (lift p) A + 1 := by
  let A := Hull.indices p ⟨X,hx⟩
  have lift_lt {S T : Hull.Faces (body p)} (h : Hull.indices p S < Hull.indices p T) :
      S.val ⊂ T.val := ⟨(Hull.indices_le p).mp h.le,
    fun k => h.not_ge ((Hull.indices_le p).mpr k)⟩
  obtain ⟨P,hP⟩ := Hull.indices_surjective p ⊤
  have hp : P.val = body p := by
    have eq := Hull.recover p P.property.isExtreme (P.property.convex (convex_convexHull _ _))
    have heq : p ⁻¹' P.val = Set.univ := congrArg Subtype.val hP
    rw [heq,image_univ] at eq
    exact eq.symm
  have hlt : A < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro h
    have he : X = body p := (congrArg Subtype.val ((Hull.facesEquiv p).injective
      (show Hull.indices p ⟨X,hx⟩ = Hull.indices p P from h.trans hP.symm))).trans hp
    rw [he] at hd
    omega
  refine ⟨hlt,?_⟩
  obtain ⟨B,hab,hbt,hr⟩ := (grading (lift p) rfl).step hlt
  change rank (lift p) B = rank (lift p) A + 1 at hr
  rcases hbt.eq_or_lt with he|hl
  · rw [← he]
    exact hr
  obtain ⟨T,rfl⟩ := Hull.indices_surjective p B
  have h₁ := dim_lt p hx T.property.subset hn (lift_lt hab)
  have lt : T.val ⊂ body p := hp ▸ lift_lt (S := T) (T := P) (hP.symm ▸ hl)
  have h₂ := dim_lt p T.property (Set.Subset.rfl) (hn.mono (lift_lt hab).1) lt
  omega

/-- Ordinary two-levelness. For every relative facet, the generators
lie on its supporting hyperplane or on a parallel hyperplane. -/
theorem two_level (hp : ∀ i, p i ∈ (body p).extremePoints ℝ)
    (hs : Sections (body p)) {X : Set E} (hx : IsExposed ℝ (body p) X)
    (hn : X.Nonempty)
    (hd : finrank ℝ (affineSpan ℝ (body p)).direction =
      finrank ℝ (affineSpan ℝ X).direction + 1) :
    ∃ f : E →ᵃ[ℝ] ℝ, X = {x ∈ body p | f x = 0} ∧
      (∃ i, f (p i) = 1) ∧ ∀ i, Binary (f (p i)) := by
  let A := Hull.indices p ⟨X,hx⟩
  obtain ⟨ha,hr⟩ := facet_rank p hx hn hd
  let one : Form E := LinearMap.snd ℝ E ℝ
  have hunit : OnUnit p A one := fun _ _ => ⟨zero_le_one,le_rfl⟩
  obtain ⟨g,hg,he,i,hi,ho,hz⟩ := extend_step p hs ha hr (some_index p hx hn) one hunit
  let q := one - g
  have eq (j) : q (lift p j) = 1 - g (lift p j) := rfl
  have hA (j) (hj : j ∈ A.val) : q (lift p j) = 0 := by
    rw [eq,he j hj]
    exact sub_self _
  have qi : q (lift p i) = 1 := by rw [eq,hz,sub_zero]
  have full : Full p ⊤ q := by
    apply whole p ha.le hr _ _ hi ho
    · exact subset_span (mem_image_of_mem _ (show i ∈ Contacts p ⊤ q from ⟨hi,Or.inr qi⟩))
    exact span_mono (image_mono (fun j hj => ⟨ha.le hj,Or.inl (hA _ hj)⟩))
  have unit : OnUnit p ⊤ q := by
    intro j hj
    rw [eq]
    exact ⟨sub_nonneg.mpr (hg j hj).2,sub_le_self _ (hg j hj).1⟩
  have bi (j) : Binary (q (lift p j)) :=
    full_binary p hp hs unit full (show j ∈ (⊤ : Cell p).val from Set.mem_univ j)
  have ch (j) : j ∈ A.val ↔ q (lift p j) = 0 := by
    refine ⟨hA j,?_⟩
    intro hz'
    by_contra hn'
    have k := whole p ha.le hr _ (vanish p hA) (show j ∈ (⊤ : Cell p).val from
      Set.mem_univ j) hn' hz'
    have he' := LinearMap.mem_ker.mp (k (mem_space _ hi))
    exact one_ne_zero (qi.symm.trans he')
  refine ⟨dehom q,?_,⟨i,by simpa only [dehom_apply,lift] using qi⟩,fun j => ?_⟩
  · have hx0 : EqOn (dehom q) (⇑(0 : E →ᵃ[ℝ] ℝ)) X :=
      agree p hx (fun j hj => by
        change dehom q (p j) = 0
        rw [dehom_apply]
        exact hA j hj)
    ext x
    constructor
    · exact fun h => ⟨hx.subset h,hx0 h⟩
    rintro ⟨hx',he'⟩
    have hkernel : {x ∈ body p | dehom q x = 0} ⊆ X := by
      let F := {x ∈ body p | dehom q x = 0}
      let a := q.comp (LinearMap.inl ℝ E ℝ)
      have expr (x : E) : dehom q x = a x + q (0,1) := rfl
      have bound : body p ⊆ {x | -q (0,1) ≤ a x} := by
        apply convexHull_min _ (convex_halfSpace_ge a.isLinear _)
        rintro _ ⟨j,rfl⟩
        have nz : 0 ≤ dehom q (p j) := by
          rw [dehom_apply]
          exact (unit j (Set.mem_univ j)).1
        rw [expr] at nz
        change -q (0,1) ≤ a (p j)
        linarith only [nz]
      have exposed : IsExposed ℝ (body p) F := by
        rintro ⟨y,hy⟩
        refine ⟨-a.toContinuousLinearMap,?_⟩
        ext z
        have hy' : a y + q (0,1) = 0 := hy.2
        constructor
        · rintro ⟨hz,hz'⟩
          change a z + q (0,1) = 0 at hz'
          refine ⟨hz,fun w hw => ?_⟩
          change -a w ≤ -a z
          linarith only [hz',show -q (0,1) ≤ a w from bound hw]
        rintro ⟨hz,maxz⟩
        have hle : -a y ≤ -a z := maxz _ hy.1
        exact ⟨hz,show a z + q (0,1) = 0 by
          linarith only [hy',hle,show -q (0,1) ≤ a z from bound hz]⟩
      apply (Hull.indices_le p (S := ⟨F,exposed⟩) (T := ⟨X,hx⟩)).mp
      intro j hj
      apply (ch j).mpr
      have eq' : dehom q (p j) = 0 := hj.2
      simpa only [lift,dehom_apply] using eq'
    exact hkernel ⟨hx',he'⟩
  simpa only [lift,dehom_apply] using bi j

end Kalai.Heights
