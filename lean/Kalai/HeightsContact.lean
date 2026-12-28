import Kalai.HeightsSection

/-!
# Contact spans descend across a facet

A form on a face is extremal exactly when its contacts span. In the
direction needed here we explicitly construct a two-sided perturbation.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Kalai.Exposed Submodule
namespace Kalai.Heights

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → E)

theorem vanish {A : Cell p} {h : Form E} (he : ∀ i ∈ A.val, h (lift p i) = 0) :
    space (lift p) A ≤ LinearMap.ker h := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact he _ hi

variable [FiniteDimensional ℝ E]

/-- A perturbation vanishing on a facet cannot have opposite signs
at two points outside unless it vanishes on the parent. -/
theorem squeeze_facet {A Y : Cell p} (h : A < Y)
    (hr : rank (lift p) Y = rank (lift p) A + 1)
    {a b : ι} (ha : a ∈ Y.val) (ho : a ∉ A.val) (hb : b ∈ Y.val) (hp : b ∉ A.val)
    (g : Form E) (hv : ∀ i ∈ A.val, g (lift p i) = 0)
    (ga : 0 ≤ g (lift p a)) (gb : g (lift p b) ≤ 0) :
    ∀ i ∈ Y.val, g (lift p i) = 0 := by
  obtain ⟨f,hf,he,hk⟩ := ker_of_face (lift p) A
  have fa := slack_pos p hf he ho
  have fb := slack_pos p hf he hp
  let d := f (lift p a) • g - g (lift p a) • f
  have vanishA : space (lift p) A ≤ LinearMap.ker d := by
    apply vanish p
    intro i hi
    simp [d,hv i hi,(he i).mp hi]
  have at_a : lift p a ∈ LinearMap.ker d := by simp [d,LinearMap.mem_ker,mul_comm]
  have at_b := LinearMap.mem_ker.mp
    (whole p h.le hr _ vanishA ha ho at_a (mem_space _ hb))
  change f (lift p a) * g (lift p b) - g (lift p a) * f (lift p b) = 0 at at_b
  have az : g (lift p a) = 0 := by
    apply le_antisymm _ ga
    exact le_of_mul_le_mul_right (by linarith only [at_b,mul_nonpos_of_nonneg_of_nonpos fa.le gb]) fb
  intro i hi
  exact whole p h.le hr _ (vanish p hv) ha ho az (mem_space _ hi)

variable [Fintype ι]

omit [FiniteDimensional ℝ E] in
/-- A failure of the spanning criterion gives two distinct bounded forms
on the face, averaging to the given form. -/
theorem perturb {A : Cell p} {g : Form E} (hg : OnUnit p A g) (h : ¬ Full p A g) :
    ∃ l r : Form E, OnUnit p A l ∧ OnUnit p A r ∧
      (∀ i ∈ A.val, l (lift p i) + r (lift p i) = 2 * g (lift p i)) ∧
      ∃ i ∈ A.val, l (lift p i) ≠ g (lift p i) := by
  let S := span ℝ (lift p '' Contacts p A g)
  have hout : ∃ i ∈ A.val, lift p i ∉ S := by
    by_contra! hn
    apply h
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hn _ hi
  obtain ⟨a,ha,ho⟩ := hout
  obtain ⟨f,hf,hker⟩ := exists_le_ker_of_notMem ho
  let δ (i : ι) := min (g (lift p i)) (1 - g (lift p i))
  let U := Finset.univ.filter (fun i => i ∈ A.val ∧ f (lift p i) ≠ 0)
  have mem (i : ι) : i ∈ U ↔ i ∈ A.val ∧ f (lift p i) ≠ 0 := by simp [U]
  let eps (i : ι) := δ i / |f (lift p i)|
  obtain ⟨b,hb,hmin⟩ := U.exists_min_image eps ⟨a,(mem a).mpr ⟨ha,hf⟩⟩
  obtain ⟨hin,hne⟩ := (mem b).mp hb
  have nz : ¬ Binary (g (lift p b)) := by
    intro he
    exact hne (hker (subset_span (Set.mem_image_of_mem _ (show b ∈ Contacts p A g from ⟨hin,he⟩))))
  have pos : 0 < eps b := by
    obtain ⟨lo,hi⟩ := hg b hin
    exact div_pos (lt_min (lo.lt_of_ne (Ne.symm (fun h => nz (Or.inl h))))
      (sub_pos.mpr (hi.lt_of_ne (fun h => nz (Or.inr h))))) (abs_pos.mpr hne)
  have both (i) (hi : i ∈ A.val) :
      g (lift p i) + eps b * f (lift p i) ∈ Icc (0:ℝ) 1 ∧
      g (lift p i) - eps b * f (lift p i) ∈ Icc (0:ℝ) 1 := by
    by_cases hn : f (lift p i) = 0
    · simpa only [hn,mul_zero,add_zero,sub_zero,and_self] using hg i hi
    have bound : |eps b * f (lift p i)| ≤ δ i := by
      rw [abs_mul,abs_of_pos pos]
      exact (le_div_iff₀ (abs_pos.mpr hn)).mp (hmin i ((mem i).mpr ⟨hi,hn⟩))
    have low := abs_le.mp (bound.trans (min_le_left _ _))
    have high := abs_le.mp (bound.trans (min_le_right _ _))
    simp only [Set.mem_Icc]
    constructor <;> constructor <;> linarith only [low.1,low.2,high.1,high.2]
  refine ⟨g + eps b • f, g - eps b • f,fun i hi => (both i hi).1,
    fun i hi => (both i hi).2,?_,a,ha,?_⟩
  · intro i _
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.sub_apply]
    ring
  simp [pos.ne',hf]

/-- Contacts still span on each facet omitting at least one contact of each sign. -/
theorem descend (hs : Sections (body p)) {A Y : Cell p} (h : A < Y)
    (hr : rank (lift p) Y = rank (lift p) A + 1) (hne : A.val.Nonempty)
    {g : Form E} (hg : OnUnit p Y g) (hc : Full p Y g)
    {a b : ι} (ha : a ∈ Y.val) (ho : a ∉ A.val) (ga : g (lift p a) = 0)
    (hb : b ∈ Y.val) (hp : b ∉ A.val) (gb : g (lift p b) = 1) :
    Full p A g := by
  by_contra hn
  obtain ⟨l,r,hl,hr',hsum,i,hi,hnot⟩ :=
    perturb p (A := A) (g := g) (fun j hj => hg j (h.le hj)) hn
  obtain ⟨L,hL,eL,_⟩ := extend_step p hs h hr hne l hl
  obtain ⟨R,hR,eR,_⟩ := extend_step p hs h hr hne r hr'
  let d := L + R - (2:ℝ) • g
  have eq (j) : d (lift p j) = L (lift p j) + R (lift p j) - 2 * g (lift p j) := rfl
  have hv (j) (hj : j ∈ A.val) : d (lift p j) = 0 := by
    rw [eq,eL j hj,eR j hj,hsum _ hj,sub_self]
  have low : 0 ≤ d (lift p a) := by
    rw [eq,ga,mul_zero,sub_zero]
    exact add_nonneg (hL _ ha).1 (hR _ ha).1
  have high : d (lift p b) ≤ 0 := by
    rw [eq,gb]
    linarith only [(hL _ hb).2,(hR _ hb).2]
  have all := squeeze_facet p h hr ha ho hb hp d hv low high
  have same : span ℝ (lift p '' Contacts p Y g) ≤ LinearMap.ker (L-g) := by
    apply span_le.mpr
    rintro _ ⟨j,⟨hj,hbin⟩,rfl⟩
    have sum := all j hj
    rw [eq] at sum
    change L (lift p j) - g (lift p j) = 0
    obtain ⟨ll,lh⟩ := hL j hj
    obtain ⟨rl,rh⟩ := hR j hj
    rcases hbin with hz|hz <;> linarith only [sum,ll,lh,rl,rh,hz]
  have heq := LinearMap.mem_ker.mp (same (hc (mem_space _ (h.le hi))))
  rw [LinearMap.sub_apply,eL i hi,sub_eq_zero] at heq
  exact hnot heq

end Kalai.Heights
