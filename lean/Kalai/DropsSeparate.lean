import Kalai.DropsChain

/-!
# A strict separating objective in general position

If a difference cannot be realized in a face then there is a row
vector taking value greater than one on that difference, having
oscillation strictly below one on the face, with no tied generators.
-/
noncomputable section
open scoped Classical Pointwise Topology
open Set Module Filter Funk Kalai.Heights Kalai.Exposed
namespace Kalai.Winter

variable {n : ℕ} {ι : Type} [Fintype ι] (p : ι → Space n)

theorem generic_rows (hp : Function.Injective p) :
    Dense {u : Space n | Function.Injective (fun i => p i ⬝ᵥ u)} := by
  let J := {q : ι × ι // q.1 ≠ q.2}
  let U : J → Set (Space n) := fun q => {u | p q.val.1 ⬝ᵥ u ≠ p q.val.2 ⬝ᵥ u}
  have hU (q) : IsOpen (U q) :=
    isOpen_ne_fun (continuous_const.dotProduct continuous_id) (continuous_const.dotProduct continuous_id)
  have hD (q) : Dense (U q) := by
    intro u
    rw [mem_closure_iff]
    intro W hw hu
    by_cases h : p q.val.1 ⬝ᵥ u = p q.val.2 ⬝ᵥ u
    · let y := p q.val.1 - p q.val.2
      have hy : y ≠ 0 := sub_ne_zero.mpr (hp.ne q.property)
      have he : y ⬝ᵥ u = 0 := by rw [show y = p q.val.1 - p q.val.2 from rfl,sub_dotProduct,h,sub_self]
      have ht : Tendsto (fun t : ℝ => u + t • y) (𝓝[>] 0) (𝓝 u) := by
        have hcont : Continuous (fun t : ℝ => u + t • y) := by fun_prop
        simpa [ContinuousWithinAt] using hcont.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
      obtain ⟨t,htw,tp⟩ := ((ht.eventually_mem (hw.mem_nhds hu)).and self_mem_nhdsWithin).exists
      have ht' : 0 < t := tp
      refine ⟨u + t • y,htw,?_⟩
      intro bad
      have h0 : y ⬝ᵥ (u + t • y) = 0 := by
        rw [show y = p q.val.1 - p q.val.2 from rfl,sub_dotProduct,bad,sub_self]
      rw [dotProduct_add,he,zero_add,dotProduct_smul,smul_eq_mul] at h0
      exact hy (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht'.ne'))
    exact ⟨u,hu,h⟩
  refine (dense_iInter_of_isOpen hU hD).mono ?_
  intro u hu i j eq
  by_contra ne
  exact (mem_iInter.mp hu (⟨(i,j),ne⟩ : J)) eq

theorem separating_row (hp : Function.Injective p) {X : Set (Space n)}
    (hc : IsCompact X) (hv : Convex ℝ X) (hne : X.Nonempty)
    {z : Space n} (hz : z ∉ X - X) :
    ∃ u : Space n, Function.Injective (fun i => p i ⬝ᵥ u) ∧
      1 < z ⬝ᵥ u ∧ ∀ i, p i ∈ X → ∀ j, p j ∈ X → p i ⬝ᵥ u - p j ⬝ᵥ u < 1 := by
  have hcl : IsClosed (X - X) := by
    have h : (fun q : Space n × Space n => q.1 - q.2) '' (X ×ˢ X) = X - X := by
      ext w
      constructor
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact Set.mem_sub.mpr ⟨x,hx,y,hy,rfl⟩
      intro hw
      obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hw
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rw [← h]
    exact ((hc.prod hc).image continuous_sub).isClosed
  obtain ⟨f,c,hf,hz'⟩ := geometric_hahn_banach_closed_point (hv.sub hv) hcl hz
  obtain ⟨x,hx⟩ := hne
  have hc0 : 0 < c := by simpa using hf 0 (Set.mem_sub.mpr ⟨x,hx,x,hx,sub_self x⟩)
  let a : Space n := c⁻¹ • (fun i => f (fun j => if i = j then 1 else 0))
  have he (w : Space n) : w ⬝ᵥ a = f w / c := by
    rw [dotProduct_comm]
    unfold a
    rw [smul_dotProduct,smul_eq_mul,div_eq_inv_mul]
    exact congrArg (fun y : ℝ => c⁻¹ * y) (linearFunctional_eq_dotProduct f.toLinearMap w).symm
  let J := {i : ι // p i ∈ X}
  let U : J → J → Set (Space n) := fun i j => {u | p i ⬝ᵥ u - p j ⬝ᵥ u < 1}
  let W := {u : Space n | 1 < z ⬝ᵥ u} ∩ ⋂ i, ⋂ j, U i j
  have ho : IsOpen W := by
    apply IsOpen.inter (isOpen_lt continuous_const (continuous_const.dotProduct continuous_id))
    exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
      isOpen_lt ((continuous_const.dotProduct continuous_id).sub
        (continuous_const.dotProduct continuous_id)) continuous_const))
  have ha : a ∈ W := by
    refine ⟨?_,mem_iInter.mpr (fun i => mem_iInter.mpr (fun j => ?_))⟩
    · change 1 < z ⬝ᵥ a
      rw [he,one_lt_div hc0]
      exact hz'
    change p i ⬝ᵥ a - p j ⬝ᵥ a < 1
    rw [← sub_dotProduct,he,div_lt_one hc0]
    exact hf _ (Set.mem_sub.mpr ⟨_,i.property,_,j.property,rfl⟩)
  obtain ⟨u,hg,hz'',hu⟩ := (generic_rows p hp).exists_mem_open ho ⟨a,ha⟩
  exact ⟨u,hg,hz'',fun i hi j hj => mem_iInter.mp (mem_iInter.mp hu ⟨i,hi⟩) ⟨j,hj⟩⟩

end Kalai.Winter
