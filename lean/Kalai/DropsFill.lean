import Kalai.DropsChain

/-!
# Prescribing the successive minima

We extend each affine form across one facet with a prescribed lower
contact. The section hypothesis keeps the upper bound fixed at one.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Funk Kalai.Heights Kalai.Exposed
namespace Kalai.Winter

variable {n : ℕ} {ι : Type} [Fintype ι] (p : ι → Space n)

theorem prescribe_step (hs : Sections (body p)) {A Y : Cell p} (h : A < Y)
    (hr : rank (lift p) Y = rank (lift p) A + 1)
    {g : Form (Space n)} {b c : ℝ} (hg : minimumAt p A g b) (hb : OnUnit p A g)
    (hc : 0 ≤ c) (hl : c < b) :
    ∃ G : Form (Space n), minimumAt p Y G c ∧ OnUnit p Y G ∧
      ∀ i ∈ A.val, G (lift p i) = g (lift p i) := by
  obtain ⟨j,hj,hz⟩ := hg.2
  have hc1 : 0 < 1-c := by linarith only [hl,hz,(hb j hj).2]
  let one := LinearMap.snd ℝ (Space n) ℝ
  let q := (1-c)⁻¹ • (g - c • one)
  have qe (i : ι) : q (lift p i) = (g (lift p i) - c)/(1-c) := by
    change (1-c)⁻¹ * (g (lift p i) - c * 1) = _
    rw [mul_one,div_eq_inv_mul]
  have hq : OnUnit p A q := by
    intro i hi
    rw [qe]
    exact ⟨div_nonneg (sub_nonneg.mpr (hl.le.trans (hg.1 i hi))) hc1.le,
      (div_le_one hc1).mpr (by linarith only [(hb i hi).2])⟩
  obtain ⟨G,hG,hfix,k,hk,_,hzero⟩ := extend_step p hs h hr ⟨j,hj⟩ q hq
  let H := (1-c) • G + c • one
  have he (i : ι) : H (lift p i) = (1-c)*G (lift p i)+c := by
    change (1-c)*G (lift p i) + c*1 = _
    rw [mul_one]
  have hlow (i) (hi : i ∈ Y.val) : c ≤ H (lift p i) := by
    rw [he]
    exact le_add_of_nonneg_left (mul_nonneg hc1.le (hG i hi).1)
  refine ⟨H,⟨hlow,k,hk,by rw [he,hzero, mul_zero, zero_add]⟩,?_,?_⟩
  · intro i hi
    refine ⟨hc.trans (hlow i hi),?_⟩
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (hG i hi).2 hc1.le]
  · intro i hi
    rw [he,hfix i hi,qe,mul_div_cancel₀ _ hc1.ne',sub_add_cancel]

theorem prescribe (hs : Sections (body p)) (F : FullFlagWithTop (body p))
    {b : Fin (n+1) → ℝ} (hb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hlt : ∀ i : Fin n, b i.succ < b i.castSucc) (k : Fin (n+1)) :
    ∃ g : Form (Space n), OnUnit p (row p F k) g ∧
      ∀ i ≤ k, minimumAt p (row p F i) g (b i) := by
  induction k using Fin.induction with
  | zero =>
    let g := b 0 • LinearMap.snd ℝ (Space n) ℝ
    have e (i : ι) : g (lift p i) = b 0 := mul_one _
    refine ⟨g,fun i _ => (e i).symm ▸ hb 0,?_⟩
    intro i hi
    have ei : i = 0 := le_antisymm hi (Fin.zero_le _)
    subst i
    obtain ⟨j,hj⟩ := row_nonempty p F 0
    exact ⟨fun j _ => (e j).ge,j,hj,e j⟩
  | succ i ih =>
    obtain ⟨g,hg,hm⟩ := ih
    obtain ⟨G,hnew,hG,hfix⟩ := prescribe_step p hs (row_strict p F i.castSucc_lt_succ)
      (row_step p F i) (hm _ le_rfl) hg (hb i.succ).1 (hlt i)
    refine ⟨G,hG,?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact hnew
    have le : j ≤ i.castSucc := by change j.val < i.val+1 at lt; exact Nat.le_of_lt_succ lt
    have he (t) (ht : t ∈ (row p F j).val) := hfix t ((row_strict p F).monotone le ht)
    obtain ⟨ha,t,ht,hzero⟩ := hm _ le
    exact ⟨fun s hs => (ha s hs).trans_eq (he s hs).symm,t,ht,(he t ht).trans hzero⟩

theorem prescribed_values {a : Space n} (ha : a ∈ openDrops n) :
    ∃ b : Fin (n+1) → ℝ, (∀ i, b i ∈ Icc (0:ℝ) 1) ∧
      ∀ i : Fin n, b i.castSucc - b i.succ = a i := by
  let f (k : ℕ) := if h : k < n then a ⟨k,h⟩ else 0
  let b (i : Fin (n+1)) := 1 - ∑ j ∈ Finset.range i.val, f j
  have hf (k : ℕ) : 0 ≤ f k := by
    unfold f
    split
    · exact (ha.1 _).le
    · exact le_rfl
  have hsum : ∑ j ∈ Finset.range n, f j < 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [f] using ha.2
  refine ⟨b,fun i => ?_,fun i => ?_⟩
  · have hle : ∑ j ∈ Finset.range i.val, f j ≤ ∑ j ∈ Finset.range n, f j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => hf j)
    exact ⟨sub_nonneg.mpr (hle.trans hsum.le),sub_le_self _
      (Finset.sum_nonneg (fun j _ => hf j))⟩
  simp only [b, Fin.val_castSucc, Fin.val_succ, Finset.sum_range_succ]
  rw [show f i.val = a i from dite_eq_left i.isLt]
  ring

theorem fills_of_sections {P : Set (Space n)} (hp : IsFinitePolytope P)
    (hs : Sections P) : Fills P := by
  obtain ⟨S,rfl⟩ := finite_generators hp
  let p : S → Space n := Subtype.val
  intro F a ha
  obtain ⟨b,hb,hd⟩ := prescribed_values ha
  have hl (i : Fin n) : b i.succ < b i.castSucc :=
    sub_pos.mp ((ha.1 i).trans_eq (hd i).symm)
  obtain ⟨g,hg,hm⟩ := prescribe p hs F hb hl (Fin.last n)
  obtain ⟨u,c,rfl⟩ := form_repr g
  refine ⟨u,?_,?_⟩
  · rw [row_top] at hg
    have both (j : S) : p j ⬝ᵥ u + c ∈ Icc (0:ℝ) 1 :=
      (evalForm_lift p u c j) ▸ hg j (mem_univ _)
    have bound (x) (hx : x ∈ body p) : x ⬝ᵥ u ∈ Icc (-c) (1-c) := by
      have hl : body p ⊆ {x | -c ≤ u ⬝ᵥ x} ∩ {x | u ⬝ᵥ x ≤ 1-c} := by
        apply convexHull_min _ ((convex_halfSpace_ge (dotProductBilin ℝ ℝ u).isLinear _).inter
          (convex_halfSpace_le (dotProductBilin ℝ ℝ u).isLinear _))
        rintro _ ⟨j,rfl⟩
        change -c ≤ u ⬝ᵥ p j ∧ u ⬝ᵥ p j ≤ 1-c
        rw [dotProduct_comm]
        exact ⟨by linarith only [(both j).1],by linarith only [(both j).2]⟩
      rw [dotProduct_comm]
      exact hl hx
    intro x hx y hy
    linarith only [(bound x hx).2,(bound y hy).1]
  · funext i
    have e (j : Fin (n+1)) := minimum_low p F (hm j (Fin.le_last j))
    unfold drops
    linarith only [e i.castSucc,e i.succ,hd i]

end Kalai.Winter
