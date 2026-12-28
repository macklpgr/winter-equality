import Kalai.DropsAvoid
import Kalai.DropsFill
import Kalai.DropsInj
import Kalai.DropsSeparate

/-!
# The flag filling criterion for difference sections

The forward implication constructs every requested witness by extending
bounded affine forms. For the converse a violating difference has a
strictly separating row with no ties on the generators. On the given
face we choose a complete flag with positive drops for that row, extend
the initial drop word by a small positive tail and use partial rigidity.
-/
noncomputable section
open scoped Classical Pointwise Topology
open Set Module Filter Funk Kalai.Heights Kalai.Exposed
namespace Kalai.Winter

variable {n : ℕ}

private theorem telescoping (b : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (b i.castSucc - b i.succ) = b 0 - b (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ b,Fin.sum_univ_castSucc b]

/-- An initial segment with positive drops and total below one can be
completed to a positive word in the open simplex. -/
theorem extend_prefix (b : Fin (n+1) → ℝ) (k : Fin (n+1))
    (h : ∀ i : Fin n, i.val < k.val → 0 < b i.castSucc - b i.succ)
    (hl : b 0 - b k < 1) :
    ∃ a ∈ openDrops n, ∀ i : Fin n, i.val < k.val → a i = b i.castSucc - b i.succ := by
  let a (t : ℝ) (i : Fin n) := if i.val < k.val then b i.castSucc - b i.succ else t
  let c (j : Fin (n+1)) := b (min j k)
  have e (i : Fin n) : a 0 i = c i.castSucc - c i.succ := by
    by_cases hh : i.val < k.val
    · have hs : i.succ ≤ k := hh
      simp only [a,c,ite_eq_left hh,min_eq_left hs,min_eq_left (i.castSucc_lt_succ.le.trans hs)]
    have hs : k ≤ i.castSucc := le_of_not_gt hh
    simp only [a,c,ite_eq_right hh,min_eq_right hs,min_eq_right (hs.trans i.castSucc_lt_succ.le),sub_self]
  have ht : ∑ i, a 0 i < 1 := by
    simp_rw [e]
    rw [telescoping]
    simpa [c,min_eq_left (Fin.zero_le k),min_eq_right (Fin.le_last k)] using hl
  have ha : Continuous (fun t => ∑ i, a t i) := by
    apply continuous_finsetSum
    intro i _
    unfold a
    split
    · exact continuous_const
    exact continuous_id
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∑ i, a t i < 1 :=
    (ha.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).eventually
      (gt_mem_nhds ht)
  obtain ⟨t,hlt,hp⟩ := (hh.and self_mem_nhdsWithin).exists
  refine ⟨a t,⟨?_,hlt⟩,fun i hi => ite_eq_left hi⟩
  intro i
  unfold a
  split
  · exact h i ‹_›
  exact hp

variable {ι : Type} [Fintype ι] (p : ι → Space n)

theorem same_prefix_on_direction (F : FullFlagWithTop (body p))
    {u v : Space n} (k : Fin (n+1))
    (hpos : ∀ i : Fin n, i.val < k.val → 0 < drops F u i)
    (he : ∀ i : Fin n, i.val < k.val → drops F u i = drops F v i)
    {z : Space n} (hz : z ∈ Submodule.span ℝ (F.faces k - F.faces k)) :
    z ⬝ᵥ u = z ⬝ᵥ v := by
  have ha := partial_drops p F k hpos he
  let l := dotProductBilin ℝ ℝ (u-v)
  let c := low (F.faces 0) u - low (F.faces 0) v
  have hu : F.faces k ⊆ {x | c ≤ l x} ∩ {x | l x ≤ c} := by
    rw [← body_row p F k]
    apply convexHull_min _ ((convex_halfSpace_ge l.isLinear _).inter (convex_halfSpace_le l.isLinear _))
    rintro _ ⟨i,hi,rfl⟩
    have h0 := LinearMap.mem_ker.mp (ha (mem_space _ hi))
    rw [LinearMap.sub_apply,evalForm_lift,evalForm_lift] at h0
    change c ≤ (u-v) ⬝ᵥ p i ∧ (u-v) ⬝ᵥ p i ≤ c
    rw [dotProduct_comm,dotProduct_sub]
    unfold c
    constructor <;> linarith only [h0]
  have hk : Submodule.span ℝ (F.faces k - F.faces k) ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hw
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact le_antisymm ((hu hx).2.trans (hu hy).1) ((hu hy).2.trans (hu hx).1)
  have hz' : (u-v) ⬝ᵥ z = 0 := hk hz
  rwa [dotProduct_comm,dotProduct_sub,sub_eq_zero] at hz'

theorem sections_of_fills {P : Set (Space n)} (hp : IsFinitePolytope P)
    (hi : (interior P).Nonempty) (hf : Fills P) : Sections P := by
  obtain ⟨S,rfl⟩ := finite_generators hp
  let p : S → Space n := Subtype.val
  intro X hx hne
  have hv := hx.convex (convex_convexHull _ _)
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz,hspan⟩
    by_contra hn
    have hc : IsCompact X := by
      rw [← Hull.recover p hx.isExtreme hv]
      exact ((Set.toFinite _).image p).isCompact_convexHull ℝ
    obtain ⟨u,hu,hz',hosc⟩ := separating_row p Subtype.val_injective hc hv hne hn
    obtain ⟨F,k,hk,hp⟩ := flag_with_face p hi u hu ⟨X,hx⟩ hne
    change F.faces k = X at hk
    have hl : low (F.faces 0) u - low (F.faces k) u < 1 := by
      obtain ⟨i,hi,hei⟩ := (low_minimum p F u 0 0).2
      obtain ⟨j,hj,hej⟩ := (low_minimum p F u 0 k).2
      have hi' : p i ∈ X := hk ▸ (F.chain.monotone (Fin.zero_le k) (show p i ∈ F.faces 0 from hi))
      have hj' : p j ∈ X := hk ▸ (show p j ∈ F.faces k from hj)
      rw [evalForm_lift] at hei hej
      linarith only [hei,hej,hosc i hi' j hj']
    obtain ⟨a,ha,he⟩ := extend_prefix (fun i => low (F.faces i) u) k hp hl
    obtain ⟨v,hv',hv⟩ := hf F ha
    have hzv := same_prefix_on_direction p F (u:=u) (v:=v) k hp
      (fun i hi => (he i hi).symm.trans (congrFun hv i).symm) (z:=z) (by rw [hk]; exact hspan)
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hz
    rw [hzv,sub_dotProduct] at hz'
    exact (hv' x hx y hy).not_gt hz'
  intro z hz
  refine ⟨?_,Submodule.subset_span hz⟩
  obtain ⟨x,ha,y,hb,rfl⟩ := Set.mem_sub.mp hz
  exact Set.mem_sub.mpr ⟨x,hx.isExtreme.subset ha,y,hx.isExtreme.subset hb,rfl⟩

/-- A full-dimensional finite polytope has all the difference sections
exactly when every flag fills the open simplex of positive drops from
the unit width ball. -/
theorem sections_iff_fill {P : Set (Space n)} (hp : IsFinitePolytope P)
    (hi : (interior P).Nonempty) : Heights.Sections P ↔ Fills P :=
  ⟨fills_of_sections hp,sections_of_fills hp hi⟩

end Kalai.Winter
