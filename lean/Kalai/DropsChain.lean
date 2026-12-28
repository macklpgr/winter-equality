import Kalai.HeightsSection
import Kalai.WinterBase
import Funk.CoordinateBipolar

/-!
# Complete flags as chains of finite sets of generators

The generators need not be extreme. Each face is recovered as the hull of
its generators. Minima of homogeneous forms are therefore attained on
their indices. An ambient flag has all the possible positive ranks.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Funk Kalai.Heights Kalai.Exposed
namespace Kalai.Winter

variable {n : ℕ} {ι : Type} [Fintype ι] (p : ι → Space n)

theorem finite_generators {P : Set (Space n)} (hp : IsFinitePolytope P) :
    ∃ (S : Finset (Space n)), P = body (fun i : S => i.val) := by
  obtain ⟨S,rfl⟩ := hp
  refine ⟨S,?_⟩
  change _ = convexHull ℝ (range (Subtype.val : S → Space n))
  rw [Subtype.range_val]

/-- Index sets of the successive faces in a geometric flag. -/
def row (F : FullFlagWithTop (body p)) (i : Fin (n+1)) : Cell p :=
  Hull.indices p ⟨F.faces i, Hull.isExposed_of_extreme p (F.extreme i) (F.convex i)⟩

variable (F : FullFlagWithTop (body p))

theorem body_row (i : Fin (n+1)) : convexHull ℝ (p '' (row p F i).val) = F.faces i :=
  Hull.recover p (F.extreme i) (F.convex i)

theorem row_nonempty (i : Fin (n+1)) : (row p F i).val.Nonempty := by
  by_contra h
  have hm := body_row p F i
  rw [not_nonempty_iff_eq_empty.mp h, image_empty, convexHull_empty] at hm
  exact (F.nonempty i).ne_empty hm.symm

theorem row_strict : StrictMono (row p F) := by
  intro i j hij
  refine (show row p F i ≤ row p F j from preimage_mono (F.chain.monotone hij.le)).lt_of_not_ge ?_
  intro bad
  apply (F.chain hij).not_ge
  rw [← body_row p F i, ← body_row p F j]
  exact convexHull_mono (image_mono bad)

theorem row_top : row p F (Fin.last n) = ⊤ := by
  apply Subtype.ext
  ext j
  change p j ∈ F.faces (Fin.last n) ↔ j ∈ (univ : Set ι)
  rw [F.top]
  exact iff_of_true (lift_mem p j) (mem_univ _)

theorem rank_row (i : Fin (n+1)) : rank (lift p) (row p F i) = i.val + 1 := by
  have low (i : Fin (n+1)) : 0 < rank (lift p) (row p F i) := by
    rw [← rank_bot (lift p)]
    apply rank_strict
    exact bot_lt_iff_ne_bot.mpr (fun h => (row_nonempty p F i).ne_empty (congrArg Subtype.val h))
  have high (i : Fin (n+1)) : rank (lift p) (row p F i) ≤ n+1 := by
    simpa only [rank, finrank_prod, finrank_fin_fun, finrank_self] using
      Submodule.finrank_le (space (lift p) (row p F i))
  let φ : Fin (n+1) → Fin (n+1) :=
    fun j => ⟨rank (lift p) (row p F j) - 1, by have := high j; omega⟩
  have hm : StrictMono φ := by
    intro j k hjk
    have := rank_strict _ (row_strict p F hjk)
    have := low j
    change _ - 1 < _ - 1
    omega
  have e : rank (lift p) (row p F i) - 1 = i.val := congrArg Fin.val (hm.apply_eq (x := i))
  have := low i
  omega

theorem row_step (i : Fin n) :
    rank (lift p) (row p F i.succ) = rank (lift p) (row p F i.castSucc) + 1 := by
  rw [rank_row, rank_row]
  rfl

def minimumAt (A : Cell p) (g : Form (Space n)) (b : ℝ) : Prop :=
  (∀ i ∈ A.val, b ≤ g (lift p i)) ∧ ∃ i ∈ A.val, g (lift p i) = b

theorem min_index (A : Cell p) (ha : A.val.Nonempty) (g : Form (Space n)) :
    ∃ b, minimumAt p A g b := by
  let S := Finset.univ.filter (fun i => i ∈ A.val)
  have mem (i : ι) : i ∈ S ↔ i ∈ A.val := by simp [S]
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun k => g (lift p k)) ⟨i,(mem i).mpr hi⟩
  exact ⟨g (lift p j),fun k hk => hmin k ((mem k).mpr hk),j,(mem j).mp hj,rfl⟩

def evalForm (u : Space n) (c : ℝ) : Form (Space n) :=
  ((dotProductBilin ℝ ℝ u).comp (LinearMap.fst ℝ (Space n) ℝ)) +
    c • LinearMap.snd ℝ (Space n) ℝ

omit [Fintype ι] in
@[simp] theorem evalForm_lift (u : Space n) (c : ℝ) (i : ι) :
    evalForm u c (lift p i) = p i ⬝ᵥ u + c := by
  change u ⬝ᵥ p i + c*1 = _
  rw [mul_one,dotProduct_comm]

theorem form_repr (g : Form (Space n)) : ∃ u c, g = evalForm u c := by
  let h := g.comp (LinearMap.inl ℝ (Space n) ℝ)
  refine ⟨(fun i => h (fun j => if i = j then 1 else 0)),g (0,1),?_⟩
  apply LinearMap.ext
  rintro ⟨x,t⟩
  change g (x,t) = _ ⬝ᵥ x + g (0,1) * t
  rw [← linearFunctional_eq_dotProduct, mul_comm, ← smul_eq_mul]
  change g (x,t) = g (x,0) + _
  rw [← map_smul,← map_add]
  simp

omit [Fintype ι] in
theorem eval_lower {A : Cell p} {u : Space n} {b : ℝ}
    (h : ∀ j ∈ A.val, b ≤ p j ⬝ᵥ u) {x : Space n}
    (hx : x ∈ convexHull ℝ (p '' A.val)) : b ≤ x ⬝ᵥ u := by
  rw [dotProduct_comm]
  apply convexHull_min _ (convex_halfSpace_ge (dotProductBilin ℝ ℝ u).isLinear b) hx
  rintro _ ⟨j,hj,rfl⟩
  exact (h j hj).trans_eq (dotProduct_comm _ _)

theorem minimum_low {u : Space n} {c b : ℝ} {i : Fin (n+1)}
    (h : minimumAt p (row p F i) (evalForm u c) b) : low (F.faces i) u + c = b := by
  obtain ⟨j,hj,he⟩ := h.2
  rw [evalForm_lift] at he
  have hj' : p j ∈ F.faces i := hj
  have hc : IsCompact (F.faces i) := by
    rw [← body_row p F i]
    exact ((Set.toFinite _).image p).isCompact_convexHull ℝ
  have hb : b - c ≤ low (F.faces i) u := by
    apply le_low (F.nonempty i)
    intro x hx
    rw [← body_row p F i] at hx
    refine eval_lower p ?_ hx
    intro k hk
    have hl := h.1 k hk
    rw [evalForm_lift] at hl
    exact sub_le_iff_le_add.mpr hl
  linarith only [he,hb,low_le hc hj' u]

theorem low_minimum (u : Space n) (c : ℝ) (i : Fin (n+1)) :
    minimumAt p (row p F i) (evalForm u c) (low (F.faces i) u + c) := by
  obtain ⟨b,h⟩ := min_index p _ (row_nonempty p F i) (evalForm u c)
  rwa [minimum_low p F h]

end Kalai.Winter
