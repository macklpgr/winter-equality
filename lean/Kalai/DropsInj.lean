import Kalai.DropsChain

/-!
# Rigidity of positive drops

The constants in an affine functional are immaterial. Once they are
matched at the initial vertex, the first k positive drops determine
the entire restriction to the k-dimensional face.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Funk Kalai.Heights Kalai.Exposed
namespace Kalai.Winter

variable {n : ℕ} {ι : Type} (p : ι → Space n)

theorem min_unique_step {A Y : Cell p} (h : A < Y)
    (hr : rank (lift p) Y = rank (lift p) A + 1)
    {g q : Form (Space n)} {b : ℝ}
    (hg : minimumAt p Y g b) (hq : minimumAt p Y q b)
    (hgt : ∀ j ∈ A.val, b < g (lift p j))
    (he : space (lift p) A ≤ LinearMap.ker (g-q)) :
    space (lift p) Y ≤ LinearMap.ker (g-q) := by
  obtain ⟨f,hf,hf0,hker⟩ := ker_of_face (lift p) A
  obtain ⟨i,hi,hgi⟩ := hg.2
  obtain ⟨j,hj,hqj⟩ := hq.2
  have hi' : i ∉ A.val := fun ha => (hgt i ha).ne' hgi
  have hj' : j ∉ A.val := by
    intro ha
    have e : g (lift p j) - q (lift p j) = 0 := he (mem_space _ ha)
    exact (hgt j ha).ne ((sub_eq_zero.mp e).trans hqj).symm
  have fi := slack_pos p hf hf0 hi'
  have fj := slack_pos p hf hf0 hj'
  have hz : f (lift p j) • lift p i - f (lift p i) • lift p j ∈ space (lift p) A := by
    rw [facet_space p h hr hf0 hker]
    refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_space _ hi))
      (Submodule.smul_mem _ _ (mem_space _ hj)),?_⟩
    simp [LinearMap.mem_ker,mul_comm]
  have e := LinearMap.mem_ker.mp (he hz)
  simp only [map_sub,map_smul,smul_eq_mul,LinearMap.sub_apply] at e
  have h0 : (g-q) (lift p i) = 0 := by
    change g (lift p i) - q (lift p i) = 0
    have hneg : g (lift p i) - q (lift p i) ≤ 0 := sub_nonpos.mpr (hgi.le.trans (hq.1 i hi))
    have hpos : 0 ≤ g (lift p j) - q (lift p j) := sub_nonneg.mpr (hqj.le.trans (hg.1 j hj))
    apply le_antisymm hneg
    apply nonneg_of_mul_nonneg_right _ fj
    linarith only [e,mul_nonneg fi.le hpos]
  exact whole p h.le hr _ he hi hi' h0

variable [Fintype ι] (F : FullFlagWithTop (body p))

/-- Agreement on the homogeneous span up to the last positive drop specified. -/
theorem partial_drops {u v : Space n} (k : Fin (n+1))
    (hpos : ∀ i : Fin n, i.val < k.val → 0 < drops F u i)
    (he : ∀ i : Fin n, i.val < k.val → drops F u i = drops F v i) :
    space (lift p) (row p F k) ≤ LinearMap.ker
      (evalForm u (-low (F.faces 0) u) - evalForm v (-low (F.faces 0) v)) := by
  induction k using Fin.induction with
  | zero =>
    have hA : (⊥ : Cell p) < row p F 0 :=
      bot_lt_iff_ne_bot.mpr fun e => (row_nonempty p F 0).ne_empty (congrArg Subtype.val e)
    have hr : rank (lift p) (row p F 0) = rank (lift p) ⊥ + 1 := by simp [rank_row]
    apply min_unique_step p hA hr (low_minimum p F u (-low (F.faces 0) u) 0)
    · simpa using low_minimum p F v (-low (F.faces 0) v) 0
    · simp
    · simp [space]
  | succ i ih =>
    have pair : low (F.faces i.succ) u + -low (F.faces 0) u =
        low (F.faces i.succ) v + -low (F.faces 0) v := by
      clear ih
      have aux (k : Fin (n+1)) (hh : ∀ j : Fin n, j.val < k.val → drops F u j = drops F v j) :
          low (F.faces k) u + -low (F.faces 0) u = low (F.faces k) v + -low (F.faces 0) v := by
        induction k using Fin.induction with
        | zero => simp
        | succ j hj =>
          have e := hh j (by simp)
          unfold drops at e
          linarith only [e,hj (fun k hk => hh k (by simp at hk ⊢; omega))]
      exact aux i.succ he
    apply min_unique_step p (row_strict p F i.castSucc_lt_succ) (row_step p F i)
      (low_minimum p F u (-low (F.faces 0) u) i.succ)
    · rw [pair]
      exact low_minimum p F v _ _
    · intro j hj
      have hl := (low_minimum p F u (-low (F.faces 0) u) i.castSucc).1 j hj
      have hp := hpos i (by simp)
      unfold drops at hp
      linarith only [hl,hp]
    exact ih (fun j hj => hpos j (by simp at hj ⊢; omega))
      (fun j hj => he j (by simp at hj ⊢; omega))

theorem drops_inj {P : Set (Space n)} (hp : IsFinitePolytope P)
    (F : FullFlagWithTop P) {u v : Space n}
    (hpos : ∀ i, 0 < drops F u i) (he : drops F u = drops F v) : u = v := by
  obtain ⟨S,rfl⟩ := finite_generators hp
  let p : S → Space n := Subtype.val
  have ha := partial_drops p F (u:=u) (v:=v) (Fin.last n)
    (fun i _ => hpos i) (fun i _ => congrFun he i)
  have whole : space (lift p) (row p F (Fin.last n)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change rank (lift p) (row p F (Fin.last n)) = _
    rw [rank_row,finrank_prod,finrank_fin_fun,finrank_self]
    rfl
  rw [whole] at ha
  funext i
  have h0 := LinearMap.mem_ker.mp (ha (Submodule.mem_top (R:=ℝ) (x:=(Pi.single i (1:ℝ), (0:ℝ)))))
  change (u ⬝ᵥ Pi.single i 1 + _ * 0) - (v ⬝ᵥ Pi.single i 1 + _ * 0) = 0 at h0
  simpa [dotProduct_single] using sub_eq_zero.mp h0

end Kalai.Winter
