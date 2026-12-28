import Kalai.WinterCone
import Mathlib.Analysis.Convex.Measure

/-!
# Weak separation of flag simplices

If two flags first diverge at two facets of the same face, we combine
their slacks to separate them, then extend up the shared part of the flags.
The construction works for every system of centers, including boundary points.
-/

noncomputable section
open Set Funk MeasureTheory
namespace Kalai.Winter

variable {n : ℕ} {P : Set (Space n)}
private abbrev Form (n : ℕ) := Space n →ᵃ[ℝ] ℝ

theorem flag_slack (hp : IsFinitePolytope P) (F : FullFlagWithTop P) (i : Fin (n+1)) :
    ∃ f : Form n, (∀ x ∈ F.faces i, f x = 0) ∧
        (∀ x ∈ P, x ∉ F.faces i → 0 < f x) := by
  have h : IsExposed ℝ P (F.faces i) := by
    obtain ⟨s, hs⟩ := hp
    have h' : P = convexHull ℝ (range (fun x : s => (x.val : Space n))) := by
      simpa using hs
    have htr : ∀ X : Set (Space n), IsExtreme ℝ P X → Convex ℝ X → IsExposed ℝ P X := by
      rw [h']
      intro X he hc
      exact Hull.isExposed_of_extreme _ he hc
    exact htr _ (F.extreme i) (F.convex i)
  obtain ⟨l, he⟩ := h (F.nonempty i)
  change F.faces i = l.toExposed P at he
  obtain ⟨a, ha⟩ := F.nonempty i
  have hm : ∀ x ∈ P, l x ≤ l a := (show a ∈ l.toExposed P from he ▸ ha).2
  refine ⟨AffineMap.const ℝ _ (l a) - l.toLinearMap.toAffineMap, ?_, ?_⟩
  · intro x hx
    change l a - l x = 0
    exact sub_eq_zero.mpr (le_antisymm ((show x ∈ l.toExposed P from he ▸ hx).2
      a ((F.extreme i).subset ha)) (hm _ ((F.extreme i).subset hx)))
  · intro x hx hn
    change 0 < l a - l x
    apply sub_pos.mpr
    by_contra! h'
    exact hn (he.symm ▸ (show x ∈ l.toExposed P from ⟨hx, fun y hy => (hm _ hy).trans h'⟩))

theorem diff_same_rank {F G : FullFlagWithTop P} {i : Fin (n+1)}
    (hd : F.faces i ≠ G.faces i) : ∃ x ∈ F.faces i, x ∉ G.faces i := by
  by_contra! h
  have hlt := face_dimension_lt_of_ssubset
    ⟨F.faces i,F.convex i,F.extreme i⟩ ⟨G.faces i,G.convex i,G.extreme i⟩ (F.nonempty i)
    (lt_of_le_of_ne (fun _ hx => h _ hx) hd)
  exact (F.dimension i).not_lt (hlt.trans_eq (G.dimension i))

/-- Weakly separate different faces through a prescribed point. -/
theorem separate_at (hp : IsFinitePolytope P) {F G : FullFlagWithTop P}
    {i : Fin (n+1)} (hd : F.faces i ≠ G.faces i)
    {z : Space n} (hz : z ∈ P) :
    ∃ f : Form n, f z = 0 ∧ (∀ x ∈ F.faces i, 0 ≤ f x) ∧
    (∀ x ∈ G.faces i, f x ≤ 0) ∧ ∃ x ∈ F.faces i ∪ G.faces i, f x ≠ 0 := by
  obtain ⟨a, ha, ha'⟩ := flag_slack hp F i
  obtain ⟨b, hb, hb'⟩ := flag_slack hp G i
  have ha0 (x) (hx : x ∈ P) : 0 ≤ a x := by
    by_cases h : x ∈ F.faces i
    · exact (ha _ h).ge
    exact (ha' _ hx h).le
  have hb0 (x) (hx : x ∈ P) : 0 ≤ b x := by
    by_cases h : x ∈ G.faces i
    · exact (hb _ h).ge
    exact (hb' _ hx h).le
  by_cases h : b z = 0
  · obtain ⟨x, hx, hx'⟩ := diff_same_rank hd
    exact ⟨b, h, fun y hy => hb0 y ((F.extreme i).subset hy), fun y hy => (hb y hy).le,
      x, Or.inl hx, (hb' x ((F.extreme i).subset hx) hx').ne'⟩
  obtain ⟨x, hx, hx'⟩ := diff_same_rank hd.symm
  have hax := ha' x ((G.extreme i).subset hx) hx'
  refine ⟨a z • b - b z • a, ?_, ?_, ?_, x, Or.inr hx, ?_⟩
  · change a z * b z - b z * a z = 0
    ring
  · intro y hy
    change 0 ≤ a z * b y - b z * a y
    rw [ha _ hy, mul_zero, sub_zero]
    exact mul_nonneg (ha0 z hz) (hb0 y ((F.extreme i).subset hy))
  · intro y hy
    change a z * b y - b z * a y ≤ 0
    rw [hb _ hy, mul_zero]
    exact sub_nonpos.mpr (mul_nonneg (hb0 z hz) (ha0 _ ((G.extreme i).subset hy)))
  · change a z * b x - b z * a x ≠ 0
    rw [hb _ hx, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero h hax.ne')

variable {c : Set (Space n) → Space n}

theorem choose_flag (hc : Chooses c P) (F : FullFlagWithTop P) (i : Fin (n+1)) :
    c (F.faces i) ∈ F.faces i :=
  hc ⟨F.faces i,F.convex i,F.extreme i⟩ (F.nonempty i)

private theorem sep_prefix (hp : IsFinitePolytope P) (hc : Chooses c P)
    (F G : FullFlagWithTop P) (i : Fin (n+1))
    (he : F.faces i = G.faces i) (hd : ∃ j ≤ i, F.faces j ≠ G.faces j) :
    ∃ f : Form n, (∀ j ≤ i, 0 ≤ f (c (F.faces j))) ∧
    (∀ j ≤ i, f (c (G.faces j)) ≤ 0) ∧ ∃ x ∈ F.faces i, f x ≠ 0 := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨j,hj,d⟩ := hd
    obtain rfl := le_antisymm hj (Fin.zero_le j)
    exact False.elim (d he)
  | succ i ih =>
    have val1 : i.succ.val = i.val + 1 := rfl
    have val2 : i.castSucc.val = i.val := rfl
    let z := c (F.faces i.succ)
    have hz : z ∈ P := (F.extreme i.succ).subset (choose_flag hc F _)
    suffices ∃ f : Form n, f z = 0 ∧
        (∀ j ≤ i.castSucc, 0 ≤ f (c (F.faces j))) ∧
        (∀ j ≤ i.castSucc, f (c (G.faces j)) ≤ 0) ∧
        ∃ x ∈ F.faces i.succ, f x ≠ 0 by
      obtain ⟨f,hz0,ha,hb,hn⟩ := this
      refine ⟨f, ?_, ?_, hn⟩
      · intro j hj
        rcases eq_or_lt_of_le hj with rfl | h
        · exact hz0.ge
        exact ha _ (by omega)
      · intro j hj
        rcases eq_or_lt_of_le hj with rfl | h
        · rw [← he]
          exact hz0.le
        exact hb _ (by omega)
    have ha (j : Fin (n+1)) (hj : j ≤ i.castSucc) :
        c (F.faces j) ∈ F.faces i.castSucc :=
      F.chain.monotone hj (choose_flag hc F j)
    have hb (j : Fin (n+1)) (hj : j ≤ i.castSucc) :
        c (G.faces j) ∈ G.faces i.castSucc :=
      G.chain.monotone hj (choose_flag hc G j)
    have hlt : F.faces i.castSucc ⊂ F.faces i.succ := F.chain (by omega)
    by_cases hh : F.faces i.castSucc = G.faces i.castSucc
    · obtain ⟨j,hj,hj'⟩ := hd
      have hjn : j ≠ i.succ := by rintro rfl; exact hj' he
      obtain ⟨f,hf,hg,x,hx,hx'⟩ := ih hh ⟨j, by omega, hj'⟩
      obtain ⟨a,ha0,ha'⟩ := flag_slack hp F i.castSucc
      have hb0 j hj := ha0 _ (show c (G.faces j) ∈ F.faces i.castSucc by rw [hh]; exact hb j hj)
      by_cases haz : a z = 0
      · obtain ⟨y,hy,hyn⟩ := Set.exists_of_ssubset hlt
        exact ⟨a,haz,fun j hj => (ha0 _ (ha j hj)).ge, fun j hj => (hb0 j hj).le,
          y, hy, (ha' _ ((F.extreme _).subset hy) hyn).ne'⟩
      refine ⟨f - (f z / a z) • a, ?_, ?_, ?_, x, hlt.1 hx, ?_⟩
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ haz).symm
      · intro k hk
        simpa [ha0 _ (ha k hk)] using hf k hk
      · intro k hk
        simpa [hb0 k hk] using hg k hk
      · simpa [ha0 _ hx] using hx'
    · obtain ⟨f,h0,h1,h2,x,hx,hx'⟩ := separate_at hp hh hz
      refine ⟨f,h0,fun j hj => h1 _ (ha j hj),fun j hj => h2 _ (hb j hj),x,?_,hx'⟩
      rcases hx with hx | hx
      · exact hlt.1 hx
      rw [he]
      exact G.chain.monotone (by omega : i.castSucc ≤ i.succ) hx

theorem coneOn_aedisjoint (hp : IsFinitePolytope P) (hc : Chooses c P)
    {F G : FullFlagWithTop P} (h : F ≠ G) :
    AEDisjoint volume (coneOn c F) (coneOn c G) := by
  have hn : ∃ j ≤ Fin.last n, F.faces j ≠ G.faces j := by
    by_contra! h'
    exact h (fullFlagWithTop_ext (funext fun j => h' j (Fin.le_last _)))
  obtain ⟨f, hf, hg, x, _, hx⟩ :=
    sep_prefix hp hc F G (Fin.last n) (F.top.trans G.top.symm) hn
  have hf' : coneOn c F ⊆ f ⁻¹' Ici 0 := by
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage f)
    rintro _ ⟨i,rfl⟩
    exact hf _ (Fin.le_last i)
  have hg' : coneOn c G ⊆ f ⁻¹' Iic 0 := by
    apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage f)
    rintro _ ⟨i,rfl⟩
    exact hg _ (Fin.le_last i)
  let S := AffineSubspace.comap f (AffineSubspace.mk' (0 : ℝ) ⊥)
  have hs (y : Space n) : y ∈ S ↔ f y = 0 := by simp [S, AffineSubspace.mem_mk']
  have hne : S ≠ ⊤ := fun h' => hx ((hs x).mp (by rw [h']; trivial))
  exact measure_mono_null (t := (S : Set (Space n)))
    (fun y hy => (hs y).mpr (le_antisymm (hg' hy.2) (hf' hy.1)))
    (Measure.addHaar_affineSubspace volume S hne)

/-- Exact division into flag simplices even if some have volume zero. -/
theorem volume_flag_cover [Fintype (FullFlagWithTop P)]
    (hp : IsFinitePolytope P) (hc : Chooses c P) :
    volume P = ∑ F : FullFlagWithTop P, volume (coneOn c F) := by
  have hcv : Convex ℝ P := by
    obtain ⟨s,rfl⟩ := hp
    exact convex_convexHull ℝ _
  have he : volume P = volume (⋃ F : FullFlagWithTop P, coneOn c F) :=
    le_antisymm (measure_mono_ae (ae_coneOn c hp hcv hc))
      (measure_mono (iUnion_subset (coneOn_subset c hc)))
  rw [he, measure_iUnion₀, tsum_fintype]
  · exact fun _ _ h => coneOn_aedisjoint hp hc h
  · exact fun _ => (convex_convexHull ℝ _).nullMeasurableSet volume

end Kalai.Winter
