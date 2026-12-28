import Kalai.Drops
import Kalai.WinterChamber

/-!
# The exact drop-image formula

An equality case fills the open simplex for each flag. All measures use
ordinary Lebesgue volume on the space of real coordinate vectors.
-/

noncomputable section
open Set Funk MeasureTheory
open scoped ENNReal Pointwise
namespace Kalai.Winter

variable {n : ℕ} {P : Set (Space n)} {V : Set (Space n)}

theorem finiteFlags (hp : IsFinitePolytope P) :
    Finite (FullFlagWithTop P) := by
  let : Finite (PolytopeFace P) := polytopeFace_finite hp
  let f : FullFlagWithTop P → Fin (n+1) → PolytopeFace P :=
    fun F i => ⟨F.faces i,F.convex i,F.extreme i⟩
  exact Finite.of_injective f fun _ _ h =>
    fullFlagWithTop_ext (funext fun i => congrArg Subtype.val (congrFun h i))

theorem chamber_sum [Fintype (Selector P V)]
    (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (hv : V.Finite) (hP : P = convexHull ℝ V) (F : FullFlagWithTop P) :
    volume (drops F '' widthBall P) =
      ∑ s : Selector P V, n.factorial * volume (coneOn (pointOf s) F) * volume (chamber s) := by
  rw [chamber_union hv hP, image_iUnion, measure_iUnion₀, tsum_fintype]
  · exact Finset.sum_congr rfl fun s _ =>
      drop_region_volume _ (chamber s) F (chamber_low hp s F)
  · exact fun _ _ h => drop_image_aedisjoint hp F h
  · exact fun s => (drop_image_compact hp hi s F).measurableSet.nullMeasurableSet

/-- Winter's Jacobian computation in a form that includes equality. -/
theorem volume_identity [Fintype (FullFlagWithTop P)] (hp : IsFinitePolytope P)
    (hi : (interior P).Nonempty) :
    (n.factorial : ℝ≥0∞) * volume P * volume (widthBall P) =
      ∑ F : FullFlagWithTop P, volume (drops F '' widthBall P) := by
  obtain ⟨V,hV⟩ := hp
  have hp : IsFinitePolytope P := ⟨V,hV⟩
  let : Finite (Selector P (↑V)) := finiteSelector hp V.finite_toSet
  let : Fintype (Selector P (↑V)) := Fintype.ofFinite _
  have hq : volume (widthBall P) = ∑ s : Selector P (↑V), volume (chamber s) := by
    rw [chamber_union V.finite_toSet hV, measure_iUnion₀, tsum_fintype]
    · exact fun _ _ h => chamber_aedisjoint h
    · exact fun s => (chamber_compact hp hi s).measurableSet.nullMeasurableSet
  simp_rw [chamber_sum hp hi V.finite_toSet hV]
  rw [Finset.sum_comm, hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [volume_flag_cover hp (chooses_pointOf s), Finset.mul_sum, Finset.sum_mul]

theorem compact_drop_image (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (F : FullFlagWithTop P) : IsCompact (drops F '' widthBall P) := by
  obtain ⟨V,hV⟩ := hp
  have hp : IsFinitePolytope P := ⟨V,hV⟩
  let : Finite (Selector P (↑V)) := finiteSelector hp V.finite_toSet
  rw [chamber_union V.finite_toSet hV, image_iUnion]
  exact isCompact_iUnion fun s => drop_image_compact hp hi s F

theorem drop_subset (hp : IsFinitePolytope P) (F : FullFlagWithTop P) :
    drops F '' widthBall P ⊆ solidSimplex n 1 := by
  rintro a ⟨u, hu, rfl⟩
  refine ⟨drops_nonneg hp F u, ?_⟩
  have he : ∑ i, drops F u i = low (F.faces 0) u - low (F.faces (Fin.last n)) u :=
    telescope (fun j => low (F.faces j) u)
  rw [he, F.top]
  obtain ⟨x,hx,hlo⟩ := low_attains (finitePolytope_isCompact hp)
    (F.nonempty 0 |>.mono (F.extreme 0).subset) u
  rw [hlo]
  obtain ⟨y,hy⟩ := F.nonempty 0
  have hc : IsCompact (F.faces 0) := polytopeFace_isCompact hp ⟨_,F.convex _,F.extreme _⟩
  exact (sub_le_sub (low_le hc hy u) le_rfl).trans (hu y ((F.extreme 0).subset hy) x hx)

theorem sum_one_null (n : ℕ) : volume {a : Space n | ∑ i, a i = 1} = 0 := by
  let l := (dotProductBilin ℝ ℝ (1 : Space n)).toAffineMap
  let S := AffineSubspace.comap l (AffineSubspace.mk' (1 : ℝ) ⊥)
  have hs (y : Space n) : y ∈ S ↔ ∑ i, y i = 1 := by
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_mk']
    change ((1 : Space n) ⬝ᵥ y - 1 ∈ (⊥ : Submodule ℝ ℝ)) ↔ _
    simp [dotProduct, sub_eq_zero]
  have hn : S ≠ ⊤ := by
    intro h
    have h0 := (hs 0).mp (by rw [h]; trivial)
    simp at h0
  exact measure_mono_null (t := (S : Set (Space n))) (fun y hy => (hs y).mpr hy)
    (Measure.addHaar_affineSubspace volume S hn)

theorem drops_open (n : ℕ) : IsOpen (openDrops n) := by
  have hi : IsOpen {a : Space n | ∀ i, 0 < a i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact hi.inter (isOpen_lt (by fun_prop : Continuous (fun a : Space n => ∑ i, a i))
    continuous_const)

theorem openDrops_subset (n : ℕ) : openDrops n ⊆ solidSimplex n 1 :=
  fun _ h => ⟨fun i => (h.1 i).le,h.2.le⟩

theorem openDrops_ae (n : ℕ) : solidSimplex n 1 ≤ᵐ[volume] openDrops n := by
  rw [ae_subset]
  refine measure_mono_null (t := (⋃ i : Fin n, {a : Space n | a i = 0}) ∪
      {a : Space n | ∑ i, a i = 1}) ?_
    (measure_union_null (measure_iUnion_null vanishing_coordinate) (sum_one_null _))
  intro a ha
  by_cases h : ∀ i, 0 < a i
  · exact Or.inr (le_antisymm ha.1.2 (le_of_not_gt fun h' => ha.2 ⟨h,h'⟩))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact Or.inl (mem_iUnion.mpr ⟨i,le_antisymm hi (ha.1.1 i)⟩)

theorem full_measure_iff {D : Set (Space n)} (hd : IsCompact D)
    (hh : D ⊆ solidSimplex n 1) :
    volume D = volume (solidSimplex n 1) ↔ openDrops n ⊆ D := by
  constructor
  · intro h
    have hfin : volume (solidSimplex n 1) ≠ ∞ := by
      rw [volume_solidSimplex _ zero_le_one]
      exact ENNReal.ofReal_ne_top
    have he := ae_eq_of_subset_of_measure_ge hh h.ge hd.measurableSet.nullMeasurableSet hfin
    apply subset_closed_of_ae_cover _ hd.isClosed
    · filter_upwards [he] with x hx
      intro hx'
      exact hx.mpr (openDrops_subset n hx')
    · rw [(drops_open n).interior_eq]
      exact subset_closure
  · intro h
    exact le_antisymm (measure_mono hh)
      ((measure_mono_ae (openDrops_ae n)).trans (measure_mono h))

/-- Product volumes below are in ordinary real units. -/
def fillRatio (F : FullFlagWithTop P) : ℝ :=
  n.factorial * (volume (drops F '' widthBall P)).toReal

theorem simplex_unit (n : ℕ) :
    (n.factorial : ℝ) * (volume (solidSimplex n 1)).toReal = 1 := by
  rw [volume_solidSimplex n zero_le_one, one_pow, ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem fillRatio_le (hp : IsFinitePolytope P)
    (F : FullFlagWithTop P) : fillRatio F ≤ 1 := by
  rw [fillRatio, ← simplex_unit n]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ENNReal.toReal_mono (by rw [volume_solidSimplex n zero_le_one]; simp)
    (measure_mono (drop_subset hp F))

theorem fillRatio_eq (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (F : FullFlagWithTop P) :
    fillRatio F = 1 ↔ openDrops n ⊆ drops F '' widthBall P := by
  have hc := compact_drop_image hp hi F
  rw [fillRatio, ← simplex_unit n, mul_right_inj' (by positivity),
    ENNReal.toReal_eq_toReal_iff' hc.measure_lt_top.ne
      (by rw [volume_solidSimplex n zero_le_one]; simp)]
  exact full_measure_iff hc (drop_subset hp F)

theorem sum_fillRatio [Fintype (FullFlagWithTop P)] (hp : IsFinitePolytope P)
    (hi : (interior P).Nonempty) :
    (volume P).toReal * (volume (coordinatePolar (P - P))).toReal *
      (n.factorial : ℝ)^2 = ∑ F : FullFlagWithTop P, fillRatio F := by
  have hr := congrArg ENNReal.toReal (volume_identity hp hi)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun F _ => (compact_drop_image hp hi F).measure_lt_top.ne)] at hr
  simp only [fillRatio, ← Finset.mul_sum]
  rw [← hr, widthBall_eq]
  ring

private theorem sum_units [Fintype (FullFlagWithTop P)] :
    ∑ _F : FullFlagWithTop P, (1 : ℝ) = Nat.card (FullFlagWithTop P) := by
  simp [Nat.card_eq_fintype_card]

/-- Winter's sharp estimate, on the actual difference body in its full dimension. -/
theorem inequality (hp : IsFinitePolytope P) (hi : (interior P).Nonempty) :
    (volume P).toReal * (volume (coordinatePolar (P - P))).toReal ≤
      (Nat.card (FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 := by
  let : Finite (FullFlagWithTop P) := finiteFlags hp
  let : Fintype (FullFlagWithTop P) := Fintype.ofFinite _
  rw [le_div_iff₀ (by positivity), sum_fillRatio hp hi, ← sum_units]
  exact Finset.sum_le_sum fun F _ => fillRatio_le hp F

/-- Section criterion for the equality cases of Winter's inequality. -/
theorem equality_iff_sections (hp : IsFinitePolytope P) (hi : (interior P).Nonempty) :
    (volume P).toReal * (volume (coordinatePolar (P - P))).toReal =
      (Nat.card (FullFlagWithTop P) : ℝ) / (n.factorial : ℝ)^2 ↔ Heights.Sections P := by
  let : Finite (FullFlagWithTop P) := finiteFlags hp
  let : Fintype (FullFlagWithTop P) := Fintype.ofFinite _
  rw [eq_div_iff (by positivity), sum_fillRatio hp hi, ← sum_units,
    Finset.sum_eq_sum_iff_of_le (fun F _ => fillRatio_le hp F), sections_iff_fill hp hi]
  simp only [Fills, Finset.mem_univ, forall_const, fillRatio_eq hp hi]

end Kalai.Winter
