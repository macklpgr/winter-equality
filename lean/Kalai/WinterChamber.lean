import Kalai.DropsInj
import Kalai.WinterMatrix

/-!
# Closed chambers indexed by systems of minimizing vertices

A tie between distinct generators lies in a Lebesgue null hyperplane.
No realizability test for a proposed system of minima is needed.
-/

noncomputable section
open Set Funk MeasureTheory Matrix
open scoped Classical Pointwise ENNReal
namespace Kalai.Winter

variable {n : ℕ} {P : Set (Space n)}

theorem widthBall_eq (P : Set (Space n)) : widthBall P = coordinatePolar (P - P) := by
  ext u
  constructor
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    rw [dotProduct_comm, sub_dotProduct]
    exact h x hx y hy
  · intro h x hx y hy
    rw [← sub_dotProduct, dotProduct_comm]
    exact h _ (sub_mem_sub hx hy)

theorem widthBall_compact (hp : IsFinitePolytope P) (hi : (interior P).Nonempty) :
    IsCompact (widthBall P) := by
  rw [widthBall_eq]
  have cv : Convex ℝ P := by
    obtain ⟨s,rfl⟩ := hp
    exact convex_convexHull ℝ _
  apply isCompact_coordinatePolar (cv.sub cv)
  obtain ⟨x,hx⟩ := hi
  exact interior_maximal (sub_subset_sub interior_subset interior_subset)
    isOpen_interior.sub_right ⟨x,hx,x,hx,sub_self _⟩

abbrev NonemptyFace (P : Set (Space n)) := {F : PolytopeFace P // F.val.Nonempty}
abbrev Selector (P V : Set (Space n)) :=
  (F : NonemptyFace P) → ↥(V ∩ F.val.val)

variable {V : Set (Space n)}

theorem finiteSelector (hp : IsFinitePolytope P) (hv : V.Finite) :
    Finite (Selector P V) := by
  let : Finite (PolytopeFace P) := polytopeFace_finite hp
  have : ∀ F : NonemptyFace P, Finite ↥(V ∩ F.val.val) :=
    fun _ => (hv.subset inter_subset_left).to_subtype
  unfold Selector
  infer_instance

def pointOf (s : Selector P V) (X : Set (Space n)) : Space n :=
  if h : X.Nonempty ∧ Convex ℝ X ∧ IsExtreme ℝ P X then
    (s ⟨⟨X,h.2⟩,h.1⟩).val else 0

theorem pointOf_eq (s : Selector P V) (F : NonemptyFace P) :
    pointOf s F.val.val = (s F).val :=
  dite_eq_left ⟨F.property,F.val.property⟩

theorem chooses_pointOf (s : Selector P V) : Chooses (pointOf s) P := by
  intro F hn
  rw [pointOf_eq s ⟨F,hn⟩]
  exact (s ⟨F,hn⟩).property.2

def chamber (s : Selector P V) : Set (Space n) :=
  widthBall P ∩ {u | ∀ F : NonemptyFace P, ∀ x ∈ F.val.val, (s F).val ⬝ᵥ u ≤ x ⬝ᵥ u}

theorem chamber_compact (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (s : Selector P V) : IsCompact (chamber s) := by
  apply (widthBall_compact hp hi).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

theorem chamber_union (hv : V.Finite) (hP : P = convexHull ℝ V) :
    widthBall P = ⋃ s : Selector P V, chamber s := by
  refine le_antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
  intro u hu
  have hm (F : NonemptyFace P) :
      ∃ v : ↥(V ∩ F.val.val), ∀ x ∈ F.val.val, v.val ⬝ᵥ u ≤ x ⬝ᵥ u := by
    have he : F.val.val = convexHull ℝ (V ∩ F.val.val) := by
      have hh : ∀ X, Convex ℝ X → IsExtreme ℝ P X → X = convexHull ℝ (V ∩ X) := by
        rw [hP]
        exact face_eq_convexHull_inter V
      exact hh _ F.val.property.1 F.val.property.2
    have hn : (V ∩ F.val.val).Nonempty :=
      convexHull_nonempty_iff.mp (he ▸ F.property)
    obtain ⟨v,hv0,hm⟩ := (hv.inter_of_left _).isCompact.exists_isMinOn hn
      ((continuous_const.dotProduct continuous_id : Continuous (fun x => u ⬝ᵥ x)).continuousOn)
    refine ⟨⟨v,hv0⟩, fun x hx => ?_⟩
    change v ⬝ᵥ u ≤ x ⬝ᵥ u
    rw [dotProduct_comm v, dotProduct_comm x]
    exact convexHull_min (s := V ∩ F.val.val) (fun _ hy => hm hy)
      ((convex_Ici (u ⬝ᵥ v)).linear_preimage (dotProductBilin ℝ ℝ u)) (he ▸ hx)
  choose s hs using hm
  exact mem_iUnion.mpr ⟨s,hu,hs⟩

theorem chamber_low (hp : IsFinitePolytope P) (s : Selector P V)
    (F : FullFlagWithTop P) (u : Space n) (hu : u ∈ chamber s) (i : Fin (n+1)) :
    low (F.faces i) u = pointOf s (F.faces i) ⬝ᵥ u := by
  let X : NonemptyFace P := ⟨⟨F.faces i,F.convex i,F.extreme i⟩, F.nonempty i⟩
  rw [show pointOf s (F.faces i) = (s X).val from pointOf_eq s X]
  exact low_eq (polytopeFace_isCompact hp X.val) (s X).property.2 (hu.2 X)

theorem chamber_aedisjoint {s t : Selector P V} (hst : s ≠ t) :
    AEDisjoint volume (chamber s) (chamber t) := by
  obtain ⟨F,hF⟩ := Function.ne_iff.mp hst
  let v := (s F).val - (t F).val
  let l := dotProductBilin ℝ ℝ v
  have hl : l.ker ≠ ⊤ := by
    intro h
    have h0 : v ⬝ᵥ v = 0 := LinearMap.mem_ker.mp (show v ∈ l.ker by rw [h]; trivial)
    exact hF (Subtype.ext (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)))
  refine measure_mono_null (t := (l.ker : Set (Space n))) ?_
    (Measure.addHaar_submodule volume l.ker hl)
  intro u hu
  change ((s F).val - (t F).val) ⬝ᵥ u = 0
  rw [sub_dotProduct]
  exact sub_eq_zero.mpr (le_antisymm (hu.1.2 F _ (t F).property.2)
    (hu.2.2 F _ (s F).property.2))

theorem chamber_linear (hp : IsFinitePolytope P) (s : Selector P V)
    (F : FullFlagWithTop P) :
    Set.EqOn (drops F) (edgeMatrix (pointOf s ∘ F.faces)).mulVecLin (chamber s) := by
  intro u hu
  ext i
  change low (F.faces i.castSucc) u - low (F.faces i.succ) u =
    (pointOf s (F.faces i.castSucc) - pointOf s (F.faces i.succ)) ⬝ᵥ u
  rw [sub_dotProduct, chamber_low hp s F u hu, chamber_low hp s F u hu]

theorem drop_image_compact (hp : IsFinitePolytope P) (hi : (interior P).Nonempty)
    (s : Selector P V) (F : FullFlagWithTop P) :
    IsCompact (drops F '' chamber s) := by
  rw [(chamber_linear hp s F).image_eq]
  exact (chamber_compact hp hi s).image (LinearMap.continuous_of_finiteDimensional _)

theorem drops_nonneg (hp : IsFinitePolytope P)
    (F : FullFlagWithTop P) (u : Space n) (i : Fin n) : 0 ≤ drops F u i := by
  have h : IsCompact (F.faces i.succ) :=
    polytopeFace_isCompact hp ⟨_,F.convex _,F.extreme _⟩
  exact sub_nonneg.mpr (le_low (F.nonempty _)
    fun _ hx => low_le h (F.chain.monotone Fin.castSucc_lt_succ.le hx) _)

theorem vanishing_coordinate (i : Fin n) :
    volume {a : Space n | a i = 0} = 0 := by
  let l := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  exact Measure.addHaar_submodule volume l.ker (by
    intro h
    have h0 := LinearMap.mem_ker.mp (show Pi.single i (1:ℝ) ∈ l.ker by rw [h]; trivial)
    simp [l] at h0)

theorem drop_image_aedisjoint (hp : IsFinitePolytope P) (F : FullFlagWithTop P)
    {s t : Selector P V} (hst : s ≠ t) :
    AEDisjoint volume (drops F '' chamber s) (drops F '' chamber t) := by
  have h0 : volume (drops F '' (chamber s ∩ chamber t)) = 0 := by
    rw [drop_region_volume (pointOf s) (chamber s ∩ chamber t) F (fun u hu => chamber_low hp s F u hu.1)]
    rw [show volume (chamber s ∩ chamber t) = 0 from chamber_aedisjoint hst, mul_zero]
  refine measure_mono_null (t := (⋃ i : Fin n, {a : Space n | a i = 0}) ∪
      (drops F '' (chamber s ∩ chamber t))) ?_
    (measure_union_null (measure_iUnion_null vanishing_coordinate) h0)
  rintro a ⟨⟨u,hu,rfl⟩,v,hv,he⟩
  by_cases h : ∀ i, 0 < drops F u i
  · have he' : u = v := drops_inj hp F h he.symm
    exact Or.inr ⟨u, ⟨hu, he'.symm ▸ hv⟩, rfl⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact Or.inl (mem_iUnion.mpr ⟨i,le_antisymm hi (drops_nonneg hp F u i)⟩)

end Kalai.Winter
