import Kalai.WinterSeparate
import Funk.SimplexCertificate

/-!
# Consecutive differences and simplex volume
-/

noncomputable section
open Set Funk MeasureTheory Matrix
open scoped ENNReal Pointwise
namespace Kalai.Winter

variable {n : ℕ} {P : Set (Space n)}

theorem telescope (f : Fin (n+1) → ℝ) :
    ∑ j : Fin n, (f j.castSucc - f j.succ) = f 0 - f (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

theorem tail_telescope (f : Fin (n+1) → ℝ) (i : Fin n) :
    ∑ j : Fin n, (if i ≤ j then (1 : ℝ) else 0) * (f j.castSucc - f j.succ)
      = f i.castSucc - f (Fin.last n) := by
  have h := telescope (fun k => f (max i.castSucc k))
  rw [max_eq_left (Fin.zero_le _), max_eq_right (Fin.le_last _)] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i ≤ j
  · have h1 : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr e
    have h2 : i.castSucc ≤ j.succ := h1.trans Fin.castSucc_lt_succ.le
    rw [ite_eq_left e, one_mul, max_eq_right h1, max_eq_right h2]
  · have h1 : j.succ ≤ i.castSucc := (show j.val + 1 ≤ i.val from lt_of_not_ge e)
    have h2 : j.castSucc ≤ i.castSucc := Fin.castSucc_lt_succ.le.trans h1
    rw [ite_eq_right e, zero_mul, max_eq_left h1, max_eq_left h2, sub_self]

def edgeMatrix (p : Fin (n+1) → Space n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i => p i.castSucc - p i.succ

def fromTop (p : Fin (n+1) → Space n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i => p i.castSucc - p (Fin.last n)

theorem det_edgeMatrix (p : Fin (n+1) → Space n) :
    (edgeMatrix p).det = (fromTop p).det := by
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j => if i ≤ j then 1 else 0
  have ht : U.IsUpperTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr hij)
  have hd : U.det = 1 := by simp [Matrix.det_of_isUpperTriangular ht, U]
  have hm : U * edgeMatrix p = fromTop p := by
    ext i k
    exact tail_telescope (fun j => p j k) i
  rw [← hm, Matrix.det_mul, hd, one_mul]

theorem volume_edgeMatrix (p : Fin (n+1) → Space n) :
    volume (convexHull ℝ (range p)) =
      ENNReal.ofReal (|(edgeMatrix p).det| / (n.factorial : ℝ)) := by
  rw [det_edgeMatrix, ← volume_rowSimplex]
  have h : -(p (Fin.last n)) +ᵥ range p = insert (0 : Space n) (range (fromTop p)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨i,rfl⟩, rfl⟩
      cases i using Fin.lastCases with
      | last => exact Or.inl (neg_add_cancel _)
      | cast i =>
        refine Or.inr ⟨i, ?_⟩
        change p i.castSucc - p (Fin.last n) = -p (Fin.last n) + p i.castSucc
        abel
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨_, ⟨Fin.last n,rfl⟩, neg_add_cancel _⟩
      · refine ⟨_, ⟨i.castSucc,rfl⟩, ?_⟩
        change -p (Fin.last n) + p i.castSucc = p i.castSucc - p (Fin.last n)
        abel
  rw [rowSimplex, ← h, convexHull_vadd, measure_vadd]

/-- On a region with common minimizing points the determinant rescales
the region by the factor coming from its flag simplex. -/
theorem drop_region_volume (c : Set (Space n) → Space n)
    (D : Set (Space n)) (F : FullFlagWithTop P)
    (hm : ∀ u ∈ D, ∀ i, low (F.faces i) u = c (F.faces i) ⬝ᵥ u) :
    volume (drops F '' D) =
      n.factorial * volume (coneOn c F) * volume D := by
  let p := c ∘ F.faces
  have he : drops F '' D = ((edgeMatrix p).mulVecLin) '' D := by
    apply Set.EqOn.image_eq
    intro u hu
    ext i
    rw [Matrix.mulVecLin_apply]
    change low (F.faces i.castSucc) u - low (F.faces i.succ) u =
      (p i.castSucc - p i.succ) ⬝ᵥ u
    rw [sub_dotProduct, hm u hu _, hm u hu _]
    rfl
  rw [he, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, coneOn, volume_edgeMatrix,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel (by exact_mod_cast n.factorial_ne_zero) (by simp)]

end Kalai.Winter
