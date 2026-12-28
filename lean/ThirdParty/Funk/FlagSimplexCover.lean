-- From KitaKen1/funk-volume-kalai-flags, revision 4e019e44 (Apache-2.0). Changed here: only the
-- declarations needed for this proof are kept, with the imports they need.
import Funk.FaceChainCover
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A.e. and pointwise coverage by genuine complete flag simplices. Pointwise chains may
skip dimensions; all short-chain simplices are discarded as ambient-null.
This avoids codimension-one face extensions and relative cone-nullity transport. -/

open Set MeasureTheory

namespace Funk
noncomputable section

theorem face_rank_le_ambient {n : ℕ} {P : Set (Space n)} (F : PolytopeFace P) :
    Module.finrank ℝ (affineSpan ℝ F.val).direction ≤ n := by
  simpa only [Module.finrank_fin_fun] using
    Submodule.finrank_le (affineSpan ℝ F.val).direction

def chainRank {n : ℕ} {P : Set (Space n)} (s : Finset (PolytopeFace P))
    (F : s) : Fin (n + 1) :=
  ⟨Module.finrank ℝ (affineSpan ℝ F.val.val).direction,
    Nat.lt_succ_of_le (face_rank_le_ambient F.val)⟩

theorem chainRank_injective {n : ℕ} {P : Set (Space n)}
    {s : Finset (PolytopeFace P)} (hs : IsFaceChain s) : Function.Injective (chainRank s) := by
  intro F G h
  apply Subtype.ext
  by_contra hne
  have hd := congrArg Fin.val h
  rcases hs.2 F.val F.property G.val G.property hne with hFG | hGF
  · have hlt := face_dimension_lt_of_ssubset F.val G.val (hs.1 F.val F.property) hFG
    exact hlt.ne hd
  · have hlt := face_dimension_lt_of_ssubset G.val F.val (hs.1 G.val G.property) hGF
    exact hlt.ne hd.symm

theorem faceChain_card_le {n : ℕ} {P : Set (Space n)}
    {s : Finset (PolytopeFace P)} (hs : IsFaceChain s) : s.card ≤ n + 1 := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective (chainRank s) (chainRank_injective hs)

theorem faceChain_ssubset_of_rank_lt {n : ℕ} {P : Set (Space n)}
    {s : Finset (PolytopeFace P)} (hs : IsFaceChain s)
    {F G : PolytopeFace P} (hF : F ∈ s) (hG : G ∈ s)
    (hd : Module.finrank ℝ (affineSpan ℝ F.val).direction <
      Module.finrank ℝ (affineSpan ℝ G.val).direction) : F.val ⊂ G.val := by
  have hne : F ≠ G := by
    intro h
    subst G
    exact (lt_irrefl _) hd
  rcases hs.2 F hF G hG hne with hFG | hGF
  · exact hFG
  · exact False.elim (lt_asymm hd (face_dimension_lt_of_ssubset G F (hs.1 G hG) hGF))

def fullChainRankEquiv {n : ℕ} {P : Set (Space n)} (s : Finset (PolytopeFace P))
    (hs : IsFaceChain s) (hc : s.card = n + 1) : s ≃ Fin (n + 1) :=
  Equiv.ofBijective (chainRank s) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨chainRank_injective hs, by simpa only [Fintype.card_coe, Fintype.card_fin] using hc⟩)

theorem fullChainRankEquiv_dimension {n : ℕ} {P : Set (Space n)}
    (s : Finset (PolytopeFace P)) (hs : IsFaceChain s) (hc : s.card = n + 1)
    (i : Fin (n + 1)) :
    Module.finrank ℝ (affineSpan ℝ ((fullChainRankEquiv s hs hc).symm i).val.val).direction = i.val :=
  congrArg Fin.val ((fullChainRankEquiv s hs hc).apply_symm_apply i)

/-- Sorting a maximal-length actual chain by rank gives the frozen geometric flag type. -/
def chainFullFlag {n : ℕ} {P : Set (Space n)} (s : Finset (PolytopeFace P))
    (hs : IsFaceChain s) (hc : s.card = n + 1) : FullFlagWithTop P where
  faces i := ((fullChainRankEquiv s hs hc).symm i).val.val
  nonempty i := hs.1 _ ((fullChainRankEquiv s hs hc).symm i).property
  convex i := ((fullChainRankEquiv s hs hc).symm i).val.property.1
  extreme i := ((fullChainRankEquiv s hs hc).symm i).val.property.2
  dimension := fullChainRankEquiv_dimension s hs hc
  chain := by
    intro i j hij
    apply faceChain_ssubset_of_rank_lt hs
      ((fullChainRankEquiv s hs hc).symm i).property
      ((fullChainRankEquiv s hs hc).symm j).property
    rw [fullChainRankEquiv_dimension, fullChainRankEquiv_dimension]
    exact hij
  top := face_eq_of_full_dimension
    ((fullChainRankEquiv s hs hc).symm (Fin.last n)).val.property.1
    ((fullChainRankEquiv s hs hc).symm (Fin.last n)).val.property.2
    (hs.1 _ ((fullChainRankEquiv s hs hc).symm (Fin.last n)).property)
    (fullChainRankEquiv_dimension s hs hc (Fin.last n))

/-- A closed cover of a regular-closed domain upgrades from a.e. to pointwise coverage. -/
theorem subset_closed_of_ae_cover {n : ℕ} {D C : Set (Space n)}
    (hD : D ⊆ closure (interior D)) (hC : IsClosed C)
    (hae : D ≤ᵐ[volume] C) : D ⊆ C := by
  have hnull : volume (interior D ∩ Cᶜ) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hae] with x hx
    exact fun h => h.2 (hx (interior_subset h.1))
  have hempty : interior D ∩ Cᶜ = ∅ :=
    (isOpen_interior.inter hC.isOpen_compl).eq_empty_of_measure_zero hnull
  have hi : interior D ⊆ C := by
    intro x hx
    by_contra hn
    have hm : x ∈ interior D ∩ Cᶜ := ⟨hx, hn⟩
    rw [hempty] at hm
    exact hm
  exact hD.trans (closure_minimal hi hC)

end
end Funk
