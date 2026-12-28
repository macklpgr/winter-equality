import Kalai.WinterBase

/-!
# Flag cones for arbitrary centers

Centers may be vertices. Short chains have null volume in the ambient space.
The radial extension works also when the center lies on the boundary.
-/

noncomputable section
open Set Funk MeasureTheory Topology
namespace Kalai.Winter

variable {n : ℕ} {X P : Set (Space n)}

/-- Extend a segment to the relative frontier, from any starting point. -/
theorem radial_end (hc : IsCompact X) {p x : Space n}
    (hp : p ∈ X) (hx : x ∈ X) (hxp : x ≠ p) :
    ∃ y ∈ intrinsicFrontier ℝ X, x ∈ segment ℝ p y := by
  let l : ℝ → Space n := fun t => t • (x - p) + p
  have he : IsClosedEmbedding l := by
    let f := LinearMap.toSpanSingleton ℝ (Space n) (x - p)
    have hi : Function.Injective f := smul_left_injective ℝ (sub_ne_zero.mpr hxp)
    exact (Homeomorph.addRight p).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi))
  have hm : (1 : ℝ) ∈ (l ⁻¹' X) ∩ Ici 1 :=
    ⟨by simpa [l] using hx, mem_Ici.mpr le_rfl⟩
  obtain ⟨t, ht, hmax⟩ := ((he.isCompact_preimage hc).inter_right isClosed_Ici).exists_isMaxOn
    ⟨1,hm⟩ continuous_id.continuousOn
  have ht1 : 1 ≤ t := ht.2
  let a : ℝ → affineSpan ℝ X := fun r => ⟨l r,
    (affineSpan ℝ X).smul_vsub_vadd_mem r (subset_affineSpan ℝ X hx)
      (subset_affineSpan ℝ X hp) (subset_affineSpan ℝ X hp)⟩
  refine ⟨l t, ⟨a t, ⟨subset_closure ht.1, ?_⟩, rfl⟩, ?_⟩
  · intro h
    have htend : Filter.Tendsto a (𝓝[>] t) (𝓝 (a t)) :=
      (Continuous.subtype_mk he.continuous _).continuousAt.continuousWithinAt
    have hn : ∀ᶠ r in 𝓝[>] t, l r ∈ X :=
      htend.eventually_mem (mem_interior_iff_mem_nhds.mp h)
    obtain ⟨r, hr, htr⟩ := (hn.and self_mem_nhdsWithin).exists
    exact not_lt_of_ge (show r ≤ t from hmax ⟨hr, ht1.trans (le_of_lt htr)⟩) htr
  · have hp' : 0 < t := zero_lt_one.trans_le ht1
    refine ⟨1 - t⁻¹, t⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ ht1),
      by positivity, by ring, ?_⟩
    dsimp [l]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hp'.ne']
    module

variable (c : Set (Space n) → Space n)

def coneOn (F : FullFlagWithTop P) : Set (Space n) :=
  convexHull ℝ (range (c ∘ F.faces))

def Chooses (P : Set (Space n)) : Prop :=
  ∀ F : PolytopeFace P, F.val.Nonempty → c F.val ∈ F.val

theorem coneOn_subset (hc : Chooses c P) (F : FullFlagWithTop P) :
    coneOn c F ⊆ P := by
  have cv : Convex ℝ P := F.top ▸ F.convex (Fin.last n)
  apply convexHull_min _ cv
  rintro _ ⟨i, rfl⟩
  exact (F.extreme i).subset (hc ⟨F.faces i,F.convex i,F.extreme i⟩ (F.nonempty i))

/- The chain construction and the removal of short chains below adapt
K. Kitamura's Funk/FaceChainCover.lean and Funk/FlagSimplexCover.lean
(Apache-2.0, see ThirdParty). We allow arbitrary centers in all faces and
do not assume symmetry. -/
def onChain (s : Finset (PolytopeFace P)) : Set (Space n) :=
  convexHull ℝ ((fun F : PolytopeFace P => c F.val) '' (s : Set (PolytopeFace P)))

theorem onChain_mono {s t : Finset (PolytopeFace P)} (h : s ⊆ t) :
    onChain c s ⊆ onChain c t :=
  convexHull_mono (Set.image_mono h)

theorem center_onChain {s : Finset (PolytopeFace P)} {F : PolytopeFace P} (h : F ∈ s) :
    c F.val ∈ onChain c s :=
  subset_convexHull ℝ _ ⟨F, h, rfl⟩

theorem face_onChain
    (hp : IsFinitePolytope P) (hc : Chooses c P)
    (F : PolytopeFace P) (hn : F.val.Nonempty) {x : Space n} (hx : x ∈ F.val) :
    ∃ s : Finset (PolytopeFace P), IsFaceChain s ∧ F ∈ s ∧
      (∀ G ∈ s, G.val ⊆ F.val) ∧ x ∈ onChain c s := by
  classical
  suffices ∀ d : ℕ, ∀ F : PolytopeFace P,
      Module.finrank ℝ (affineSpan ℝ F.val).direction = d →
      F.val.Nonempty → ∀ x ∈ F.val,
      ∃ s : Finset (PolytopeFace P), IsFaceChain s ∧ F ∈ s ∧
        (∀ G ∈ s, G.val ⊆ F.val) ∧ x ∈ onChain c s from
    this _ F rfl hn x hx
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro F hd hn x hx
    by_cases hxc : x = c F.val
    · refine ⟨{F}, ⟨?_, ?_⟩, by simp, ?_, ?_⟩
      · intro G hG
        simpa only [Finset.mem_singleton.mp hG] using hn
      · intro G hG H hH hne
        exact False.elim (hne ((Finset.mem_singleton.mp hG).trans (Finset.mem_singleton.mp hH).symm))
      · intro G hG
        exact (Finset.mem_singleton.mp hG) ▸ Set.Subset.rfl
      · rw [hxc]
        exact center_onChain c (by simp)
    · obtain ⟨y, hyb, hxy⟩ := radial_end (polytopeFace_isCompact hp F) (hc F hn) hx hxc
      obtain ⟨G, hnG, hsG, hdG, hyG⟩ := face_intrinsicFrontier_mem_smallerFace hp F hn hyb
      obtain ⟨s, hs, hGs, hsub, hy⟩ := ih _ (hd ▸ hdG) G rfl hnG y hyG
      have hGF : ∀ H ∈ s, H.val ⊂ F.val := fun H hH => lt_of_le_of_lt (hsub H hH) hsG
      refine ⟨insert F s, ⟨?_, ?_⟩, by simp, ?_, ?_⟩
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hHs
        · exact hn
        · exact hs.1 H hHs
      · intro H hH K hK hne
        rcases Finset.mem_insert.mp hH with rfl | hHs
        · rcases Finset.mem_insert.mp hK with rfl | hKs
          · exact False.elim (hne rfl)
          · exact Or.inr (hGF K hKs)
        · rcases Finset.mem_insert.mp hK with rfl | hKs
          · exact Or.inl (hGF H hHs)
          · exact hs.2 H hHs K hKs hne
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hHs
        · exact Set.Subset.rfl
        · exact (hGF H hHs).subset
      · exact (convex_convexHull ℝ _).segment_subset
          (center_onChain c (by simp))
          (onChain_mono c (Finset.subset_insert F s) hy) hxy

theorem short_null
    (s : Finset (PolytopeFace P)) (hs : s.card ≤ n) : volume (onChain c s) = 0 := by
  have hA : affineSpan ℝ ((fun F : PolytopeFace P => c F.val) '' (s : Set (PolytopeFace P))) ≠ ⊤ :=
    affineSpan_image_ne_top_of_encard_le_finrank ℝ
      (by simpa only [Set.encard_coe_eq_coe_finsetCard, Module.finrank_fin_fun] using (show (s.card : ℕ∞) ≤ n from by exact_mod_cast hs))
      (fun F : PolytopeFace P => c F.val)
  exact measure_mono_null (convexHull_subset_affineSpan (𝕜 := ℝ) _)
    (Measure.addHaar_affineSubspace volume _ hA)

theorem onChain_full
    (s : Finset (PolytopeFace P)) (hs : IsFaceChain s) (hc : s.card = n + 1) :
    onChain c s = coneOn c (chainFullFlag s hs hc) := by
  unfold onChain coneOn
  congr 1
  ext x
  constructor
  · rintro ⟨F, hF, rfl⟩
    let F' : s := ⟨F, hF⟩
    refine ⟨fullChainRankEquiv s hs hc F', ?_⟩
    change c (((fullChainRankEquiv s hs hc).symm
      (fullChainRankEquiv s hs hc F')).val.val) = c F.val
    rw [Equiv.symm_apply_apply]
  · rintro ⟨i, rfl⟩
    exact ⟨((fullChainRankEquiv s hs hc).symm i).val,
      ((fullChainRankEquiv s hs hc).symm i).property, rfl⟩

/-- Actual complete flags cover almost every point of the actual polytope, with no cover input. -/
theorem ae_coneOn
    (hp : IsFinitePolytope P) (cv : Convex ℝ P) (hc : Chooses c P) :
    ∀ᵐ x ∂volume, x ∈ P → x ∈ ⋃ F : FullFlagWithTop P, coneOn c F := by
  classical
  let : Finite {s : Finset (PolytopeFace P) // IsFaceChain s} := faceChain_finite hp
  have hall : ∀ᵐ x ∂volume, ∀ s : {s : Finset (PolytopeFace P) // IsFaceChain s},
      s.val.card ≤ n → x ∉ onChain c s.val := by
    apply ae_all_iff.mpr
    intro s
    by_cases hcard : s.val.card ≤ n
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (short_null c s.val hcard)] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hcard h))
  filter_upwards [hall] with x hall
  intro hx
  obtain ⟨s₀, hs, _, _, hxs⟩ := face_onChain c hp hc ⟨P, cv, IsExtreme.rfl⟩ ⟨x,hx⟩ hx
  let s : {s : Finset (PolytopeFace P) // IsFaceChain s} := ⟨s₀, hs⟩
  have hcard : s.val.card = n + 1 := by
    have hle := faceChain_card_le s.property
    have hnle : ¬ s.val.card ≤ n := fun h => hall s h hxs
    omega
  exact Set.mem_iUnion.mpr ⟨chainFullFlag s.val s.property hcard,
    (onChain_full c s.val s.property hcard) ▸ hxs⟩

end Kalai.Winter
