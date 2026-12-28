import Kalai.DropsChain

/-!
# Adapting a complete flag to an objective on a face

A lower part is chosen downwards by omitting a unique minimizing
generator, then the upper part is filled by arbitrary face covers.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Funk Kalai.Heights Kalai.Exposed
namespace Kalai.Winter

variable {n : ℕ} {ι : Type} [Fintype ι] (p : ι → Space n)

def Lower (u : Space n) (A B : Cell p) : Prop :=
  ∃ j ∈ B.val, ∀ i ∈ A.val, p j ⬝ᵥ u < p i ⬝ᵥ u

omit [Fintype ι] in
theorem nonempty_of_rank {X : Cell p} (h : 0 < rank (lift p) X) :
    X.val.Nonempty := by
  by_contra hm
  have he : X = ⊥ := Subtype.ext (not_nonempty_iff_eq_empty.mp hm)
  rw [he,Exposed.rank_bot (lift p)] at h
  exact lt_irrefl _ h

theorem descending (u : Space n) (hu : Function.Injective (fun i => p i ⬝ᵥ u))
    {Y : Cell p} (hy : 0 < rank (lift p) Y) :
    ∃ Z : Cell p, Z < Y ∧ rank (lift p) Y = rank (lift p) Z + 1 ∧ Lower p u Z Y := by
  obtain ⟨b,hb⟩ := min_index p Y (nonempty_of_rank p hy) (evalForm u 0)
  obtain ⟨j,hj,h0⟩ := hb.2
  have hy' : ⊥ < Y := bot_lt_iff_ne_bot.mpr (by
    rintro rfl
    rw [Exposed.rank_bot (lift p)] at hy
    exact lt_irrefl _ hy)
  have ho : lift p j ∉ space (lift p) (⊥ : Cell p) := by
    intro h
    exact ((mem_iff_space _).mpr h : j ∈ (⊥ : Cell p).val)
  obtain ⟨Z,_,hlt,hr,hout⟩ := facet_avoiding p hy' ho
  refine ⟨Z,hlt,hr,j,hj,?_⟩
  intro i hi
  have hl := hb.1 i (hlt.le hi)
  simp only [evalForm_lift,add_zero] at h0 hl
  exact (h0.le.trans hl).lt_of_ne (fun h => hout (mem_space _ ((hu h).symm ▸ hi)))

/-- A finite prefix of the chain, with one specified row and strict
minimum decreases through that row. -/
def Prefix (u : Space n) (A Y : Cell p) (k m : ℕ) : Prop :=
  ∃ f : ℕ → Cell p, f k = A ∧ f m = Y ∧
    (∀ i < m, f i < f (i+1)) ∧ (∀ i ≤ m, rank (lift p) (f i) = i+1) ∧
      (∀ i < k, Lower p u (f i) (f (i+1)))

theorem prefix_exists (u : Space n) (hu : Function.Injective (fun i => p i ⬝ᵥ u))
    {A Y : Cell p} {k m : ℕ} (h : A ≤ Y)
    (ha : rank (lift p) A = k+1) (hy : rank (lift p) Y = m+1) :
    Prefix p u A Y k m := by
  induction m generalizing A Y k with
  | zero =>
    have hle := (rank_strict _).monotone h
    have h0 : k = 0 := by omega
    subst k
    have he : A = Y := h.eq_of_not_lt (fun ht => (rank_strict _ ht).ne (ha.trans hy.symm))
    subst A
    exact ⟨fun _ => Y,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun i hi => by simp [Nat.eq_zero_of_le_zero hi,hy],fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨Z,hz,hzr,hf⟩ : ∃ Z : Cell p, Z < Y ∧ rank (lift p) Z = m+1 ∧
        ∃ f : ℕ → Cell p, f m = Z ∧ (∀ i < m, f i < f (i+1)) ∧
          (∀ i ≤ m, rank (lift p) (f i) = i+1) ∧
          (k ≤ m → f k = A) ∧ (k = m+1 → A = Y ∧ Lower p u Z Y) ∧
          (∀ i < min k m, Lower p u (f i) (f (i+1))) := by
      rcases h.eq_or_lt with rfl|ht
      · obtain ⟨Z,hz,hr,hlo⟩ := descending p u hu (Y:=A) (by omega)
        have hr' : rank (lift p) Z = m+1 := by omega
        obtain ⟨f,_,fm,hs,hr,hl⟩ := ih le_rfl hr' hr'
        exact ⟨Z,hz,hr',f,fm,hs,hr,fun h => by omega,fun _ => ⟨rfl,hlo⟩,
          fun i hi => hl i (by omega)⟩
      · obtain ⟨Z,haz,hz,hr⟩ := (grading (lift p) rfl).backStep ht
        change rank (lift p) Y = rank (lift p) Z + 1 at hr
        have hr' : rank (lift p) Z = m+1 := by omega
        obtain ⟨f,fk,fm,hs,hr,hl⟩ := ih haz ha hr'
        have := rank_strict _ ht
        exact ⟨Z,hz,hr',f,fm,hs,hr,fun _ => fk,fun h => by omega,fun i hi => hl i (by omega)⟩
    obtain ⟨f,fm,hs,hr,fk,hup,hl⟩ := hf
    let g (i : ℕ) := if i ≤ m then f i else Y
    have ge (i) (hi : i ≤ m) : g i = f i := ite_eq_left hi
    have gn : g (m+1) = Y := ite_eq_right (by omega)
    have gm : g m = Z := (ge _ le_rfl).trans fm
    have := (rank_strict _).monotone h
    refine ⟨g,?_,gn,?_,?_,?_⟩
    · by_cases hk : k ≤ m
      · rw [ge _ hk,fk hk]
      have he : k = m+1 := by omega
      rw [he,gn,(hup he).1]
    · intro i hi
      by_cases hh : i = m
      · subst i; rwa [gm,gn]
      rw [ge _ (by omega),ge _ (by omega)]
      exact hs i (by omega)
    · intro i hi
      by_cases hh : i ≤ m
      · rw [ge _ hh,hr _ hh]
      rw [show i = m+1 by omega,gn,hy]
    · intro i hi
      by_cases hh : i = m
      · subst i; rw [gm,gn]; exact (hup (by omega)).2
      rw [ge _ (by omega),ge _ (by omega)]
      exact hl i (by omega)

theorem flag_with_face (hi : (interior (body p)).Nonempty)
    (u : Space n) (hu : Function.Injective (fun i => p i ⬝ᵥ u))
    (X : Hull.Faces (body p)) (hne : X.val.Nonempty) :
    ∃ (F : FullFlagWithTop (body p)) (k : Fin (n+1)), F.faces k = X.val ∧
      ∀ i : Fin n, i.val < k.val → 0 < drops F u i := by
  have ht : rank (lift p) ⊤ = n+1 := by
    have hs : affineSpan ℝ (range p) = ⊤ := by
      rw [← affineSpan_convexHull]
      exact top_unique ((isOpen_interior.affineSpan_eq_top hi) ▸
        affineSpan_mono ℝ (interior_subset (s := body p)))
    rw [rank_lift p (Hull.lift_spans p hs),finrank_fin_fun]
  let e := Hull.facesEquiv p
  let A := e X
  have pa : (0 : ℕ) < rank (lift p) A := by
    rw [← Exposed.rank_bot (lift p)]
    apply rank_strict
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have hem : p ⁻¹' X.val = ∅ := congrArg Subtype.val he
    have hr := Hull.recover p X.property.isExtreme (X.property.convex (convex_convexHull _ _))
    rw [hem,image_empty,convexHull_empty] at hr
    exact hne.ne_empty hr.symm
  let k := rank (lift p) A - 1
  have kr : rank (lift p) A = k+1 := by unfold k; omega
  have kn : k ≤ n := by
    have := (rank_strict _).monotone (show A ≤ ⊤ from le_top)
    omega
  obtain ⟨f,fk,ft,hs,hr,hl⟩ := prefix_exists p u hu le_top kr ht
  let Y : Fin (n+1) → Hull.Faces (body p) := fun i => e.symm (f i.val)
  have hy (i : Fin (n+1)) : Hull.indices p (Y i) = f i.val := e.apply_symm_apply _
  have ne (i : Fin (n+1)) : (Y i).val.Nonempty := by
    have hr' : 0 < rank (lift p) (Hull.indices p (Y i)) := by
      rw [hy,hr i.val (by omega)]
      omega
    obtain ⟨j,hj⟩ := nonempty_of_rank p hr'
    exact ⟨p j,hj⟩
  have top : (Y (Fin.last n)).val = body p := by
    refine Subset.antisymm (Y _).property.isExtreme.subset ?_
    apply convexHull_min _ ((Y _).property.convex (convex_convexHull ℝ _))
    rintro _ ⟨j,rfl⟩
    change j ∈ (Hull.indices p (Y (Fin.last n))).val
    rw [hy,Fin.val_last,ft]
    exact mem_univ _
  have mono : StrictMono (fun i => (Y i).val) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact e.symm.strictMono (hs i.val i.isLt)
  let B (i : Fin (n+1)) : PolytopeFace (body p) :=
    ⟨(Y i).val,(Y i).property.convex (convex_convexHull _ _),(Y i).property.isExtreme⟩
  let dim : Fin (n+1) → Fin (n+1) := fun i =>
    ⟨finrank ℝ (affineSpan ℝ (Y i).val).direction, Nat.lt_succ_of_le (face_rank_le_ambient (B i))⟩
  have md : StrictMono dim := fun i j ij =>
    face_dimension_lt_of_ssubset (B i) (B j) (ne i) (mono ij)
  let F : FullFlagWithTop (body p) := {
    faces := fun i => (Y i).val
    nonempty := ne
    convex := fun i => (B i).property.1
    extreme := fun i => (B i).property.2
    dimension := fun i => congrArg Fin.val (md.apply_eq (x := i))
    chain := mono
    top := top }
  have he (i : Fin (n+1)) : row p F i = f i.val := hy i
  refine ⟨F,⟨k,by omega⟩,?_,?_⟩
  · change (e.symm (f k)).val = _
    rw [fk]
    exact congrArg Subtype.val (e.symm_apply_apply X)
  intro i hi'
  have hlow : Lower p u (row p F i.castSucc) (row p F i.succ) := by
    rw [he,he]
    exact hl i.val hi'
  obtain ⟨j,hj,hjj⟩ := hlow
  obtain ⟨s,hsi,heq⟩ := (low_minimum p F u 0 i.castSucc).2
  have hle := (low_minimum p F u 0 i.succ).1 j hj
  rw [evalForm_lift] at hle heq
  unfold drops
  linarith only [hle,heq,hjj s hsi]

end Kalai.Winter
