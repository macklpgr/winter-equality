import Kalai.ClassificationWing

/-! # Two upper groups cannot vary in the same block -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {H Y Z : Set E} {m t f u : Aff E}

theorem Joins.extend_facet (j : Joins H A B) (hc : Config H) (k : Facet A C f)
    (hu : Bits H u) (e : EqOn u f A) (z : ∀ b ∈ B, u b = 0) :
    Facet H {x ∈ H | u x = 0} u := by
  let D := {x ∈ H | u x = 0}
  have sub : C ⊆ D := fun _ hx => ⟨j.sub (k.sub hx),(e (k.sub hx)).trans (k.zero hx)⟩
  obtain ⟨a,ha⟩ := k.far
  apply facet_of_parallel hc hu (k.ne.mono sub) (sep_subset _ _) (fun _ hx => and_iff_right hx)
    (y := a) ⟨j.sub ha.1,(e ha.1).trans ha.2⟩
  intro x hx
  have mem := hx.1
  rw [j.eq] at mem
  have hxa := mem.resolve_right (fun h => one_ne_zero (hx.2.symm.trans (z _ h)))
  exact dir_mono sub (k.parallel ⟨hxa,(e hxa).symm.trans hx.2⟩ ha)

variable [FiniteDimensional ℝ E]

theorem Wings.monotone (w : Wings V H A B Y Z t m)
    (hu : Bits V u) (z : ∀ b ∈ B, u b = 0) (hx : x ∈ Y) (hy : y ∈ Z) :
    u y ≤ u x := by
  obtain ⟨a,ha,b,hb,e⟩ := w.cross hx hy
  have q := congrArg u.linear e
  rw [aff_sub,aff_sub,z _ hb,sub_zero] at q
  exact sub_nonneg.mp (q.symm ▸ (hu.bound (w.facet.sub (w.mass.join.sub ha))).1)

theorem Wings.force_one (w : Wings V H A B Y Z t m) (hu : Bits V u)
    (z : ∀ b ∈ B, u b = 0) (v : Varies Z u) (x) (hx : x ∈ Y) : u x = 1 := by
  obtain ⟨a,ha,e⟩ := (v.both (hu.mono (w.symm.sub.trans (sep_subset _ _)))).2
  exact (hu.bound (w.sub hx).1).2.antisymm (e ▸ w.monotone hu z hx ha)

theorem Wings.force_zero (w : Wings V H A B Y Z t m) (hu : Bits V u)
    (z : ∀ b ∈ B, u b = 0) (v : Varies Y u) (x) (hx : x ∈ Z) : u x = 0 := by
  obtain ⟨a,ha,e⟩ := (v.both (hu.mono (w.sub.trans (sep_subset _ _)))).1
  exact ((w.monotone hu z ha hx).trans_eq e).antisymm (hu.bound (w.symm.sub hx).1).1

theorem Config.detect_group (h : Config A) (d : directions Y ≤ directions A)
    (n : Y.Nontrivial) : ∃ C : Set E, ∃ f : Aff E, Facet A C f ∧ Varies Y f := by
  obtain ⟨x,hx,y,hy,ne⟩ := n
  obtain ⟨a,ha⟩ := h.nonempty
  obtain ⟨C,f,k,_,e⟩ := h.detect ha (d (dir_mem hx hy)) (sub_ne_zero.mpr ne)
  exact ⟨C,f,k,x,hx,y,hy,by rw [aff_sub] at e;exact sub_ne_zero.mp e⟩

omit [FiniteDimensional ℝ E] in
theorem varies_of_eq (d : directions Y ≤ directions A) (v : Varies Y f)
    (e : EqOn u f A) : Varies Y u := by
  obtain ⟨x,hx,y,hy,he⟩ := v
  have eq := dir_congr e (d (dir_mem hx hy))
  rw [aff_sub,aff_sub] at eq
  exact ⟨x,hx,y,hy,sub_ne_zero.mp (eq.symm ▸ sub_ne_zero.mpr he)⟩

theorem Wings.separate (w : Wings V H A B Y Z t m) (dy : directions Y ≤ directions A)
    (dz : directions Z ≤ directions A) (ny : Y.Nontrivial) (nz : Z.Nontrivial) : False := by
  have k := w.mass.join
  have h := w.facet
  have cfg := h.bottom.patch k.patch k.left
  obtain ⟨C,f,kf,vf⟩ := cfg.detect_group dz nz
  obtain ⟨u,hu,eu,zu⟩ := h.extend_left k kf.bits
  have v := varies_of_eq dz vf eu
  have ko := k.extend_facet h.bottom kf (hu.mono h.sub) eu zu
  have one := w.force_one hu zu v
  have ex : ∃ x ∈ Far V t, u x = 0 := by
    obtain ⟨z,hz,hz'⟩ := (v.both (hu.mono (w.symm.sub.trans (sep_subset _ _)))).1
    exact ⟨z,w.symm.sub hz,hz'⟩
  have sub : {x ∈ Far V t | u x = 0} ⊆ Z := by
    rintro x ⟨hx,e⟩
    rw [w.eq] at hx
    exact hx.resolve_left (fun p => one_ne_zero ((one _ p).symm.trans e))
  obtain ⟨D,g,kg,vg⟩ := cfg.detect_group dy ny
  obtain ⟨r,hr,er,zr⟩ := h.extend_left k kg.bits
  have vr := varies_of_eq dy vg er
  have zero := w.force_zero hr zr vr
  obtain ⟨a,ha⟩ := kf.far
  have const (y) (hy : y ∈ Y) : r y = r a := by
    obtain ⟨z,hz,b,hb,e⟩ := h.cross ko hu (fun _ _ => rfl) ex (k.sub ha.1)
      ((eu ha.1).trans ha.2) (w.sub hy) (one _ hy)
    have zm := convexHull_mono sub hz
    have eq := congrArg m.linear e
    rw [aff_sub,aff_sub,w.one _ hy,w.mass.one _ ha.1,aff_eq_hull w.zero _ zm] at eq
    have bm := w.mass.zero_hull (convexHull_mono (sep_subset _ _) hb)
      (by linarith only [eq])
    have q := congrArg r.linear e
    rw [aff_sub,aff_sub,aff_eq_hull zero _ zm,aff_eq_hull zr _ bm,sub_self] at q
    exact sub_eq_zero.mp q
  obtain ⟨x,hx,y,hy,ne⟩ := vr
  exact ne ((const _ hx).trans (const _ hy).symm)

omit [FiniteDimensional ℝ E] in
theorem dirs_of_trivial (h : ¬ Y.Nontrivial) : directions Y ≤ directions A := by
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hz
  rw [Set.not_nontrivial_iff.mp h hx hy,sub_self]
  exact (directions A).zero_mem

theorem Wings.assign (w : Wings V H A B Y Z t m) :
    (directions Y ≤ directions A ∧ directions Z ≤ directions B) ∨
    (directions Y ≤ directions B ∧ directions Z ≤ directions A) := by
  rcases w.pure with ya|yb <;> rcases w.symm.pure with zb|za
  · exact Or.inl ⟨ya,zb⟩
  · by_cases ny : Y.Nontrivial
    · by_cases nz : Z.Nontrivial
      · exact (w.separate ya za ny nz).elim
      exact Or.inl ⟨ya,dirs_of_trivial nz⟩
    exact Or.inr ⟨dirs_of_trivial ny,za⟩
  · by_cases ny : Y.Nontrivial
    · by_cases nz : Z.Nontrivial
      · exact (w.symm.separate zb yb nz ny).elim
      exact Or.inr ⟨yb,dirs_of_trivial nz⟩
    exact Or.inl ⟨dirs_of_trivial ny,zb⟩
  exact Or.inr ⟨yb,za⟩

end Kalai.Classification
