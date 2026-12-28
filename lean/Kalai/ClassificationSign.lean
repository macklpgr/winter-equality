import Kalai.ClassificationSeparate

/-! # The opposite layer over a join is a translated or reflected subset -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {H Y Z R : Set E} {m t : Aff E} {d : E}

def Shift (V H R : Set E) (t : Aff E) (d : E) : Prop :=
  R ⊆ H ∧ Far V t = (fun a => d + a) '' R

def Twist (V H R : Set E) (t : Aff E) (d : E) : Prop :=
  R ⊆ H ∧ Far V t = (fun a => d - a) '' R

theorem Shift.top (s : Shift V H R t d) (hx : x ∈ R) : d + x ∈ Far V t :=
  s.2.symm ▸ Set.mem_image_of_mem _ hx

theorem Twist.top (s : Twist V H R t d) (hx : x ∈ R) : d - x ∈ Far V t :=
  s.2.symm ▸ Set.mem_image_of_mem _ hx

theorem Shift.parts (s : Shift V H R t d) (hx : x ∈ Far V t) : ∃ a ∈ R, d+a = x :=
  by rw [s.2] at hx; exact hx

theorem Twist.parts (s : Twist V H R t d) (hx : x ∈ Far V t) : ∃ a ∈ R, d-a = x :=
  by rw [s.2] at hx; exact hx

theorem Shift.touches (s : Shift V H R t d) (h : Facet V H t) (j : Joins H A B)
    (ns : ¬ Split V) : (R ∩ A).Nonempty := by
  by_contra hn
  apply ns
  apply h.inactive j.symm
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hz
  obtain ⟨x,hx,rfl⟩ := s.parts ha
  obtain ⟨y,hy,rfl⟩ := s.parts hb
  have sub : R ⊆ B := by
    intro z hz
    have hm := s.1 hz
    rw [j.eq] at hm
    exact hm.resolve_left (fun q => hn ⟨z,hz,q⟩)
  rw [add_sub_add_left_eq_sub]
  exact dir_mem (sub hx) (sub hy)

theorem Twist.touches (s : Twist V H R t d) (h : Facet V H t) (j : Joins H A B)
    (ns : ¬ Split V) : (R ∩ A).Nonempty := by
  by_contra hn
  apply ns
  apply h.inactive j.symm
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hz
  obtain ⟨x,hx,rfl⟩ := s.parts ha
  obtain ⟨y,hy,rfl⟩ := s.parts hb
  have sub : R ⊆ B := by
    intro z hz
    have hm := s.1 hz
    rw [j.eq] at hm
    exact hm.resolve_left (fun q => hn ⟨z,hz,q⟩)
  rw [show d-x-(d-y) = y-x by abel]
  exact dir_mem (sub hy) (sub hx)

variable [FiniteDimensional ℝ E]

private theorem positive (w : Wings V H A B Y Z t m) (dy : directions Y ≤ directions A)
    {a b : E} (hx : x ∈ Y) (hy : y ∈ Z) (ha : a ∈ A) (hb : b ∈ B)
    (e : x-y = a-b) : Y ⊆ (fun r => x-a+r) '' H := by
  intro u hu
  obtain ⟨p,hp,q,hq,he⟩ := w.cross hu hy
  have mem : b-q ∈ directions A := by
    rw [show b-q = u-x-(p-a) by
      rw [show u-x = (u-y)-(x-y) by abel,he,e];abel]
    exact (directions A).sub_mem (dy (dir_mem hu hx)) (dir_mem hp ha)
  have be := sub_eq_zero.mp
    (Submodule.disjoint_def.mp w.mass.join.indep _ mem (dir_mem hb hq))
  rw [← be] at he
  refine ⟨p,w.mass.join.sub hp,?_⟩
  have eq : u-x = p-a := by rw [show u-x = (u-y)-(x-y) by abel,he,e];abel
  dsimp only
  rw [show x-a+p = p-a+x by abel,← eq,sub_add_cancel]

private theorem negative (w : Wings V H A B Y Z t m) (dy : directions Y ≤ directions B)
    {a b : E} (hx : x ∈ Y) (hy : y ∈ Z) (ha : a ∈ A) (hb : b ∈ B)
    (e : x-y = a-b) : Y ⊆ (fun r => x+b-r) '' H := by
  intro u hu
  obtain ⟨p,hp,q,hq,he⟩ := w.cross hu hy
  have mem : p-a ∈ directions B := by
    rw [show p-a = u-x+(q-b) by
      rw [show u-x = (u-y)-(x-y) by abel,he,e];abel]
    exact (directions B).add_mem (dy (dir_mem hu hx)) (dir_mem hq hb)
  have be := sub_eq_zero.mp
    (Submodule.disjoint_def.mp w.mass.join.indep _ (dir_mem hp ha) mem)
  rw [be] at he
  refine ⟨q,w.mass.join.symm.sub hq,?_⟩
  have eq : u-x = b-q := by rw [show u-x = (u-y)-(x-y) by abel,he,e];abel
  dsimp only
  rw [show x+b-q = b-q+x by abel,← eq,sub_add_cancel]

theorem Facet.sign (h : Facet V H t) (j : Joins H A B) (ns : ¬ Split V) :
    ∃ R : Set E, ∃ d : E, Shift V H R t d ∨ Twist V H R t d := by
  obtain ⟨Y,Z,m,w⟩ := h.wings j ns
  obtain ⟨y,hy⟩ := w.left
  obtain ⟨z,hz⟩ := w.right
  obtain ⟨a,ha,b,hb,e⟩ := w.cross hy hz
  have e' : z-y = b-a := by rw [← neg_sub y z,e,neg_sub]
  rcases w.assign with ⟨dy,dz⟩|⟨dy,dz⟩
  · let f := fun r => y-a+r
    have u := positive w dy hy hz ha hb e
    have v := positive w.symm dz hz hy hb ha e'
    rw [show z-b = y-a by rw [eq_sub_iff_add_eq] at e;rw [← e];abel] at v
    have sub : Far V t ⊆ f '' H := w.eq.symm ▸ Set.union_subset u v
    refine ⟨f ⁻¹' Far V t ∩ H,y-a,Or.inl ⟨inter_subset_right,?_⟩⟩
    exact Set.Subset.antisymm
      (fun x hx => by obtain ⟨r,hr,rfl⟩ := sub hx;exact ⟨r,⟨hx,hr⟩,rfl⟩)
      (by rintro _ ⟨r,hr,rfl⟩;exact hr.1)
  let f := fun r => y+b-r
  have u := negative w dy hy hz ha hb e
  have v := negative w.symm dz hz hy hb ha e'
  rw [show z+a = y+b by rw [eq_sub_iff_add_eq] at e;rw [← e];abel] at v
  have sub : Far V t ⊆ f '' H := w.eq.symm ▸ Set.union_subset u v
  refine ⟨f ⁻¹' Far V t ∩ H,y+b,Or.inr ⟨inter_subset_right,?_⟩⟩
  exact Set.Subset.antisymm
    (fun x hx => by obtain ⟨r,hr,rfl⟩ := sub hx;exact ⟨r,⟨hx,hr⟩,rfl⟩)
    (by rintro _ ⟨r,hr,rfl⟩;exact hr.1)

end Kalai.Classification
