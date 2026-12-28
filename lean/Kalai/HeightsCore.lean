import Kalai.HeightsContact

/-!
# Spanning interval maps take endpoint values on vertices

At a putative intermediate vertex, split the homogeneous lift into a
sum of two vectors, one in the span of each type of contact. A facet
through the vertex avoiding one vector also avoids the other. This
allows induction by restricting the original map to that facet.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Kalai.Exposed Submodule
namespace Kalai.Heights

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (p : ι → E)

/-- The index face of a vertex, retaining all duplicate indices. -/
def vertexCell (hp : ∀ i, p i ∈ (body p).extremePoints ℝ) (i : ι) : Cell p :=
  Hull.indices p ⟨{p i},Hull.isExposed_of_extreme p (isExtreme_singleton.mpr (hp i))
    (convex_singleton _)⟩

theorem mem_vertexCell (hp : ∀ i, p i ∈ (body p).extremePoints ℝ) (i j : ι) :
    j ∈ (vertexCell p hp i).val ↔ p j = p i := Iff.rfl

theorem interior_facet (hp : ∀ i, p i ∈ (body p).extremePoints ℝ)
    {Y : Cell p} {g : Form E} (hc : Full p Y g) {i : ι} (hi : i ∈ Y.val)
    (hn : ¬ Binary (g (lift p i))) :
    ∃ A : Cell p, A < Y ∧ rank (lift p) Y = rank (lift p) A + 1 ∧ i ∈ A.val ∧
      (∃ a ∈ Y.val, a ∉ A.val ∧ g (lift p a) = 0) ∧
      (∃ b ∈ Y.val, b ∉ A.val ∧ g (lift p b) = 1) := by
  let S (t : ℝ) := {j ∈ Y.val | g (lift p j) = t}
  let U (t : ℝ) := span ℝ (lift p '' S t)
  have cover : span ℝ (lift p '' Contacts p Y g) ≤ U 0 ⊔ U 1 := by
    apply span_le.mpr
    rintro _ ⟨j,⟨hj,hj'⟩,rfl⟩
    rcases hj' with e|e
    · exact (le_sup_left : U 0 ≤ U 0 ⊔ U 1) (subset_span
        (Set.mem_image_of_mem _ (show j ∈ S 0 from ⟨hj,e⟩)))
    exact (le_sup_right : U 1 ≤ U 0 ⊔ U 1) (subset_span
      (Set.mem_image_of_mem _ (show j ∈ S 1 from ⟨hj,e⟩)))
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp (cover (hc (mem_space _ hi)))
  have ux : U 0 ≤ LinearMap.ker g := by
    apply span_le.mpr
    rintro _ ⟨j,⟨_,e⟩,rfl⟩
    exact e
  let c := LinearMap.snd ℝ E ℝ
  have uy : U 1 ≤ LinearMap.ker (g-c) := by
    apply span_le.mpr
    rintro _ ⟨j,⟨_,e⟩,rfl⟩
    exact sub_eq_zero.mpr e
  let V := vertexCell p hp i
  have mem_i : i ∈ V.val := (mem_vertexCell p hp i i).mpr rfl
  have vi {j : ι} (hj : j ∈ V.val) : lift p j = lift p i := by
    exact Prod.ext ((mem_vertexCell p hp i j).mp hj) rfl
  have hxy' : x ∉ space (lift p) V := by
    have le : space (lift p) V ≤ ℝ ∙ lift p i := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rw [vi hj]
      exact mem_span_singleton_self _
    intro h
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (le h)
    have z := LinearMap.mem_ker.mp (ux hx)
    rw [← ha,map_smul,smul_eq_mul] at z
    have ha0 := (mul_eq_zero.mp z).resolve_right (fun h => hn (Or.inl h))
    rw [ha0,zero_smul] at ha
    rw [← ha,zero_add] at hxy
    rw [hxy] at hy
    exact hn (Or.inr (sub_eq_zero.mp (LinearMap.mem_ker.mp (uy hy))))
  have hxyY : x ∈ space (lift p) Y :=
    (show U 0 ≤ space (lift p) Y from span_mono (Set.image_mono (fun _ h => h.1))) hx
  have le : V ≤ Y := by
    intro j hj
    apply (mem_iff_space _).mpr
    rw [vi hj]
    exact mem_space _ hi
  obtain ⟨A,hva,hay,hr,hxA⟩ :=
    facet_avoiding p (le.lt_of_not_ge (fun e => hxy' (space_mono _ e hxyY))) hxy'
  have hiA := hva mem_i
  have hyA : y ∉ space (lift p) A := by
    intro h
    apply hxA
    rw [eq_sub_of_add_eq hxy]
    exact sub_mem (mem_space _ hiA) h
  have miss (t : ℝ) (h : ¬ U t ≤ space (lift p) A) :
      ∃ j ∈ Y.val, j ∉ A.val ∧ g (lift p j) = t := by
    by_contra! hn
    apply h
    apply span_le.mpr
    rintro _ ⟨j,⟨hj,e⟩,rfl⟩
    exact mem_space _ (by by_contra hm; exact hn j hj hm e)
  exact ⟨A,hay,hr,hiA,miss 0 (fun h => hxA (h hx)),miss 1 (fun h => hyA (h hy))⟩

/-- Main finite result, simultaneously for all exposed faces. -/
theorem full_binary (hp : ∀ i, p i ∈ (body p).extremePoints ℝ)
    (hs : Sections (body p)) {Y : Cell p} {g : Form E}
    (hg : OnUnit p Y g) (hc : Full p Y g) {i : ι} (hi : i ∈ Y.val) :
    Binary (g (lift p i)) := by
  by_contra hn
  obtain ⟨A,h,hr,hiA,⟨a,ha,ho,ga⟩,⟨b,hb,hb',gb⟩⟩ := interior_facet p hp hc hi hn
  have hA := descend p hs h hr ⟨i,hiA⟩ hg hc ha ho ga hb hb' gb
  have hgA : OnUnit p A g := fun j hj => hg j (h.le hj)
  exact hn (full_binary hp hs hgA hA hiA)
termination_by rank (lift p) Y
decreasing_by exact rank_strict _ h

/-- Extend a full map to a larger face with contacts still spanning. -/
theorem extend_full (hs : Sections (body p)) {A Y : Cell p}
    (h : A ≤ Y) (hne : A.val.Nonempty) (g : Form E)
    (hg : OnUnit p A g) (hc : Full p A g) :
    ∃ G : Form E, OnUnit p Y G ∧ Full p Y G ∧
      ∀ i ∈ A.val, G (lift p i) = g (lift p i) := by
  rcases h.eq_or_lt with rfl|hl
  · exact ⟨g,hg,hc,fun _ _ => rfl⟩
  obtain ⟨Z,haz,hzy,hr⟩ := (grading (lift p) rfl).backStep hl
  obtain ⟨f,hf,hf',he⟩ := extend_full hs haz hne g hg hc
  obtain ⟨G,hG,he',a,ha,ho,h0⟩ := extend_step p hs hzy hr (hne.mono haz) f hf
  refine ⟨G,hG,?_,fun i hi => (he' _ (haz hi)).trans (he _ hi)⟩
  apply whole p hzy.le hr _ _ ha ho
  · exact subset_span (Set.mem_image_of_mem _ (show a ∈ Contacts p Y G from ⟨ha,Or.inl h0⟩))
  refine hf'.trans (span_mono (image_mono ?_))
  rintro i ⟨hi,hib⟩
  exact ⟨hzy.le hi,by rw [he' i hi]; exact hib⟩
termination_by rank (lift p) Y
decreasing_by exact rank_strict _ hzy

end Kalai.Heights
