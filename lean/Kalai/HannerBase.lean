import Kalai.ClassificationFree

/-!
# Hanner polytopes and their exposed faces

A Hanner polytope is constructed from nondegenerate origin-centered
segments by Cartesian products and free sums in independent subspaces.
The ambient space can be larger than the linear span. We record the
finite generators and take their ordinary convex hull. In the product
case the addition map identifies the direct product with the set sum.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Submodule
namespace Kalai.Classification

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The finite generating sets for the segment, product and free sum. -/
inductive HannerGen : Set E → Prop
  | segment {x : E} (hx : x ≠ 0) : HannerGen {x,-x}
  | prod {A B : Set E} (ha : HannerGen A) (hb : HannerGen B)
      (hd : Disjoint (span ℝ A) (span ℝ B)) : HannerGen (A+B)
  | free {A B : Set E} (ha : HannerGen A) (hb : HannerGen B)
      (hd : Disjoint (span ℝ A) (span ℝ B)) : HannerGen (A∪B)

def Hanner (P : Set E) : Prop := ∃ V, HannerGen V ∧ hull V = P

/-- Affine maps inverse on the specified subsets. -/
def AffinelyEqual (P : Set E) (Q : Set F) : Prop :=
  ∃ (f : E →ᵃ[ℝ] F) (g : F →ᵃ[ℝ] E), f '' P = Q ∧ ∀ x ∈ P, g (f x) = x

/-- An actual nonempty exposed subset of a Hanner polytope in some
finite dimensional real space, up to affine equivalence. -/
def HannerFace (P : Set E) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (Q X : Set W),
    Hanner Q ∧ IsExposed ℝ Q X ∧ X.Nonempty ∧ AffinelyEqual P X

variable {V A B : Set E} {T : Set F}

theorem HannerGen.finite (h : HannerGen V) : V.Finite := by
  induction h with
  | segment _ => exact (finite_singleton _).insert _
  | prod _ _ _ ia ib => exact ia.add ib
  | free _ _ _ ia ib => exact ia.union ib

theorem HannerGen.nonempty (h : HannerGen V) : V.Nonempty := by
  induction h with
  | segment _ => exact ⟨_,mem_insert _ _⟩
  | prod _ _ _ ia ib =>
    obtain ⟨x,hx⟩ := ia
    obtain ⟨y,hy⟩ := ib
    exact ⟨x+y,Set.mem_add.mpr ⟨x,hx,y,hy,rfl⟩⟩
  | free _ _ _ ia _ => exact ia.mono subset_union_left

theorem HannerGen.symmetric (h : HannerGen V) : ∀ x ∈ V, -x ∈ V := by
  induction h with
  | segment _ =>
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at *
    rcases hy with rfl|rfl <;> simp
  | prod _ _ _ ia ib =>
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hz
    exact Set.mem_add.mpr ⟨_,ia x hx,_,ib y hy,by abel⟩
  | free _ _ _ ia ib =>
    intro x hx
    exact hx.imp (ia x) (ib x)

theorem HannerGen.map (h : HannerGen V) (f : E →ₗ[ℝ] F) (hf : Function.Injective f) :
    HannerGen (f '' V) := by
  have ind {A B : Set E} (hd : Disjoint (span ℝ A) (span ℝ B)) :
      Disjoint (span ℝ (f '' A)) (span ℝ (f '' B)) := by
    rw [← map_span,← map_span]
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have := Submodule.disjoint_def.mp hd x hx ((hf e) ▸ hy)
    rw [this,map_zero]
  induction h with
  | segment hx =>
    rw [Set.image_insert_eq,Set.image_singleton,map_neg]
    exact HannerGen.segment (by simpa using hf.ne hx)
  | @prod A B _ _ hd ia ib =>
    have eq : f '' (A+B) = f '' A + f '' B := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hw
        exact Set.mem_add.mpr ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb,(map_add _ _ _).symm⟩
      intro hz
      obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_add.mp hz
      exact ⟨a+b,Set.mem_add.mpr ⟨a,ha,b,hb,rfl⟩,map_add _ _ _⟩
    rw [eq]
    exact ia.prod ib (ind hd)
  | free _ _ hd ia ib =>
    rw [Set.image_union]
    exact ia.free ib (ind hd)

theorem axis_disjoint (A : Set E) (B : Set F) :
    Disjoint (span ℝ (LinearMap.inl ℝ E F '' A)) (span ℝ (LinearMap.inr ℝ E F '' B)) := by
  rw [← map_span,← map_span]
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
  have he : (0 : E) = x := congrArg Prod.fst e
  rw [← he,map_zero]

theorem HannerGen.cartesian (h : HannerGen V) (k : HannerGen T) :
    HannerGen (V ×ˢ T) := by
  have eq : V ×ˢ T = (LinearMap.inl ℝ E F '' V) + (LinearMap.inr ℝ E F '' T) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy⟩
      exact Set.mem_add.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by simp⟩
    intro hz
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩ := Set.mem_add.mp hz
    have e : (a,b) = (x,y) := by simpa using he
    exact e ▸ (show (a,b) ∈ V ×ˢ T from ⟨ha,hb⟩)
  rw [eq]
  exact (h.map _ LinearMap.inl_injective).prod (k.map _ LinearMap.inr_injective)
    (axis_disjoint V T)

theorem AffinelyEqual.hulls (h : AffinelyEqual V T) : AffinelyEqual (hull V) (hull T) := by
  obtain ⟨f,g,rfl,he⟩ := h
  refine ⟨f,g,f.image_convexHull V,?_⟩
  have ee : EqOn (g.comp f) (AffineMap.id ℝ E) V := fun _ hx => he _ hx
  exact fun _ hx => AffineMap.eqOn_affineSpan ee (convexHull_subset_affineSpan V hx)

end Kalai.Classification
