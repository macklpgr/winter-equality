import Kalai.HannerCenter

/-!
# Embeddings of the four models

The witnesses are constructed in a finite dimensional ambient space.
We keep a proper exposed face with exposing value one, so two such
witnesses can be combined directly by a free sum.
-/
noncomputable section
open scoped Classical Pointwise
open Set Module Submodule
namespace Kalai.Classification

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V A B : Set E} {K S : Set F} {L T : Set G} {o c : E}

structure TopSlice (K S : Set F) : Prop where
  sub : S ⊆ K
  nonempty : S.Nonempty
  normal : ∃ l : F →ₗ[ℝ] ℝ, ∀ x ∈ K, l x ≤ 1 ∧ (x ∈ S ↔ l x = 1)

def RealizedFace (V : Set E) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (K S : Set W),
    HannerGen K ∧ TopSlice K S ∧ AffinelyEqual V S

theorem TopSlice.patch (h : TopSlice K S) : Patch K S := by
  obtain ⟨l,hl⟩ := h.normal
  refine ⟨h.sub,AffineMap.const ℝ F 1 - l.toAffineMap,fun x hx => ?_⟩
  change 0 ≤ 1 - l x ∧ (x ∈ S ↔ 1 - l x = 0)
  exact ⟨sub_nonneg.mpr (hl x hx).1,(hl x hx).2.trans (eq_comm.trans sub_eq_zero.symm)⟩

theorem RealizedFace.hulls (h : RealizedFace V) : HannerFace (hull V) := by
  obtain ⟨W,hW,hN,hD,K,S,hk,hs,ha⟩ := h
  exact ⟨W,hW,hN,hD,hull K,hull S,⟨K,hk,rfl⟩,hs.patch.exposed,
    hs.nonempty.mono (sub_hull _),ha.hulls⟩

theorem RealizedFace.point (x : E) : RealizedFace {x} := by
  refine ⟨ℝ,inferInstance,inferInstance,inferInstance,{1,-1},{1},
    HannerGen.segment one_ne_zero,?_,?_⟩
  · refine ⟨by simp,⟨1,rfl⟩,LinearMap.id,?_⟩
    intro a ha
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;> norm_num
  exact ⟨AffineMap.const ℝ E 1,AffineMap.const ℝ ℝ x,by simp,by simp⟩

theorem TopSlice.prod (h : TopSlice K S) (k : TopSlice L T) :
    TopSlice (K ×ˢ L) (S ×ˢ T) := by
  obtain ⟨a,ha⟩ := h.normal
  obtain ⟨b,hb⟩ := k.normal
  let l := (2:ℝ)⁻¹ • (a.comp (LinearMap.fst ℝ F G) + b.comp (LinearMap.snd ℝ F G))
  refine ⟨prod_mono h.sub k.sub,h.nonempty.prod k.nonempty,l,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨h₁,h₂⟩ := ha x hx
  obtain ⟨h₃,h₄⟩ := hb y hy
  change (2:ℝ)⁻¹ * (a x + b y) ≤ 1 ∧ ((x ∈ S ∧ y ∈ T) ↔ (2:ℝ)⁻¹ * (a x + b y) = 1)
  rw [h₂,h₄]
  constructor
  · linarith
  constructor
  · rintro ⟨h₅,h₆⟩; linarith
  intro e
  constructor <;> linarith

theorem Grid.realized (h : Grid V A B o) (ha : RealizedFace A) (hb : RealizedFace B) :
    RealizedFace V := by
  obtain ⟨F,hF,nF,dF,K,S,hK,hS,fa,ga,eA,iA⟩ := ha
  obtain ⟨G,hG,nG,dG,L,T,hL,hT,fb,gb,eB,iB⟩ := hb
  obtain ⟨q,hq,hq'⟩ := independent_projection h.disjoint
  let π₁ := q.toAffineMap + AffineMap.const ℝ E (o-q o)
  let π₂ := AffineMap.id ℝ E - q.toAffineMap + AffineMap.const ℝ E (q o)
  let f := (fa.comp π₁).prod (fb.comp π₂)
  let g : F × G →ᵃ[ℝ] E := ga.comp AffineMap.fst + gb.comp AffineMap.snd -
    AffineMap.const ℝ (F × G) o
  have he (x) (hx : x ∈ A) (y) (hy : y ∈ B) : f (x+y-o) = (fa x,fb y) := by
    have e : q (x+y-o) = x-o + q o := by
      rw [show x+y-o=x-o+(y-o)+o by abel,map_add,map_add,hq _ (dir_mem hx h.left),
        hq' _ (dir_mem hy h.right),add_zero]
    change (fa (q (x+y-o)+(o-q o)),fb (x+y-o-q (x+y-o)+q o)) = _
    rw [e,show x-o+q o+(o-q o)=x by abel,show x+y-o-(x-o+q o)+q o=y by abel]
  refine ⟨F × G,inferInstance,inferInstance,inferInstance,_,_,hK.cartesian hL,hS.prod hT,
    f,g,?_,?_⟩
  · subst S T
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := h.parts hx
      rw [he _ ha _ hb]
      exact ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩
    rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    exact ⟨_,h.mem ha hb,(he _ ha _ hb).trans (Prod.ext ea eb)⟩
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := h.parts hz
  rw [he _ ha _ hb]
  change ga (fa a) + gb (fb b) - o = _
  rw [iA _ ha,iB _ hb]

def axisUnion (A : Set F) (B : Set G) : Set (F × G) :=
  (LinearMap.inl ℝ F G '' A) ∪ (LinearMap.inr ℝ F G '' B)

theorem HannerGen.axisUnion (h : HannerGen K) (k : HannerGen L) :
    HannerGen (Classification.axisUnion K L) :=
  (h.map _ LinearMap.inl_injective).free (k.map _ LinearMap.inr_injective) (axis_disjoint K L)

theorem TopSlice.axis (h : TopSlice K S) (k : TopSlice L T)
    {a : F →ₗ[ℝ] ℝ} {b : G →ₗ[ℝ] ℝ}
    (ha : ∀ x ∈ K, a x ≤ 1 ∧ (x ∈ S ↔ a x = 1))
    (hb : ∀ y ∈ L, b y ≤ 1 ∧ (y ∈ T ↔ b y = 1)) :
    TopSlice (axisUnion K L) (axisUnion S T) := by
  have hn : (axisUnion S T).Nonempty := (h.nonempty.image _).mono subset_union_left
  refine ⟨union_subset_union (image_mono h.sub) (image_mono k.sub),hn,a.coprod b,?_⟩
  intro p hp
  have on (p) (hp : p ∈ axisUnion S T) : a.coprod b p = 1 := by
    rcases hp with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · simpa using (ha x (h.sub hx)).2.mp hx
    simpa using (hb y (k.sub hy)).2.mp hy
  refine ⟨?_,fun he => on p he,?_⟩
  · rcases hp with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · simpa using (ha x hx).1
    simpa using (hb y hy).1
  intro e
  rcases hp with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
  · exact Or.inl ⟨x,(ha x hx).2.mpr (by simpa using e),rfl⟩
  exact Or.inr ⟨y,(hb y hy).2.mpr (by simpa using e),rfl⟩

end Kalai.Classification
