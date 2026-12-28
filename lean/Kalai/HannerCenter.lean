import Kalai.HannerBase

/-! # Centrally symmetric models are Hanner polytopes after translation -/
noncomputable section
open scoped Classical Pointwise
open Set Module Submodule
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B : Set E} {c d o : E}

theorem Model.finite (h : Model V) : V.Finite := by
  induction h with
  | point _ => exact finite_singleton _
  | @grid V A B o h _ _ ia ib =>
    apply (Set.Finite.image2 (fun a b => a+b-o) ia ib).subset
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := h.parts hx
    exact ⟨a,ha,b,hb,rfl⟩
  | join h _ _ ia ib | free h _ _ ia ib => rw [h.eq]; exact ia.union ib

theorem Model.nonempty (h : Model V) : V.Nonempty := by
  induction h with
  | point x => exact ⟨x,rfl⟩
  | grid h _ _ _ _ => exact ⟨_,h.sub h.left⟩
  | join h _ _ ia _ | free h _ _ ia _ => exact ia.mono h.sub

theorem Centered.eq_center (hc : Centered V c) (hd : Centered V d)
    (hfin : V.Finite) (hne : V.Nonempty) : c = d := by
  by_contra hn
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_point hn
  obtain ⟨x,hx,hm⟩ := finite_max hfin hne f
  have hl := hm _ (hd _ (hc _ hx))
  rw [map_sub,map_add,map_sub,map_add] at hl
  linarith only [hl,hf]

def moved (c : E) (V : Set E) : Set E := (fun x => x-c) '' V

theorem Centered.moved_le (h : Centered A c) : span ℝ (moved c A) ≤ directions A := by
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h.in_dir hx

theorem Grid.center_left (h : Grid V A B o) (hc : Centered V c)
    {a b : E} (ha : a ∈ A) (hb : b ∈ B) (he : a+b=c+c) :
    Centered A ((2:ℝ)⁻¹ • (a+o)) := by
  intro x hx
  obtain ⟨u,hu,v,hv,eq⟩ := h.parts (hc x (h.sub hx))
  have ee : x-o+(u-a) = b-v := by
    rw [← he] at eq
    rw [show x-o+(u-a) = b-v + (u+v-o) - (a+b-x) by abel,eq,add_sub_cancel_right]
  have hz := Submodule.disjoint_def.mp h.disjoint _ ((directions A).add_mem
    (dir_mem hx h.left) (dir_mem hu ha)) (ee.symm ▸ dir_mem hb hv)
  have e : (2:ℝ)⁻¹ • (a+o) + (2:ℝ)⁻¹ • (a+o) - x = u := by
    rw [show (2:ℝ)⁻¹ • (a+o) + (2:ℝ)⁻¹ • (a+o) = a+o by module,
      show a+o-x = u-(x-o+(u-a)) by abel,hz,sub_zero]
  rwa [e]

theorem Grid.nontrivial (h : Grid V A B o) (a : E) : ∃ x ∈ A, x ≠ a := by
  obtain ⟨x,hx,hn⟩ := h.left_extra
  by_cases e : o = a
  · exact ⟨x,hx,hn.trans_eq e⟩
  exact ⟨o,h.left,e⟩

theorem Grid.center_product (h : Grid V A B o) (hc : Centered V c) :
    ∃ d e : E, Centered A d ∧ Centered B e ∧ moved c V = moved d A + moved e B := by
  obtain ⟨a,ha,b,hb,he⟩ := h.parts (hc o (h.sub h.left))
  have eq : a+b = c+c := by simpa only [sub_left_inj] using he.symm
  let d := (2:ℝ)⁻¹ • (a+o)
  let e := (2:ℝ)⁻¹ • (b+o)
  have de : d+e = c+o := by
    unfold d e
    rw [← smul_add,show a+o+(b+o)=a+b+(o+o) by abel,eq]
    module
  refine ⟨d,e,h.center_left hc ha hb eq,h.symm.center_left hc hb ha ((add_comm _ _).trans eq),?_⟩
  have formula (x y : E) : x+y-o-c = (x-d)+(y-e) := by
    rw [show (x-d)+(y-e)=x+y-(d+e) by abel,de]
    abel
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := h.parts hx
    exact Set.mem_add.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,(formula a b).symm⟩
  intro hz
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_add.mp hz
  exact ⟨_,h.mem ha hb,formula a b⟩

theorem Joins.antipodes (h : Joins V A B) (hc : Centered V c)
    {a b : E} (ha : a ∈ A) (hb : b ∈ B) : c+c-a = b := by
  obtain ⟨f,hf,hg⟩ := h.glue 0 (AffineMap.const ℝ E 1)
  have fA (x) (hx : x ∈ A) : f x = 0 := hf hx
  have fB (x) (hx : x ∈ B) : f x = 1 := hg hx
  have a' := hc a (h.sub ha)
  have b' := hc b (h.symm.sub hb)
  rw [h.eq] at a' b'
  have e : f (c+c-a) = f (c+c-b)+1 := by
    rw [aff_add_sub,aff_add_sub,fA _ ha,fB _ hb]
    ring
  have aB : c+c-a ∈ B := by
    rcases a' with ha'|ha'
    · rcases b' with hb'|hb'
      · linarith only [e,fA _ ha',fA _ hb']
      linarith only [e,fA _ ha',fB _ hb']
    exact ha'
  have bA : c+c-b ∈ A := by
    rcases b' with hb'|hb'
    · exact hb'
    linarith only [e,fB _ aB,fB _ hb']
  have hs : c+c-a-b = c+c-b-a := by abel
  have aa := dir_hom (dir_mem bA ha)
  rw [← hs] at aa
  have hz := Submodule.disjoint_def.mp h.disjoint _ aa (dir_hom (dir_mem aB hb))
  exact sub_eq_zero.mp (congrArg Prod.fst hz)

theorem Joins.center_segment (h : Joins V A B) (hc : Centered V c) :
    HannerGen (moved c V) := by
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  have he := h.antipodes hc ha hb
  have nz : a-c ≠ 0 := by
    intro hz
    have := sub_eq_zero.mp hz
    have ab : a = b := by rw [← he,this]; abel
    exact h.not_right ha (ab.symm ▸ hb)
  have be : b-c = -(a-c) := by rw [← he]; abel
  have eq : moved c V = {a-c,-(a-c)} := by
    ext x
    simp only [mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [h.eq] at hy
      rcases hy with hy|hy
      · left
        rw [← h.symm.antipodes hc hb hy,h.symm.antipodes hc hb ha]
      right
      rw [← h.antipodes hc ha hy,he]; exact be
    rintro (rfl|rfl)
    · exact ⟨a,h.sub ha,rfl⟩
    exact ⟨b,h.symm.sub hb,be⟩
  rw [eq]
  exact HannerGen.segment nz

theorem Model.centeredGen (h : Model V) (hc : Centered V c)
    (hne : ∃ x ∈ V, x ≠ c) : HannerGen (moved c V) := by
  induction h generalizing c with
  | point x =>
    obtain ⟨y,hy,hn⟩ := hne
    have hy' : y = x := hy
    subst y
    have he : c+c-x=x := hc x rfl
    have hz : x = c := by
      rw [show x = (2:ℝ)⁻¹ • (x+x) by module,← sub_eq_iff_eq_add.mp he]
      module
    exact (hn hz).elim
  | grid g _ _ ia ib =>
    obtain ⟨d,e,hd,he,eq⟩ := g.center_product hc
    rw [eq]
    exact (ia hd (g.nontrivial d)).prod (ib he (g.symm.nontrivial e))
      (g.disjoint.mono hd.moved_le he.moved_le)
  | join g _ _ _ _ => exact g.center_segment hc
  | @free V A B z h a b ia ib =>
    have hz : Centered V z := by
      rw [h.eq]
      exact fun x hx => hx.imp (h.left_symm x) (h.right_symm x)
    have e := hc.eq_center hz (Model.free h a b).finite (Model.free h a b).nonempty
    subst c
    have eq : moved z V = moved z A ∪ moved z B := by rw [moved,h.eq,image_union]; rfl
    rw [eq]
    exact (ia h.left_symm h.left).free (ib h.right_symm h.right)
      (h.disjoint.mono h.left_symm.moved_le h.right_symm.moved_le)

theorem Model.centered (h : Model V) (hc : Centered V c) (hne : ∃ x ∈ V, x ≠ c) :
    Hanner (hull ((fun x => x-c) '' V)) := ⟨_,h.centeredGen hc hne,rfl⟩

end Kalai.Classification
