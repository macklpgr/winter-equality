import Kalai.ClassificationMass

/-! # Equal-mass groups and differences between groups -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

open Submodule
variable {H Y Z : Set E} {m t f : Aff E}

private theorem bits_increment {a b : ℝ} (ha : Heights.Binary a) (hb : Heights.Binary b)
    (e : 0 < a-b) : a-b = 1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at *

variable [FiniteDimensional ℝ E]

/-- A displacement in the direction of the bottom layer has at most one
active block when it does not move mass from one block to the other. -/
theorem Facet.pure (h : Facet V H t) (k : Mass H A B m)
    (hx : x ∈ Far V t) (hy : y ∈ Far V t) (e : m x = m y) :
    x-y ∈ directions A ∨ x-y ∈ directions B := by
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp
    (k.dir (h.parallel hx hy) (by rw [aff_sub,e,sub_self]))
  by_cases na : a = 0
  · right;rw [← eq,na,zero_add];exact hb
  by_cases nb : b = 0
  · left;rw [← eq,nb,add_zero];exact ha
  exfalso
  obtain ⟨f,hf,lf⟩ := h.cfg.bits_separate (Ne.symm na)
  obtain ⟨g,hg,lg⟩ := h.cfg.bits_separate (Ne.symm nb)
  have fa : 0 < f.linear a := by simpa only [sub_zero,aff_sub] using
    (show 0 < f.linear (a-0) by rw [aff_sub];exact sub_pos.mpr lf)
  have gb : 0 < g.linear b := by simpa only [sub_zero,aff_sub] using
    (show 0 < g.linear (b-0) by rw [aff_sub];exact sub_pos.mpr lg)
  obtain ⟨p,hp,pa,pb⟩ := h.extend_left k.join (hf.mono (k.join.sub.trans h.sub))
  have pe : p x - p y = f.linear a := by
    rw [← aff_sub,← eq,map_add,dir_congr pa ha,show p.linear b = 0 from dir_const pb hb,add_zero]
  have one : f.linear a = 1 := by
    rw [← pe]
    exact bits_increment (hp _ hx.1) (hp _ hy.1) (fa.trans_eq pe.symm)
  obtain ⟨u,hu,ua,ub⟩ := h.extend_blocks k.join (hf.mono (k.join.sub.trans h.sub))
    (hg.mono (k.join.symm.sub.trans h.sub))
  have le : u x - u y ≤ 1 :=
    (sub_le_self _ (hu.bound hy.1).1).trans (hu.bound hx.1).2
  rw [← aff_sub,← eq,map_add,dir_congr ua ha,dir_congr ub hb,one] at le
  linarith only [le,gb]

omit [FiniteDimensional ℝ E] in
theorem pure_set (hp : ∀ x ∈ Y, ∀ y ∈ Y, x-y ∈ directions A ∨ x-y ∈ directions B) :
    directions Y ≤ directions A ∨ directions Y ≤ directions B := by
  by_cases h : ∀ x ∈ Y, ∀ y ∈ Y, x-y ∈ directions A
  · left
    apply span_le.mpr
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hz
    exact h x hx y hy
  push Not at h
  obtain ⟨a,ha,b,hb,hn⟩ := h
  have ab := (hp a ha b hb).resolve_left hn
  have m (x) (hx : x ∈ Y) : x-b ∈ directions B := by
    rcases hp a ha x hx with ax|ax
    · exact (hp x hx b hb).resolve_left
        (fun xb => hn (by simpa using (directions A).add_mem ax xb))
    simpa using (directions B).sub_mem ab ax
  right
  apply span_le.mpr
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hz
  simpa using (directions B).sub_mem (m x hx) (m y hy)

private theorem real_binary {a b c : ℝ} (ha : Heights.Binary a) (hb : Heights.Binary b)
    (he : a-b = c) (hc : 0 ≤ c) : Heights.Binary c := by
  subst c
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [Heights.Binary] at *

private theorem lift_left (h : Facet V H t) (k : Joins H A B) (hx : x ∈ Far V t)
    (hy : y ∈ Far V t) {a b : E} (ha : a ∈ hull A) (hb : b ∈ hull B)
    (e : x-y = a-b) : a ∈ A := by
  have cfg := h.bottom.patch k.patch k.left
  apply cfg.mem_of_bits
  intro f hf
  obtain ⟨u,hu,ua,ub⟩ := h.extend_left k hf
  have q := congrArg u.linear e
  rw [aff_sub,aff_sub,aff_agree_hull ua ha,aff_eq_hull ub b hb,sub_zero] at q
  exact real_binary (hu _ hx.1) (hu _ hy.1) q (hf.on_hull ha).1

theorem Facet.transfer (h : Facet V H t) (k : Mass H A B m)
    (hx : x ∈ Far V t) (hy : y ∈ Far V t) (ex : m x = 1) (ey : m y = 0) :
    ∃ a ∈ A, ∃ b ∈ B, x-y = a-b := by
  obtain ⟨a,ha,b,hb,e⟩ := h.width hx.1 hy.1 (hx.2.trans hy.2.symm)
  have q := congrArg m.linear e
  rw [aff_sub,aff_sub,ex,ey] at q
  have hi := (k.bits.on_hull ha).2
  have lo := (k.bits.on_hull hb).1
  have am := k.one_hull ha (by linarith only [hi,lo,q])
  have bm := k.zero_hull hb (by linarith only [hi,lo,q])
  refine ⟨a,lift_left h k.join hx hy am bm e,b,lift_left h k.join.symm hy hx bm am ?_,e⟩
  rw [← neg_sub x y,e,neg_sub]

/-- The upper layer is partitioned by the mass of the first block. -/
structure Wings (V H A B Y Z : Set E) (t m : Aff E) : Prop where
  facet : Facet V H t
  mass : Mass H A B m
  left : Y.Nonempty
  right : Z.Nonempty
  eq : Far V t = Y ∪ Z
  one : ∀ x ∈ Y, m x = 1
  zero : ∀ x ∈ Z, m x = 0

omit [FiniteDimensional ℝ E] in
theorem Wings.symm (w : Wings V H A B Y Z t m) : Wings V H B A Z Y t (complBit m) :=
  ⟨w.facet,w.mass.symm,w.right,w.left,w.eq.trans (Set.union_comm _ _),
    fun _ hx => by rw [complBit_apply,w.zero _ hx,sub_zero],
    fun _ hx => by rw [complBit_apply,w.one _ hx,sub_self]⟩

omit [FiniteDimensional ℝ E] in
theorem Wings.sub (w : Wings V H A B Y Z t m) : Y ⊆ Far V t :=
  w.eq.symm ▸ Set.subset_union_left

theorem Wings.pure (w : Wings V H A B Y Z t m) :
    directions Y ≤ directions A ∨ directions Y ≤ directions B :=
  pure_set (fun x hx y hy => w.facet.pure w.mass (w.sub hx) (w.sub hy)
    ((w.one x hx).trans (w.one y hy).symm))

theorem Wings.cross (w : Wings V H A B Y Z t m) (hx : x ∈ Y) (hy : y ∈ Z) :
    ∃ a ∈ A, ∃ b ∈ B, x-y = a-b :=
  w.facet.transfer w.mass (w.sub hx) (w.symm.sub hy) (w.one _ hx) (w.zero _ hy)

theorem Facet.wings (h : Facet V H t) (k : Joins H A B) (ns : ¬ Split V) :
    ∃ Y Z : Set E, ∃ m : Aff E, Wings V H A B Y Z t m := by
  obtain ⟨m,hm,mb⟩ := h.mass k
  by_cases v : Varies (Far V t) m
  · obtain ⟨⟨b,hb,eb⟩,⟨a,ha,ea⟩⟩ := v.both (mb.mono (sep_subset _ _))
    refine ⟨{x ∈ Far V t | m x = 1},{x ∈ Far V t | m x = 0},m,
      h,hm,⟨a,ha,ea⟩,⟨b,hb,eb⟩,?_,fun _ hx => hx.2,fun _ hx => hx.2⟩
    exact Set.Subset.antisymm (fun x hx => (mb x hx.1).symm.imp (fun e => ⟨hx,e⟩)
      (fun e => ⟨hx,e⟩)) (union_subset (sep_subset _ _) (sep_subset _ _))
  rcases pure_set (Y := Far V t) (fun _ hx _ hy =>
      h.pure hm hx hy (same_of_not_varies v hx hy)) with d|d
  · exact (ns (h.inactive k d)).elim
  exact (ns (h.inactive k.symm d)).elim

end Kalai.Classification
