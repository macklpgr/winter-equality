import Kalai.ClassificationRect

/-! # Opposing ties force incompatible binary extensions -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

variable {o d : E} {t : Aff E} {H R S : Set E}

structure LayerGrid (V H A B R S : Set E) (t : Aff E) (o d : E) : Prop where
  facet : Facet V H t
  base : Grid H A B o
  far : Rectangle (Far V t) R S d
  first : directions R ≤ directions A
  second : directions S ≤ directions B

theorem LayerGrid.symm (h : LayerGrid V H A B R S t o d) :
    LayerGrid V H B A S R t o d :=
  ⟨h.facet,h.base.symm,h.far.symm,h.second,h.first⟩

theorem LayerGrid.stack (h : LayerGrid V H A B R S t o d) (f g : Aff E) (i j : ℝ) :
    ∃ l : Aff E, (∀ a ∈ A, ∀ b ∈ B, l (a+b-o) = f a + g b + i) ∧
      (∀ r ∈ R, ∀ s ∈ S, l (r+s-d) = f r + g s + j) := by
  obtain ⟨p,hp,hq⟩ := independent_forms h.base.disjoint f.linear g.linear
  let m := f o + g o - p o + i
  let n := f d + g d - p d + j
  let l := p.toAffineMap + AffineMap.const ℝ E m + (n-m) • t
  have eval (x) : l x = p x + m + (n-m) * t x := rfl
  refine ⟨l,?_,?_⟩
  · intro a ha b hb
    have e := hp _ (dir_mem ha h.base.left)
    have u := hq _ (dir_mem hb h.base.right)
    rw [map_sub,aff_sub] at e u
    rw [eval,h.facet.zero (h.base.mem ha hb),mul_zero,add_zero,map_sub,map_add]
    dsimp [m];linarith only [e,u]
  intro r hr s hs
  have e := hp _ (h.first (dir_mem hr h.far.left))
  have u := hq _ (h.second (dir_mem hs h.far.right))
  rw [map_sub,aff_sub] at e u
  rw [eval,(h.far.mem hr hs).2,mul_one,map_sub,map_add]
  dsimp [m,n];linarith only [e,u]

variable [FiniteDimensional ℝ E]

/-- A mixed face with variation only in B downstairs and only in R upstairs
admits a binary map varying in both directions. Its extension would vary in
both independent factors of the bottom rectangle. -/
theorem LayerGrid.no_opposing (h : LayerGrid V H A B R S t o d)
    (low : Tie A R) (high : Tie S B) : False := by
  obtain ⟨p,a,ha,u,hu,v,hv,uv,pa,pu,pv⟩ := low
  obtain ⟨q,s,hs,b,hb,c,hc,bc,qs,qb,qc⟩ := high
  obtain ⟨l,lb,lt⟩ := h.stack p q (-(p a + q b)) (-(p u + q s))
  have lp (x) (hx : x ∈ V) : 0 ≤ l x := by
    rcases h.facet.cases hx with h0|h1
    · obtain ⟨i,hi,j,hj,rfl⟩ := h.base.parts h0
      rw [lb i hi j hj]
      exact sub_nonneg.mpr (add_le_add (pa i hi).1 (qb j hj))
    obtain ⟨i,hi,j,hj,rfl⟩ := h.far.parts h1
    rw [lt i hi j hj]
    exact sub_nonneg.mpr (add_le_add (pu i hi) (qs j hj).1)
  obtain ⟨f,hf,fne⟩ := h.facet.cfg.bits_separate uv
  obtain ⟨g,hg,gne⟩ := h.facet.cfg.bits_separate bc
  obtain ⟨w,wb,wt⟩ := h.stack f g (-f a) (-g s)
  have bw : Bits {x ∈ V | l x = 0} w := by
    rintro x ⟨hx,e⟩
    rcases h.facet.cases hx with h0|h1
    · obtain ⟨i,hi,j,hj,rfl⟩ := h.base.parts h0
      rw [lb i hi j hj] at e
      have eq := (pa i hi).2 (by linarith only [e,(pa i hi).1,qb j hj])
      rw [wb i hi j hj,eq,add_neg_cancel_comm]
      exact hg _ (h.facet.sub (h.base.symm.sub hj))
    obtain ⟨i,hi,j,hj,rfl⟩ := h.far.parts h1
    rw [lt i hi j hj] at e
    have eq := (qs j hj).2 (by linarith only [e,(qs j hj).1,pu i hi])
    rw [wt i hi j hj,eq,add_neg_cancel_right]
    exact hf _ (h.far.sub hi).1
  obtain ⟨r,e,br⟩ := h.facet.cfg.extend (Cut V l lp) bw
  have er (i) (hi : i ∈ R) (e' : p u = p i) : r i + r s - r d = f i := by
    have eq := e (show i+s-d ∈ {x ∈ V | l x = 0} from
      ⟨(h.far.mem hi hs).1,by rw [lt i hi s hs,← e',add_neg_cancel]⟩)
    rw [aff_add_sub,wt i hi s hs,add_neg_cancel_right] at eq
    exact eq
  have eb (j) (hj : j ∈ B) (e' : q b = q j) : r a + r j - r o = g j := by
    have eq := e (show a+j-o ∈ {x ∈ V | l x = 0} from
      ⟨h.facet.sub (h.base.mem ha hj),by rw [lb a ha j hj,← e',add_neg_cancel]⟩)
    rw [aff_add_sub,wb a ha j hj,add_neg_cancel_comm] at eq
    exact eq
  have vary : Varies R r := ⟨u,hu,v,hv,by linarith only [er _ hu rfl,er _ hv pv,fne]⟩
  exact h.base.rect.flat (br.mono h.facet.sub) (varies_of_dirs h.first vary)
    ⟨b,hb,c,hc,by linarith only [eb _ hb rfl,eb _ hc qc,gne]⟩

theorem LayerGrid.split_of_nontrivial (h : LayerGrid V H A B R S t o d)
    (hn : R.Nontrivial) : Split V := by
  have bot : H ⊆ V := h.facet.sub
  have top : Far V t ⊆ V := sep_subset _ _
  have left := h.facet.cfg
  by_cases lo : Tie A R
  · have eq := left.tracks (h.far.symm.sub.trans top) (h.base.symm.sub.trans bot)
      ⟨o,h.base.right⟩ (h.no_opposing lo)
    have nb := (Set.nontrivial_iff_exists_ne h.base.right).mpr h.base.right_extra
    apply left.factor (h.base.symm.proper.trans_subset bot) nb
    suffices k : Tracks V (H ∪ Far V t) B from by rwa [← h.facet.union] at k
    apply (h.base.symm.rect.tracks bot).union
    intro x hx
    obtain ⟨r,hr,s,hs,rfl⟩ := h.far.parts hx
    obtain ⟨b,hb,e⟩ := eq s hs
    refine ⟨b,hb,?_⟩
    intro f hf hv
    have u := zero_of_not_varies (h.base.symm.rect.flat (hf.mono bot) hv)
      (h.first (dir_mem hr h.far.left))
    rw [aff_sub,sub_eq_zero] at u
    rw [aff_add_sub,u,add_sub_cancel_left,e f hf hv]
  have eq := left.tracks (h.base.sub.trans bot) (h.far.sub.trans top) ⟨d,h.far.left⟩ lo
  apply left.factor (h.far.sub.trans_ssubset h.facet.far_proper) hn
  suffices k : Tracks V (H ∪ Far V t) R from by rwa [← h.facet.union] at k
  exact ((h.base.rect.tracks bot).trans eq
    (fun _ _ => varies_of_dirs h.first)).union (h.far.tracks top)

theorem LayerGrid.split (h : LayerGrid V H A B R S t o d) : Split V := by
  by_cases hr : R.Nontrivial
  · exact h.split_of_nontrivial hr
  by_cases hs : S.Nontrivial
  · exact h.symm.split_of_nontrivial hs
  apply h.facet.pyramid
  apply Set.not_nontrivial_iff.mpr
  have eq (x) (hx : x ∈ Far V t) : x = d := by
    obtain ⟨r,hr',s,hs',rfl⟩ := h.far.parts hx
    rw [Set.not_nontrivial_iff.mp hr hr' h.far.left,
      Set.not_nontrivial_iff.mp hs hs' h.far.right,add_sub_cancel_right]
  exact fun x hx y hy => (eq x hx).trans (eq y hy).symm

theorem Facet.grid_split (h : Facet V H t) (g : Grid H A B o) : Split V := by
  obtain ⟨b,hb⟩ := h.far
  have layers : LayerGrid V H A B (Slice (Far V t) A b) (Slice (Far V t) B b) t o b :=
    ⟨h,g,h.rectangle g hb,slice_dirs _ _ _,slice_dirs _ _ _⟩
  exact layers.split

end Kalai.Classification
