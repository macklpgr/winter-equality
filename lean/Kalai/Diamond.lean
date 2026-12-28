import Kalai.Extremes
import Kalai.Finite

/-!
# Grading of exposed faces of a finite configuration

The rank is the dimension of the linear span of the lifted points.
For a jump of two, two disjoint intermediate faces are supplied by the
extreme ratios. On the top span, every positive form vanishing on the
bottom is a nonnegative combination of their two exposing forms.
-/
noncomputable section
open Module Submodule
open scoped Classical
namespace Kalai.Exposed
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (v : ι → E) {A B D Y : Face v}

omit [Fintype ι] in
private theorem whole {A Y : Face v} (h : A ≤ Y)
    (hr : rank v Y = rank v A + 1) (f : E →ₗ[ℝ] ℝ)
    (ha : space v A ≤ LinearMap.ker f) {i : ι} (hi : i ∈ Y.val)
    (hout : v i ∉ space v A) (hf : f (v i) = 0) :
    space v Y ≤ LinearMap.ker f := by
  have ht : space v A < space v Y ⊓ LinearMap.ker f := by
    refine (le_inf (space_mono v h) ha).lt_of_not_ge ?_
    exact fun he => hout (he ⟨mem_space v hi,LinearMap.mem_ker.mpr hf⟩)
  have hl := finrank_lt_finrank_of_lt ht
  unfold rank at hr
  have e : space v Y ⊓ LinearMap.ker f = space v Y :=
    eq_of_le_of_finrank_le inf_le_left (by omega)
  exact e.ge.trans inf_le_right

private theorem step_face {A Y : Face v} (h : A < Y) :
    ∃ Z, A < Z ∧ Z ≤ Y ∧ rank v Z = rank v A + 1 := by
  have l := rank_strict v h
  by_cases he : rank v Y = rank v A + 1
  · exact ⟨Y,h,le_rfl,he⟩
  obtain ⟨Z,_,hz,hzy,_⟩ := extremes v h.le (by omega)
  obtain ⟨W,hw,hwz,e⟩ := step_face hz
  exact ⟨W,hw,hwz.trans hzy.le,e⟩
termination_by rank v Y
decreasing_by exact rank_strict v hzy

omit [Fintype ι] in
private theorem outside_val {A B : Face v} (hab : A < B) :
    ∃ i ∈ B.val, i ∉ A.val := by
  obtain ⟨i,hi,ho⟩ := exists_outside v (rank_strict v hab)
  exact ⟨i,hi,fun he => ho (mem_space v he)⟩

omit [Fintype ι] in
private theorem midpoint {A B Y : Face v} (hr : rank v Y = rank v A + 2)
    (hab : A < B) (hby : B < Y) : rank v B = rank v A + 1 := by
  have := rank_strict v hab
  have := rank_strict v hby
  omega

omit [Fintype ι] in
/-- Distinct elements at the middle rank only meet inside the lower face. -/
private theorem separate {A B D : Face v} (hab : A ≤ B) (had : A ≤ D)
    (rb : rank v B = rank v A + 1) (rd : rank v D = rank v A + 1)
    (ne : B ≠ D) {p : ι} (hp : p ∈ B.val) (hp' : p ∉ A.val) : p ∉ D.val := by
  intro hd
  have lt : A < B ⊓ D :=
    (le_inf hab had).lt_of_not_ge (fun le => hp' (le (show p ∈ (B ⊓ D).val from ⟨hp,hd⟩)))
  have h := rank_strict v lt
  have eb : B ⊓ D = B := (inf_le_left : B ⊓ D ≤ B).eq_of_not_lt
    (fun e => by have := rank_strict v e; omega)
  have ed : B ⊓ D = D := (inf_le_right : B ⊓ D ≤ D).eq_of_not_lt
    (fun e => by have := rank_strict v e; omega)
  exact ne (eb.symm.trans ed)

omit [Fintype ι] in
private theorem at_most_two {A B D Z Y : Face v} (hr : rank v Y = rank v A + 2)
    (hab : A < B) (hby : B < Y) (had : A < D) (hdy : D < Y) (haz : A < Z) (hzy : Z < Y)
    (ne : B ≠ D) : Z = B ∨ Z = D := by
  by_contra! hn
  have rb := midpoint v hr hab hby
  have rd := midpoint v hr had hdy
  have rz := midpoint v hr haz hzy
  obtain ⟨p,hp,hpa⟩ := outside_val v hab
  obtain ⟨q,hq,hqa⟩ := outside_val v had
  obtain ⟨i,hi,hia⟩ := outside_val v haz
  obtain ⟨f,hf,ef,kf⟩ := ker_of_face v B
  obtain ⟨g,hg,eg,kg⟩ := ker_of_face v D
  obtain ⟨h,hh,eh,kh⟩ := ker_of_face v Z
  have pf : f (v p) = 0 := (ef _).mp hp
  have qg : g (v q) = 0 := (eg _).mp hq
  have ih : h (v i) = 0 := (eh _).mp hi
  have pg : 0 < g (v p) := lt_of_le_of_ne (hg _)
    (Ne.symm (mt (eg _).mpr (separate v hab.le had.le rb rd ne hp hpa)))
  have qf : 0 < f (v q) := lt_of_le_of_ne (hf _)
    (Ne.symm (mt (ef _).mpr (separate v had.le hab.le rd rb ne.symm hq hqa)))
  have ph : 0 < h (v p) := lt_of_le_of_ne (hh _)
    (Ne.symm (mt (eh _).mpr (separate v hab.le haz.le rb rz hn.1.symm hp hpa)))
  have ig : 0 < g (v i) := lt_of_le_of_ne (hg _)
    (Ne.symm (mt (eg _).mpr (separate v haz.le had.le rz rd hn.2 hi hia)))
  let u := h (v q) / f (v q)
  let w := h (v p) / g (v p)
  let F := h - u • f - w • g
  have kA : space v A ≤ LinearMap.ker F := by
    intro x hx
    have xf := LinearMap.mem_ker.mp (kf (space_mono v hab.le hx))
    have xg := LinearMap.mem_ker.mp (kg (space_mono v had.le hx))
    have xh := LinearMap.mem_ker.mp (kh (space_mono v haz.le hx))
    simp [F,LinearMap.mem_ker,xf,xg,xh]
  have kB : space v B ≤ LinearMap.ker F := by
    apply whole v hab.le rb F kA hp (mt (mem_iff_space v).mpr hpa)
    simp [F,pf,w,div_mul_cancel₀ _ pg.ne']
  have kY : space v Y ≤ LinearMap.ker F := by
    apply whole v hby.le (by omega) F kB (hdy.le hq)
      (mt (mem_iff_space v).mpr (separate v had.le hab.le rd rb ne.symm hq hqa))
    simp [F,qg,u,div_mul_cancel₀ _ qf.ne']
  have e := LinearMap.mem_ker.mp (kY (mem_space v (hzy.le hi)))
  simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,ih] at e
  have hu : 0 ≤ u := div_nonneg (hh _) qf.le
  have hw : 0 < w := div_pos ph pg
  linarith only [e,mul_nonneg hu (hf i),mul_pos hw ig]

theorem diamond {A Y : Face v} (ha : A ≤ Y) (hr : rank v Y = rank v A + 2) :
    ∃ B D : Face v, B ≠ D ∧ Set.Ioo A Y = {B,D} := by
  obtain ⟨B,D,hb,hby,hd,hdy,ne⟩ := extremes v ha hr.ge
  refine ⟨B,D,ne,?_⟩
  ext Z
  rw [Set.mem_Ioo,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · exact fun h => at_most_two v hr hb hby hd hdy h.1 h.2 ne
  rintro (rfl|rfl)
  · exact ⟨hb,hby⟩
  · exact ⟨hd,hdy⟩

variable [Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))]

/-- The rank counts the dimension of the linear span of the exposed indices. -/
def grading {r : ℕ} (hr : rank v ⊤ = r) : Grading (Face v) r where
  rk := rank v
  bot := rank_bot v
  top := hr
  strict := rank_strict v
  step := step_face v
  diamond := diamond v

end Kalai.Exposed
