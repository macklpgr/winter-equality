import Kalai.ClassificationCenter

/-! # A finite alternative to comparing normal fans -/
noncomputable section
open scoped Classical Pointwise
open Set Module
namespace Kalai.Classification

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V A B C : Set E} {x y z : E}

/-- An objective with a unique minimizer in A but a tie in B. -/
def Tie (A B : Set E) : Prop :=
  ∃ p : Aff E, ∃ a ∈ A, ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧
    (∀ x ∈ A, p a ≤ p x ∧ (p a = p x → x = a)) ∧
    (∀ x ∈ B, p u ≤ p x) ∧ p u = p v

/-- Match every coordinate that varies on the target. -/
def Tracks (V A B : Set E) : Prop :=
  ∀ x ∈ A, ∃ y ∈ B, ∀ f : Aff E, Bits V f → Varies B f → f x = f y

variable {f p : Aff E}

theorem Tracks.refl (V A : Set E) : Tracks V A A :=
  fun x hx => ⟨x,hx,fun _ _ _ => rfl⟩

theorem Tracks.mono (h : Tracks V A B) (s : C ⊆ A) : Tracks V C B :=
  fun _ hx => h _ (s hx)

theorem Tracks.trans (h : Tracks V A B) (k : Tracks V B C)
    (hv : ∀ f : Aff E, Bits V f → Varies C f → Varies B f) : Tracks V A C := by
  intro x hx
  obtain ⟨y,hy,e⟩ := h _ hx
  obtain ⟨z,hz,d⟩ := k _ hy
  exact ⟨z,hz,fun f hf he => (e f hf (hv f hf he)).trans (d f hf he)⟩

theorem Tracks.union (h : Tracks V A C) (k : Tracks V B C) : Tracks V (A ∪ B) C :=
  fun x hx => hx.elim (h x) (k x)

/-- Tilting an objective by a suitably scaled binary map keeps its unique
minimizer on one set and creates a tie on the other. -/
private theorem tilt (hf : Bits V f) (ha : A ⊆ V) (hb : B ⊆ V) (fin : B.Finite)
    (hv : Varies B f) (hx : x ∈ A) (hy : y ∈ B)
    (hp : ∀ a ∈ A, p x ≤ p a ∧ (p x = p a → a = x))
    (hq : ∀ a ∈ B, p y ≤ p a) (e : f x = 0) (d : f y = 1) : Tie A B := by
  have hn : {z ∈ B | f z = 0}.Nonempty := (hv.both (hf.mono hb)).1
  obtain ⟨z,hz,hz'⟩ := finite_min (fin.subset (sep_subset _ _)) hn p
  let g := p + (p z - p y) • f
  have eval (a) : g a = p a + (p z - p y) * f a := rfl
  have pos := sub_nonneg.mpr (hq z hz.1)
  have gx : g x = p x := by rw [eval,e,mul_zero,add_zero]
  have gy : g y = p z := by rw [eval,d,mul_one,add_sub_cancel]
  refine ⟨g,x,hx,y,hy,z,hz.1,fun h => one_ne_zero (d.symm.trans (h.symm ▸ hz.2)),?_,?_,?_⟩
  · intro a aa
    have ge : p a ≤ g a := le_add_of_nonneg_right (mul_nonneg pos (hf.bound (ha aa)).1)
    rw [gx]
    exact ⟨(hp _ aa).1.trans ge,fun h => (hp _ aa).2
      ((hp _ aa).1.antisymm (ge.trans_eq h.symm))⟩
  · intro b bb
    rw [gy,eval]
    rcases hf _ (hb bb) with he|he
    · rw [he,mul_zero,add_zero];exact hz' _ ⟨bb,he⟩
    rw [he,mul_one];linarith only [hq _ bb]
  rw [gy,eval,hz.2,mul_zero,add_zero]

variable [FiniteDimensional ℝ E]

theorem Config.tracks (h : Config V) (ha : A ⊆ V) (hb : B ⊆ V) (hn : B.Nonempty)
    (nt : ¬ Tie A B) : Tracks V A B := by
  intro x hx
  obtain ⟨p,hp⟩ := (h.vertex (ha hx)).expose
  have he := (hp x (ha hx)).2.mp (mem_singleton x)
  have e (z) (hz : z ∈ A) : p x ≤ p z ∧ (p x = p z → z = x) := by
    rw [he]
    exact ⟨(hp _ (ha hz)).1,fun h => (hp _ (ha hz)).2.mpr h.symm⟩
  have fin := h.finite.subset hb
  obtain ⟨y,hy,hq⟩ := finite_min fin hn p
  refine ⟨y,hy,?_⟩
  intro f hf hv
  rcases hf x (ha hx) with r|r <;> rcases hf y (hb hy) with s|s
  · exact r.trans s.symm
  · exact (nt (tilt hf ha hb fin hv hx hy e hq r s)).elim
  · exact (nt (tilt hf.compl ha hb fin hv.compl hx hy e hq
      (by rw [complBit_apply,r,sub_self]) (by rw [complBit_apply,s,sub_zero]))).elim
  exact r.trans s.symm

end Kalai.Classification
