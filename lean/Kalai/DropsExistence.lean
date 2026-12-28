import Kalai.Drops

/-!
# Unconstrained range of the drop map

Even boundary words with zero drops can be realized by taking one
endpoint of the interval of affine extensions. Positive words admit
exactly one realization.
-/
noncomputable section
open scoped Classical
open Set Module Funk Kalai.Heights Kalai.Exposed
namespace Kalai.Winter

variable {n : ℕ} {ι : Type} [Fintype ι] (p : ι → Space n)

private theorem lower_contact {A Y : Cell p} (h : A < Y)
    (g : Form (Space n)) {b : ℝ} (hb : ∀ j ∈ A.val, b ≤ g (lift p j)) :
    ∃ G : Form (Space n), minimumAt p Y G b ∧ ∀ j ∈ A.val, G (lift p j) = g (lift p j) := by
  obtain ⟨f,hf,he,_⟩ := ker_of_face (lift p) A
  let S := Finset.univ.filter (fun i => i ∈ Y.val ∧ i ∉ A.val)
  have mem (i : ι) : i ∈ S ↔ i ∈ Y.val ∧ i ∉ A.val := by simp [S]
  obtain ⟨j,hj,ho⟩ := outside p h
  let t (i : ι) := (b - g (lift p i)) / f (lift p i)
  obtain ⟨i,hi,ht⟩ := S.exists_max_image t ⟨j,(mem j).mpr ⟨hj,ho⟩⟩
  have hpos := slack_pos p hf he ((mem i).mp hi).2
  let G := g + t i • f
  have eq (k) (hk : k ∈ A.val) : G (lift p k) = g (lift p k) := by
    simp [G,(he k).mp hk]
  refine ⟨G,⟨?_,i,((mem i).mp hi).1,?_⟩,eq⟩
  · intro k hk
    by_cases hka : k ∈ A.val
    · exact (hb k hka).trans_eq (eq k hka).symm
    have hle : b - g (lift p k) ≤ t i * f (lift p k) :=
      (div_le_iff₀ (slack_pos p hf he hka)).mp (ht k ((mem k).mpr ⟨hk,hka⟩))
    change b ≤ g (lift p k) + t i * f (lift p k)
    linarith only [hle]
  · change g (lift p i) + (b - g (lift p i)) / f (lift p i) * f (lift p i) = b
    rw [div_mul_cancel₀ _ hpos.ne',add_sub_cancel]

private theorem lower_prefix (F : FullFlagWithTop (body p))
    {b : Fin (n+1) → ℝ} (hb : ∀ i : Fin n, b i.succ ≤ b i.castSucc) (k : Fin (n+1)) :
    ∃ g : Form (Space n), ∀ j ≤ k, minimumAt p (row p F j) g (b j) := by
  induction k using Fin.induction with
  | zero =>
    obtain ⟨j,hj⟩ := row_nonempty p F 0
    refine ⟨evalForm 0 (b 0),fun i hi => ?_⟩
    rw [le_antisymm hi (Fin.zero_le _)]
    exact ⟨fun i _ => by simp,j,hj,by simp⟩
  | succ i ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨G,hm,he⟩ := lower_contact p (row_strict p F i.castSucc_lt_succ) g
      (fun j hj => (hb i).trans ((hg _ le_rfl).1 j hj))
    refine ⟨G,fun k hk => ?_⟩
    rcases hk.eq_or_lt with rfl|lt
    · exact hm
    have hle : k ≤ i.castSucc := by change k.val < i.val+1 at lt; exact Nat.le_of_lt_succ lt
    have ee (t) (ht : t ∈ (row p F k).val) := he t ((row_strict p F).monotone hle ht)
    obtain ⟨ha,t,ht,hzero⟩ := hg _ hle
    exact ⟨fun s hs => (ha s hs).trans_eq (ee s hs).symm,t,ht,(ee t ht).trans hzero⟩

theorem drops_exists {P : Set (Space n)} (hp : IsFinitePolytope P)
    (F : FullFlagWithTop P) {a : Space n} (ha : ∀ i, 0 ≤ a i) :
    ∃ u, drops F u = a := by
  obtain ⟨S,rfl⟩ := finite_generators hp
  let p : S → Space n := Subtype.val
  let f (k : ℕ) := if h : k < n then a ⟨k,h⟩ else 0
  let b (i : Fin (n+1)) := -∑ j ∈ Finset.range i.val, f j
  have eq (i : Fin n) : b i.castSucc - b i.succ = a i := by
    simp only [b,Fin.val_castSucc,Fin.val_succ,Finset.sum_range_succ]
    rw [show f i.val = a i from dite_eq_left i.isLt]
    ring
  obtain ⟨g,hg⟩ := lower_prefix p F (b:=b)
    (fun i => sub_nonneg.mp ((ha i).trans_eq (eq i).symm)) (Fin.last n)
  obtain ⟨u,c,rfl⟩ := form_repr g
  refine ⟨u,?_⟩
  funext i
  have e (j) := minimum_low p F (hg j (Fin.le_last _))
  unfold drops
  linarith only [e i.castSucc,e i.succ,eq i]

theorem drops_exists_unique {P : Set (Space n)} (hp : IsFinitePolytope P)
    (F : FullFlagWithTop P) {a : Space n} (ha : ∀ i, 0 < a i) :
    ∃! u, drops F u = a := by
  obtain ⟨u,hu⟩ := drops_exists hp F (fun i => (ha i).le)
  exact ⟨u,hu,fun v hv => drops_inj hp F (hv.symm ▸ ha) (hv.trans hu.symm)⟩

end Kalai.Winter
