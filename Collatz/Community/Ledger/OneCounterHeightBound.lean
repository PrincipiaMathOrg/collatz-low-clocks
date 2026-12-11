import Mathlib

/-! A height bound for one-counter reachability without zero tests.

A finite control type `S` and a relation `M s d t` (move from control `s` to
control `t` changing the natural height by `d ∈ {-1,0,1}`, independently of the
height) define a graph on `S × ℕ`. Any path from `(s,0)` to `(t,0)` has a
witness all of whose vertices have height at most `(card S)^2`.

The proof iterates a monotone operator on `Set (S × S)` (pairs joined by an
excursion of bounded depth); the iterates increase and stabilise within
`card (S × S)` steps. Completeness uses the first return to the starting
height, soundness builds the path explicitly. This is the first step of the
part "Formalize the finite height bound for given-parent counter
reachability" (asked by @kelvinleung); the encoding of the guarded given-parent
graph is not done here.
-/

namespace CollatzConjecture.OneCounterHeightBound

open Relation

variable {S : Type*} (M : S → ℤ → S → Prop)

/-- One move of the counter system on `S × ℕ`. -/
def Edge (x y : S × ℕ) : Prop := ∃ d, M x.1 d y.1 ∧ (y.2 : ℤ) = x.2 + d

/-- A move whose two endpoints have height at most `B`. -/
def EdgeLE (B : ℕ) (x y : S × ℕ) : Prop := Edge M x y ∧ x.2 ≤ B ∧ y.2 ≤ B

/-- Walks of length `n` all of whose vertices have height at least `lo`. -/
inductive Wk (lo : ℕ) : S × ℕ → S × ℕ → ℕ → Prop
  | nil (x : S × ℕ) (h : lo ≤ x.2) : Wk lo x x 0
  | cons {x y z : S × ℕ} {n : ℕ} (hx : lo ≤ x.2) (e : Edge M x y) (w : Wk lo y z n) :
      Wk lo x z (n+1)

/-- Excursion closure: pairs `(s,t)` joined at a fixed height by level moves and
excursions whose inner pairs lie in `X`. -/
inductive Cl (X : Set (S × S)) : S → S → Prop
  | refl (s : S) : Cl X s s
  | zero {s s₁ t : S} (h : M s 0 s₁) (c : Cl X s₁ t) : Cl X s t
  | push {s s' t' u t : S} (h₁ : M s 1 s') (hx : (s', t') ∈ X) (h₂ : M t' (-1) u)
      (c : Cl X u t) : Cl X s t

/-- The excursion operator. -/
def F (X : Set (S × S)) : Set (S × S) := {p | Cl M X p.1 p.2}

variable {M}

theorem Wk.lo_le {lo : ℕ} {x z : S × ℕ} {n : ℕ} (w : Wk M lo x z n) :
    lo ≤ x.2 ∧ lo ≤ z.2 := by
  induction w with
  | nil x h => exact ⟨h, h⟩
  | cons hx _ _ ih => exact ⟨hx, ih.2⟩

theorem Wk.append {lo : ℕ} {x y z : S × ℕ} {n m : ℕ} (w : Wk M lo x y n)
    (w' : Wk M lo y z m) : Wk M lo x z (n+m) := by
  induction w with
  | nil x h => simpa using w'
  | cons hx e _ ih =>
    rw [Nat.add_right_comm]
    exact Wk.cons hx e (ih w')

theorem Wk.mono {lo lo' : ℕ} (hl : lo' ≤ lo) {x z : S × ℕ} {n : ℕ} (w : Wk M lo x z n) :
    Wk M lo' x z n := by
  induction w with
  | nil x h => exact Wk.nil x (le_trans hl h)
  | cons hx e _ ih => exact Wk.cons (le_trans hl hx) e ih

theorem wk_of_rtg {x y : S × ℕ} (h : ReflTransGen (Edge M) x y) : ∃ n, Wk M 0 x y n := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, Wk.nil _ (Nat.zero_le _)⟩
  | head e _ ih =>
    obtain ⟨n, w⟩ := ih
    exact ⟨n+1, Wk.cons (Nat.zero_le _) e w⟩

theorem Cl.mono {X Y : Set (S × S)} (hXY : X ⊆ Y) {s t : S} (hp : Cl M X s t) :
    Cl M Y s t := by
  induction hp with
  | refl s => exact Cl.refl s
  | zero h _ ih => exact Cl.zero h ih
  | push h₁ hx h₂ _ ih => exact Cl.push h₁ (hXY hx) h₂ ih

theorem F_mono : Monotone (F M) := by
  rintro X Y hXY ⟨a, b⟩ hp
  exact Cl.mono hXY hp

/-- First descent below a height: a walk from height `a+1` to height `b ≤ a`
first returns to `a+1` for the last time before stepping down to `a`. -/
theorem split (hM : ∀ s d t, M s d t → d = -1 ∨ d = 0 ∨ d = 1) :
    ∀ n (s t : S) (a b m : ℕ), Wk M m (s, a+1) (t, b) n → b ≤ a →
      ∃ t' u n₁ n₂, Wk M (a+1) (s, a+1) (t', a+1) n₁ ∧ M t' (-1) u ∧
        Wk M m (u, a) (t, b) n₂ ∧ n₁ + 1 + n₂ = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s t a b m w hb
  cases w with
  | nil x h => omega
  | @cons _ y _ n' hx e w' =>
    obtain ⟨s₁, h₁⟩ := y
    obtain ⟨d, hd, hh⟩ := e
    simp only at hd hh
    rcases hM _ _ _ hd with rfl | rfl | rfl
    · have : h₁ = a := by omega
      subst this
      exact ⟨s, s₁, 0, n', Wk.nil _ le_rfl, hd, w', by omega⟩
    · have : h₁ = a+1 := by omega
      subst this
      obtain ⟨t', u, n₁, n₂, w₁, hu, w₂, hn⟩ := ih n' (by omega) s₁ t a b m w' hb
      refine ⟨t', u, n₁+1, n₂, Wk.cons le_rfl ⟨0, hd, by simp⟩ w₁, hu, w₂, by omega⟩
    · have : h₁ = (a+1)+1 := by omega
      subst this
      obtain ⟨t'', u'', n₁', n₂', w₁', hu', w₂', hn'⟩ :=
        ih n' (by omega) s₁ t (a+1) b m w' (by omega)
      obtain ⟨t', u, n₁, n₂, w₁, hu, w₂, hn⟩ :=
        ih n₂' (by omega) u'' t a b m w₂' hb
      have e₁ : Edge M (s, a+1) (s₁, a+1+1) := ⟨1, hd, by push_cast; ring⟩
      have e₂ : Edge M (t'', a+1+1) (u'', a+1) := ⟨-1, hu', by push_cast; ring⟩
      have wa : Wk M (a+1) (t'', a+1+1) (t', a+1) (n₁+1) :=
        Wk.cons (by simp) e₂ w₁
      have wb := (w₁'.mono (by omega : a+1 ≤ a+1+1)).append wa
      refine ⟨t', u, (n₁' + (n₁+1)) + 1, n₂, ?_, hu, w₂, by omega⟩
      have := Wk.cons (le_rfl) e₁ wb
      simpa using this

/-- Completeness: a walk at height `≥ h` from `(s,h)` to `(t,h)` gives `Cl L s t`
for any `L` closed under the excursion operator. -/
theorem complete (hM : ∀ s d t, M s d t → d = -1 ∨ d = 0 ∨ d = 1)
    {L : Set (S × S)} (hL : F M L ⊆ L) :
    ∀ n (s t : S) (h : ℕ), Wk M h (s, h) (t, h) n → Cl M L s t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s t h w
  cases w with
  | nil x _ => exact Cl.refl s
  | @cons _ y _ n' hx e w' =>
    obtain ⟨s₁, h₁⟩ := y
    have hlo := w'.lo_le.1
    obtain ⟨d, hd, hh⟩ := e
    simp only at hd hh hlo
    rcases hM _ _ _ hd with rfl | rfl | rfl
    · omega
    · have : h₁ = h := by omega
      subst this
      exact Cl.zero hd (ih n' (by omega) s₁ t h₁ w')
    · have : h₁ = h+1 := by omega
      subst this
      obtain ⟨t', u, n₁, n₂, w₁, hu, w₂, hn⟩ := split hM n' s₁ t h h h w' le_rfl
      have c₁ := ih n₁ (by omega) s₁ t' (h+1) w₁
      have c₂ := ih n₂ (by omega) u t h w₂
      exact Cl.push hd (hL c₁) hu c₂

theorem rtg_le_mono {B B' : ℕ} (hB : B ≤ B') {x y : S × ℕ}
    (h : ReflTransGen (EdgeLE M B) x y) : ReflTransGen (EdgeLE M B') x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ih.tail ⟨e.1, le_trans e.2.1 hB, le_trans e.2.2 hB⟩

theorem rtg_of_le {B : ℕ} {x y : S × ℕ} (h : ReflTransGen (EdgeLE M B) x y) :
    ReflTransGen (Edge M) x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ih.tail e.1

/-- Soundness: pairs in the `k`-th iterate are joined at every height `h` by a
path whose heights stay at most `h+k`. -/
theorem sound : ∀ k (s t : S), (s, t) ∈ (F M)^[k] ∅ →
    ∀ h : ℕ, ReflTransGen (EdgeLE M (h+k)) (s, h) (t, h) := by
  intro k
  induction k with
  | zero => intro s t hst; simp at hst
  | succ k ih =>
    intro s t hst
    rw [Function.iterate_succ_apply'] at hst
    change Cl M ((F M)^[k] ∅) s t at hst
    induction hst with
    | refl s => intro h; exact ReflTransGen.refl
    | @zero s s₁ t hz _ ihc =>
      intro h
      refine ReflTransGen.head ⟨⟨0, hz, by simp⟩, by simp, by simp⟩ (ihc h)
    | @push s s' t' u t h₁ hx h₂ _ ihc =>
      intro h
      have p₁ := ih s' t' hx (h+1)
      have p₁' : ReflTransGen (EdgeLE M (h+(k+1))) (s', h+1) (t', h+1) :=
        rtg_le_mono (by omega) p₁
      have eup : EdgeLE M (h+(k+1)) (s, h) (s', h+1) :=
        ⟨⟨1, h₁, by push_cast; ring⟩, by simp, by omega⟩
      have edn : EdgeLE M (h+(k+1)) (t', h+1) (u, h) :=
        ⟨⟨-1, h₂, by push_cast; ring⟩, by omega, by simp⟩
      exact ReflTransGen.head eup (p₁'.trans (ReflTransGen.head edn (ihc h)))

/-- Iterates of a monotone operator on subsets of a finite type stabilise within
`Nat.card α` steps. -/
theorem iterate_le_card {α : Type*} [Finite α] (f : Set α → Set α) (hf : Monotone f) :
    ∀ n, f^[n] ∅ ⊆ f^[Nat.card α] ∅ := by
  set A : ℕ → Set α := fun n => f^[n] ∅ with hA
  have step : ∀ n, A n ⊆ A (n+1) := by
    intro n
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      simp only [hA, Function.iterate_succ_apply'] at ih ⊢
      exact hf ih
  have mono : Monotone A := monotone_nat_of_le_succ step
  have stab : ∀ m, A (m+1) ⊆ A m → ∀ j, A (m + j) ⊆ A m := by
    intro m hm j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have : A (m + j + 1) ⊆ A (m + 1) := by
        simp only [hA, Function.iterate_succ_apply'] at ih hm ⊢
        exact hf ih
      exact (Nat.add_assoc m j 1 ▸ this).trans hm
  have key : ∀ n, (∃ m ≤ n, A (m+1) ⊆ A m) ∨ n ≤ (A n).ncard := by
    intro n
    induction n with
    | zero => right; exact Nat.zero_le _
    | succ n ih =>
      rcases ih with ⟨m, hm, h⟩ | h
      · exact Or.inl ⟨m, by omega, h⟩
      · by_cases hs : A (n+1) ⊆ A n
        · exact Or.inl ⟨n, by omega, hs⟩
        · right
          have hlt : (A n).ncard < (A (n+1)).ncard :=
            Set.ncard_lt_ncard (HasSubset.Subset.ssubset_of_not_subset (step n) hs)
          omega
  intro n
  show A n ⊆ A (Nat.card α)
  rcases key (Nat.card α) with ⟨m, hm, h⟩ | h
  · rcases le_total n (Nat.card α) with hn | hn
    · exact mono hn
    · have := stab m h (n - m)
      rw [show m + (n - m) = n by omega] at this
      exact this.trans (mono hm)
  · have hu : A (Nat.card α) = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ]; exact h
    rw [hu]; exact Set.subset_univ _

/-- **Height bound.** For a finite control type with `Q` states and
height-independent moves of effect `-1`, `0` or `1` on natural heights, any path
from `(s,0)` to `(t,0)` has a witness all of whose vertices have height at most
`Q^2`. -/
theorem height_bound [Fintype S] (hM : ∀ s d t, M s d t → d = -1 ∨ d = 0 ∨ d = 1)
    {s t : S} (h : ReflTransGen (Edge M) (s, 0) (t, 0)) :
    ReflTransGen (EdgeLE M (Fintype.card S ^ 2)) (s, 0) (t, 0) := by
  obtain ⟨n, w⟩ := wk_of_rtg h
  set N := Nat.card (S × S) with hN
  set L := (F M)^[N] ∅ with hL
  have hstab : F M L ⊆ L := by
    have := iterate_le_card (F M) F_mono (N+1)
    rwa [Function.iterate_succ_apply'] at this
  have c := complete hM hstab n s t 0 w
  have hst : (s, t) ∈ L := hstab c
  have p := sound N s t hst 0
  have hN' : N = Fintype.card S ^ 2 := by
    rw [hN, Nat.card_prod, Nat.card_eq_fintype_card, sq]
  rw [zero_add, hN'] at p
  exact p

/-- Reachability between height-zero configurations is equivalent to
reachability inside the finite slab of heights `≤ (card S)^2`. -/
theorem reach_iff [Fintype S] (hM : ∀ s d t, M s d t → d = -1 ∨ d = 0 ∨ d = 1)
    {s t : S} : ReflTransGen (Edge M) (s, 0) (t, 0) ↔
      ReflTransGen (EdgeLE M (Fintype.card S ^ 2)) (s, 0) (t, 0) := by
  exact ⟨height_bound hM, rtg_of_le⟩

end CollatzConjecture.OneCounterHeightBound
