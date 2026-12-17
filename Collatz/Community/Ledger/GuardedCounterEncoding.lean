import Mathlib
import Collatz.Community.Ledger.OneCounterHeightBound

/-! # Guarded counter systems reduce to one-counter reachability (part lean-d862378f7c4a)

A guarded counter system has a control type `C` and finitely many transitions
`i : Fin n`: from `(src i, m)` with `pop i ≤ m` to `(dst i, m - pop i + push i)`, on a natural
counter `m`. Every transition is simulated by a private chain of `pop i` steps of effect `-1`
followed by `push i` steps of effect `+1`. The chain states have a single exit, so the
simulation is exact in both directions, and @mali's `OneCounterHeightBound.reach_iff` bounds
the heights of a witness by `(card St)^2`. The result is a finite, decidable search.
-/

namespace CollatzConjecture.GuardedCounterEncoding
open Relation OneCounterHeightBound

/-- A guarded counter system. -/
structure Sys (C : Type*) where
  n : ℕ
  src : Fin n → C
  dst : Fin n → C
  pop : Fin n → ℕ
  push : Fin n → ℕ

variable {C : Type*}

/-- One transition of the guarded system. -/
def Sys.Step (A : Sys C) (x y : C × ℕ) : Prop :=
  ∃ i, A.src i = x.1 ∧ A.dst i = y.1 ∧ A.pop i ≤ x.2 ∧ y.2 = x.2 - A.pop i + A.push i

/-- A transition with both counters at most `B`. -/
def Sys.StepLE (A : Sys C) (B : ℕ) (x y : C × ℕ) : Prop := A.Step x y ∧ x.2 ≤ B ∧ y.2 ≤ B

/-- Control states of the chain system: original controls and chain positions. -/
abbrev St (A : Sys C) (L : ℕ) := C ⊕ (Fin A.n × Fin L)

/-- Moves of the chain system, each of effect `-1`, `0` or `1`. -/
inductive Mv (A : Sys C) (L : ℕ) : St A L → ℤ → St A L → Prop
  | enter (i : Fin A.n) (h0 : 0 < L) : Mv A L (.inl (A.src i)) 0 (.inr (i, ⟨0, h0⟩))
  | pop (i : Fin A.n) (r : Fin L) (hr : r.val < A.pop i) (h' : r.val + 1 < L) :
      Mv A L (.inr (i, r)) (-1) (.inr (i, ⟨r.val+1, h'⟩))
  | push (i : Fin A.n) (r : Fin L) (h1 : A.pop i ≤ r.val) (h2 : r.val < A.pop i + A.push i)
      (h' : r.val + 1 < L) : Mv A L (.inr (i, r)) 1 (.inr (i, ⟨r.val+1, h'⟩))
  | exit (i : Fin A.n) (r : Fin L) (hr : r.val = A.pop i + A.push i) :
      Mv A L (.inr (i, r)) 0 (.inl (A.dst i))

theorem mv_effect {A : Sys C} {L : ℕ} : ∀ s d t, Mv A L s d t → d = -1 ∨ d = 0 ∨ d = 1 := by
  intro s d t h
  cases h <;> simp

variable {A : Sys C} {L : ℕ}

/-- Height inside chain `i` after `r` letters, from entry counter `v`. -/
def chainH (A : Sys C) (i : Fin A.n) (v r : ℕ) : ℕ := v - min r (A.pop i) + (r - A.pop i)

/-- Forward simulation of one transition. -/
theorem chain_forward (hL : ∀ i, A.pop i + A.push i < L) {B : ℕ} (i : Fin A.n) (v : ℕ)
    (hv : A.pop i ≤ v) (hB1 : v ≤ B) (hB2 : v - A.pop i + A.push i ≤ B) :
    ∀ r (hr : r ≤ A.pop i + A.push i),
      ReflTransGen (EdgeLE (Mv A L) B) (.inr (i, ⟨0, by have := hL i; omega⟩), v)
        (.inr (i, ⟨r, by have := hL i; omega⟩), chainH A i v r) := by
  intro r
  induction r with
  | zero =>
    intro _
    have : chainH A i v 0 = v := by simp [chainH]
    rw [this]
  | succ r ih =>
    intro hr
    refine (ih (by omega)).tail ?_
    have hLi := hL i
    by_cases hp : r < A.pop i
    · have mv : Mv A L (.inr (i, ⟨r, by omega⟩)) (-1) (.inr (i, ⟨r+1, by omega⟩)) :=
        Mv.pop i ⟨r, by omega⟩ hp (show r + 1 < L by omega)
      refine ⟨⟨-1, mv, ?_⟩, ?_, ?_⟩
      · simp only [chainH]; omega
      · simp only [chainH]; omega
      · simp only [chainH]; omega
    · have mv : Mv A L (.inr (i, ⟨r, by omega⟩)) 1 (.inr (i, ⟨r+1, by omega⟩)) :=
        Mv.push i ⟨r, by omega⟩ (show A.pop i ≤ r by omega)
          (show r < A.pop i + A.push i by omega) (show r + 1 < L by omega)
      refine ⟨⟨1, mv, ?_⟩, ?_, ?_⟩
      · simp only [chainH]; omega
      · simp only [chainH]; omega
      · simp only [chainH]; omega

theorem step_forward (hL : ∀ i, A.pop i + A.push i < L) {B : ℕ} {x y : C × ℕ}
    (h : A.StepLE B x y) :
    ReflTransGen (EdgeLE (Mv A L) B) (.inl x.1, x.2) (.inl y.1, y.2) := by
  obtain ⟨⟨i, hs, hd, hp, hy⟩, hx, hyB⟩ := h
  have h0 : 0 < L := by have := hL i; omega
  have enter : EdgeLE (Mv A L) B (.inl x.1, x.2) (.inr (i, ⟨0, h0⟩), x.2) :=
    ⟨⟨0, hs ▸ Mv.enter i h0, by simp⟩, hx, hx⟩
  have ch := chain_forward (L := L) hL i x.2 hp hx (by omega) (A.pop i + A.push i) le_rfl
  have hend : chainH A i x.2 (A.pop i + A.push i) = y.2 := by
    simp only [chainH]; omega
  rw [hend] at ch
  have exit : EdgeLE (Mv A L) B
      (.inr (i, ⟨A.pop i + A.push i, by have := hL i; omega⟩), y.2) (.inl y.1, y.2) :=
    ⟨⟨0, hd ▸ Mv.exit i _ rfl, by simp⟩, hyB, hyB⟩
  exact (ReflTransGen.single enter).trans (ch.tail exit)

/-- The projection invariant of a configuration of the chain system. -/
def Inv (A : Sys C) (L B : ℕ) (t : C) (m' : ℕ) : St A L × ℕ → Prop
  | (.inl s, m) => ReflTransGen (A.StepLE B) (s, m) (t, m')
  | (.inr (i, r), hgt) => ∀ v, hgt = chainH A i v r.val → min r.val (A.pop i) ≤ v →
      A.pop i ≤ v ∧ v - A.pop i + A.push i ≤ B ∧
        ReflTransGen (A.StepLE B) (A.dst i, v - A.pop i + A.push i) (t, m')

/-- Backward simulation: every bounded chain path between original controls projects to a
bounded path of the guarded system. -/
theorem backward {B : ℕ} {t : C} {m' : ℕ} {z : St A L × ℕ}
    (h : ReflTransGen (EdgeLE (Mv A L) B) z (.inl t, m')) : Inv A L B t m' z := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.refl
  | @head a c e _ ih =>
    obtain ⟨as, ah⟩ := a
    obtain ⟨cs, ch⟩ := c
    obtain ⟨⟨d, hm, hh⟩, ha, hc⟩ := e
    simp only at hm hh ha hc
    cases hm with
    | enter i h0 =>
      have hc' : ch = ah := by omega
      subst hc'
      obtain ⟨hp, hb, rest⟩ := ih ch (by simp [chainH]) (by simp)
      exact ReflTransGen.head ⟨⟨i, rfl, rfl, hp, rfl⟩, ha, hb⟩ rest
    | pop i r hr h' =>
      intro v hv hmin
      simp only [chainH] at hv
      exact ih v (by simp only [chainH]; omega) (by simp only; omega)
    | push i r h1 h2 h' =>
      intro v hv hmin
      simp only [chainH] at hv
      exact ih v (by simp only [chainH]; omega) (by simp only; omega)
    | exit i r hr =>
      intro v hv hmin
      simp only [chainH] at hv
      have hp : A.pop i ≤ v := by
        have : min r.val (A.pop i) = A.pop i := by omega
        omega
      refine ⟨hp, by omega, ?_⟩
      have : ch = v - A.pop i + A.push i := by omega
      rw [← this]
      exact ih

theorem bounded_iff (hL : ∀ i, A.pop i + A.push i < L) (B : ℕ) (s t : C) (m m' : ℕ) :
    ReflTransGen (A.StepLE B) (s, m) (t, m') ↔
      ReflTransGen (EdgeLE (Mv A L) B) (.inl s, m) (.inl t, m') := by
  constructor
  · intro h
    have key : ∀ {x y : C × ℕ}, ReflTransGen (A.StepLE B) x y →
        ReflTransGen (EdgeLE (Mv A L) B) (.inl x.1, x.2) (.inl y.1, y.2) := by
      intro x y h
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ e ih => exact ih.trans (step_forward hL e)
    exact key h
  · intro h
    exact backward h

/-- Every finite path stays below some height. -/
theorem exists_bound {α : Type*} {R : α × ℕ → α × ℕ → Prop} {x y : α × ℕ}
    (h : ReflTransGen R x y) :
    ∃ B, ReflTransGen (fun u w => R u w ∧ u.2 ≤ B ∧ w.2 ≤ B) x y := by
  induction h with
  | refl => exact ⟨0, ReflTransGen.refl⟩
  | @tail b c _ e ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨K, hBK, hbK, hcK⟩ : ∃ K, B ≤ K ∧ b.2 ≤ K ∧ c.2 ≤ K :=
      ⟨B + b.2 + c.2, by omega, by omega, by omega⟩
    refine ⟨K, ?_⟩
    have mono : ∀ {p q : α × ℕ}, ReflTransGen (fun u w => R u w ∧ u.2 ≤ B ∧ w.2 ≤ B) p q →
        ReflTransGen (fun u w => R u w ∧ u.2 ≤ K ∧ w.2 ≤ K) p q := by
      intro p q hpq
      induction hpq with
      | refl => exact ReflTransGen.refl
      | tail _ e' ih' => exact ih'.tail ⟨e'.1, le_trans e'.2.1 hBK, le_trans e'.2.2 hBK⟩
    exact (mono hB).tail ⟨e, hbK, hcK⟩

theorem step_of_le {B : ℕ} {x y : C × ℕ} (h : ReflTransGen (A.StepLE B) x y) :
    ReflTransGen A.Step x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ih.tail e.1

/-- **Height bound for guarded counter systems.** Reachability between counter-zero
configurations is equivalent to reachability with every counter at most `(card St)^2`. -/
theorem reach_iff_bounded [Fintype C] (hL : ∀ i, A.pop i + A.push i < L) (s t : C) :
    ReflTransGen A.Step (s, 0) (t, 0) ↔
      ReflTransGen (A.StepLE (Fintype.card (St A L) ^ 2)) (s, 0) (t, 0) := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := exists_bound h
    have h1 : ReflTransGen (A.StepLE B) (s, 0) (t, 0) := hB
    have h2 := (bounded_iff hL B s t 0 0).mp h1
    have h3 : ReflTransGen (Edge (Mv A L)) (.inl s, 0) (.inl t, 0) := rtg_of_le h2
    have h4 := (reach_iff mv_effect).mp h3
    exact (bounded_iff hL _ s t 0 0).mpr h4
  · exact step_of_le

/-! ## A finite search -/

section Closure
variable {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]

/-- Vertices reached from `a` within `k` steps. -/
def reachK (a : α) : ℕ → Finset α
  | 0 => {a}
  | k+1 => reachK a k ∪ Finset.univ.filter (fun y => ∃ x ∈ reachK a k, r x y)

/-- The set operator whose iterates are the `reachK`. -/
def grow (a : α) (X : Set α) : Set α := X ∪ {y | ∃ x ∈ X, r x y} ∪ {a}

variable {r}

theorem grow_mono (a : α) : Monotone (grow r a) := by
  intro X Y h y hy
  simp only [grow, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at hy ⊢
  rcases hy with (hy | ⟨x, hx, hxy⟩) | hy
  · exact Or.inl (Or.inl (h hy))
  · exact Or.inl (Or.inr ⟨x, h hx, hxy⟩)
  · exact Or.inr hy

theorem coe_reachK (a : α) (k : ℕ) : (reachK r a k : Set α) = (grow r a)^[k+1] ∅ := by
  induction k with
  | zero => ext y; simp [reachK, grow]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    ext y
    have ha : a ∈ reachK r a k := by
      clear ih
      induction k with
      | zero => simp [reachK]
      | succ k ih => simp only [reachK, Finset.mem_union]; exact Or.inl ih
    simp only [reachK, grow, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (h ▸ ha)

theorem reachK_sound (a : α) : ∀ k b, b ∈ reachK r a k → ReflTransGen r a b := by
  intro k
  induction k with
  | zero => intro b hb; simp only [reachK, Finset.mem_singleton] at hb; subst hb; rfl
  | succ k ih =>
    intro b hb
    simp only [reachK, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with hb | ⟨x, hx, hxb⟩
    · exact ih b hb
    · exact (ih x hx).tail hxb

theorem reachK_complete (a : α) {b : α} (h : ReflTransGen r a b) :
    b ∈ reachK r a (Fintype.card α) := by
  have hk : ∃ k, b ∈ reachK r a k := by
    induction h with
    | refl => exact ⟨0, by simp [reachK]⟩
    | tail _ e ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k+1, ?_⟩
      simp only [reachK, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨_, hk, e⟩
  obtain ⟨k, hk⟩ := hk
  have hs : b ∈ (grow r a)^[k+1] ∅ := by rw [← coe_reachK]; exact hk
  have hle := iterate_le_card (grow r a) (grow_mono a) (k+1) hs
  have hsub : (grow r a)^[Nat.card α] ∅ ⊆ (grow r a)^[Fintype.card α + 1] ∅ := by
    rw [Nat.card_eq_fintype_card, Function.iterate_succ_apply']
    intro y hy
    exact Or.inl (Or.inl hy)
  have := hsub hle
  rw [← coe_reachK] at this
  exact this

theorem mem_reachK_iff (a b : α) :
    b ∈ reachK r a (Fintype.card α) ↔ ReflTransGen r a b :=
  ⟨reachK_sound a _ b, reachK_complete a⟩

end Closure

section Search
variable [Fintype C] [DecidableEq C]

/-- A chain length that fits every transition. -/
def Sys.len (A : Sys C) : ℕ := Finset.univ.sup (fun i => A.pop i + A.push i) + 1

theorem Sys.len_spec (A : Sys C) (i : Fin A.n) : A.pop i + A.push i < A.len := by
  have : A.pop i + A.push i ≤ Finset.univ.sup (fun i => A.pop i + A.push i) :=
    Finset.le_sup (f := fun i => A.pop i + A.push i) (Finset.mem_univ i)
  unfold Sys.len; omega

/-- The height cap of the search. -/
def Sys.cap (A : Sys C) : ℕ := Fintype.card (St A A.len) ^ 2

/-- One guarded transition between configurations with counters at most `B`. -/
def Sys.FinStep (A : Sys C) (B : ℕ) (x y : C × Fin (B+1)) : Prop :=
  A.Step (x.1, x.2.val) (y.1, y.2.val)

instance (A : Sys C) (B : ℕ) : DecidableRel (A.FinStep B) := fun x y => by
  unfold Sys.FinStep Sys.Step; infer_instance

theorem finStep_iff (A : Sys C) (B : ℕ) (s t : C) (m m' : ℕ) (hm : m ≤ B) (hm' : m' ≤ B) :
    ReflTransGen (A.FinStep B) (s, ⟨m, by omega⟩) (t, ⟨m', by omega⟩) ↔
      ReflTransGen (A.StepLE B) (s, m) (t, m') := by
  constructor
  · intro h
    have key : ∀ {x y : C × Fin (B+1)}, ReflTransGen (A.FinStep B) x y →
        ReflTransGen (A.StepLE B) (x.1, x.2.val) (y.1, y.2.val) := by
      intro x y h
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ e ih => exact ih.tail ⟨e, by have := (‹C × Fin (B+1)›).2.isLt; omega,
          by rename_i c _ _; have := c.2.isLt; omega⟩
    exact key h
  · intro h
    have key : ∀ {y : C × ℕ}, ReflTransGen (A.StepLE B) (s, m) y → ∀ hy : y.2 ≤ B,
        ReflTransGen (A.FinStep B) (s, ⟨m, by omega⟩) (y.1, ⟨y.2, by omega⟩) := by
      intro y h
      induction h with
      | refl => intro _; exact ReflTransGen.refl
      | @tail b c _ e ih =>
        intro _
        exact (ih e.2.1).tail e.1
    exact key h hm'

/-- **The finite search.** -/
def search (A : Sys C) (s t : C) : Bool :=
  decide ((t, (⟨0, by omega⟩ : Fin (A.cap+1))) ∈
    reachK (A.FinStep A.cap) (s, ⟨0, by omega⟩) (Fintype.card (C × Fin (A.cap+1))))

/-- The search is sound and complete for unbounded reachability of the guarded system. -/
theorem search_iff (A : Sys C) (s t : C) :
    search A s t = true ↔ ReflTransGen A.Step (s, 0) (t, 0) := by
  rw [search, decide_eq_true_iff, mem_reachK_iff, finStep_iff A A.cap s t 0 0 (by omega) (by omega),
    reach_iff_bounded (L := A.len) A.len_spec s t]
  rfl

end Search

#print axioms CollatzConjecture.GuardedCounterEncoding.reach_iff_bounded
#print axioms CollatzConjecture.GuardedCounterEncoding.search_iff
end CollatzConjecture.GuardedCounterEncoding
