import Collatz.Community.Ledger.Row314BatchPointed

/-!
# Shortest helper paths never reuse a helper

Ordinary coalescence is an equivalence `r` on points (`meets`: a common shortcut iterate).
A helper `c` is an undirected edge between `u c` and `v c` (for the tripling helpers `u c = c`,
`v c = 9c-1`), used with an orientation. `Walk r u v x y l` says that `x` reaches `y` by
alternating `r`-moves and the oriented helper edges listed in `l`.

* `walk_nodup`: every walk can be shortened to one whose helper labels are pairwise distinct
  (no helper occurs twice, in either orientation), using only edges of the original walk.
  Same orientation: jump straight to the second occurrence. Opposite orientation: the endpoint
  after the second occurrence is the class before the first, so the whole loop is dropped.
* `length_le`: distinct labels `c` with `c % 9 = 1` and `c < N` number at most `(N+7)/9`
  (`c ↦ c/9` is injective into `range ((N+7)/9)`).
* `bounded_walk` / `batch_helpers`: at a fixed buyer `b`, if every helper has `W c < W b` and
  `c ≤ W c` (the size floor, taken as a hypothesis), the reduced walk has at most
  `(W b + 7)/9` helper occurrences, all from the original walk. No bound on meeting clocks.
-/

namespace CollatzConjecture.HelperWalkNodup
open Function

section General
variable {α : Type*} (r : α → α → Prop) (u v : ℕ → α)

/-- The endpoints of helper `c` crossed in orientation `o`. -/
def stepAt : ℕ × Bool → α × α
  | (c, true) => (u c, v c)
  | (c, false) => (v c, u c)

/-- `r`-moves and oriented helper edges, labels in order. -/
inductive Walk : α → α → List (ℕ × Bool) → Prop
  | nil {x y : α} : r x y → Walk x y []
  | cons {x y : α} {e : ℕ × Bool} {l : List (ℕ × Bool)} :
      r x (stepAt u v e).1 → Walk (stepAt u v e).2 y l → Walk x y (e :: l)

variable {r u v}

theorem walk_left (hr : Equivalence r) {x x' y : α} {l : List (ℕ × Bool)}
    (h : r x' x) (w : Walk r u v x y l) : Walk r u v x' y l := by
  cases w with
  | nil hxy => exact Walk.nil (hr.trans h hxy)
  | cons h1 w1 => exact Walk.cons (hr.trans h h1) w1

theorem walk_split (hr : Equivalence r) {x y : α} :
    ∀ {l1 l2 : List (ℕ × Bool)}, Walk r u v x y (l1 ++ l2) →
      ∃ m, Walk r u v x m l1 ∧ Walk r u v m y l2
  | [], _, w => ⟨x, Walk.nil (hr.refl x), w⟩
  | e :: l, l2, w => by
    rw [List.cons_append] at w
    cases w with
    | cons h1 w1 =>
      obtain ⟨m, a, b⟩ := walk_split hr w1
      exact ⟨m, Walk.cons h1 a, b⟩

theorem walk_nodup (hr : Equivalence r) :
    ∀ {l : List (ℕ × Bool)} {x y : α}, Walk r u v x y l →
      ∃ l', Walk r u v x y l' ∧ (l'.map Prod.fst).Nodup ∧ l' ⊆ l
  | [], x, y, w => ⟨[], w, by simp, fun _ h => h⟩
  | (c, o) :: rest, x, y, w => by
    classical
    cases w with
    | cons h1 w1 =>
      obtain ⟨l'', w'', nd, sub⟩ := walk_nodup hr w1
      by_cases hm : c ∈ l''.map Prod.fst
      · obtain ⟨⟨c', o'⟩, he', hc⟩ := List.mem_map.1 hm
        have hc' : c' = c := hc
        subst c'
        obtain ⟨p, q, rfl⟩ := List.append_of_mem he'
        obtain ⟨m, _, wq⟩ := walk_split hr w''
        have nd' : (((c, o') :: q).map Prod.fst).Nodup :=
          nd.sublist ((List.sublist_append_right p ((c, o') :: q)).map Prod.fst)
        have subq : ∀ z, z ∈ (c, o') :: q → z ∈ (c, o) :: rest :=
          fun z hz => List.mem_cons_of_mem _ (sub (List.mem_append_right p hz))
        cases wq with
        | cons h2 w2 =>
          cases o <;> cases o'
          · exact ⟨(c, false) :: q, Walk.cons h1 w2, nd', subq⟩
          · exact ⟨q, walk_left hr h1 w2, (List.nodup_cons.1 nd').2,
              fun z hz => subq z (List.mem_cons_of_mem _ hz)⟩
          · exact ⟨q, walk_left hr h1 w2, (List.nodup_cons.1 nd').2,
              fun z hz => subq z (List.mem_cons_of_mem _ hz)⟩
          · exact ⟨(c, true) :: q, Walk.cons h1 w2, nd', subq⟩
      · refine ⟨(c, o) :: l'', Walk.cons h1 w'', ?_, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨hm, nd⟩
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (sub h)

end General

/-- Distinct labels `c ≡ 1 mod 9` below `N` number at most `(N+7)/9`. -/
theorem length_le {l : List (ℕ × Bool)} {N : ℕ} (nd : (l.map Prod.fst).Nodup)
    (h : ∀ e ∈ l, e.1 % 9 = 1 ∧ e.1 < N) : l.length ≤ (N+7)/9 := by
  classical
  have mem : ∀ a ∈ l.map Prod.fst, a % 9 = 1 ∧ a < N := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    exact h e he
  have inj : ((l.map Prod.fst).map (· / 9)).Nodup := by
    refine List.Nodup.map_on ?_ nd
    intro a ha b hb hab
    have := mem a ha
    have := mem b hb
    have hab' : a / 9 = b / 9 := hab
    omega
  have sub : ((l.map Prod.fst).map (· / 9)).toFinset ⊆ Finset.range ((N+7)/9) := by
    intro z hz
    rw [List.mem_toFinset] at hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    have := mem a ha
    rw [Finset.mem_range]
    omega
  have card := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup inj, Finset.card_range, List.length_map,
    List.length_map] at card
  exact card

/-- Reduction plus count at one buyer, with the size floor as a hypothesis. -/
theorem bounded_walk {α : Type*} {r : α → α → Prop} {u v : ℕ → α} (hr : Equivalence r)
    (W : ℕ → ℕ) (N : ℕ) (floor : ∀ c, 0 < c → c % 9 = 1 → c ≤ W c)
    {x y : α} {l : List (ℕ × Bool)} (w : Walk r u v x y l)
    (elig : ∀ e ∈ l, 0 < e.1 ∧ e.1 % 9 = 1 ∧ W e.1 < N) :
    ∃ l', Walk r u v x y l' ∧ (l'.map Prod.fst).Nodup ∧ l' ⊆ l ∧
      (∀ e ∈ l', 0 < e.1 ∧ e.1 % 9 = 1 ∧ W e.1 < N) ∧ l'.length ≤ (N+7)/9 := by
  obtain ⟨l', w', nd, sub⟩ := walk_nodup hr w
  have elig' : ∀ e ∈ l', 0 < e.1 ∧ e.1 % 9 = 1 ∧ W e.1 < N := fun e he => elig e (sub he)
  refine ⟨l', w', nd, sub, elig', length_le nd fun e he => ?_⟩
  obtain ⟨pos, unit, lt⟩ := elig' e he
  exact ⟨unit, (floor e.1 pos unit).trans_lt lt⟩

/-- Ordinary coalescence: a common shortcut iterate. -/
def meets (a b : ℕ) : Prop := ∃ i j, shortcutStep^[i] a = shortcutStep^[j] b

theorem meets_equiv : Equivalence meets where
  refl _ := ⟨0, 0, rfl⟩
  symm := fun ⟨i, j, h⟩ => ⟨j, i, h.symm⟩
  trans := by
    rintro a b c ⟨i, j, h1⟩ ⟨k, m, h2⟩
    refine ⟨i + k, j + m, ?_⟩
    calc shortcutStep^[i + k] a = shortcutStep^[k] (shortcutStep^[i] a) := by
          rw [Nat.add_comm, iterate_add_apply]
      _ = shortcutStep^[k] (shortcutStep^[j] b) := by rw [h1]
      _ = shortcutStep^[j] (shortcutStep^[k] b) := by
          rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
      _ = shortcutStep^[j] (shortcutStep^[m] c) := by rw [h2]
      _ = shortcutStep^[j + m] c := by rw [iterate_add_apply]

/-- The tripling helper edges `c — 9c-1` modulo coalescence. -/
abbrev HelperWalk := Walk meets id (fun c => 9 * c - 1)

/-- At a fixed Batch buyer `b`, `W = Row314BatchPointed.weight`, given the size floor. -/
theorem batch_helpers
    (floor : ∀ c, 0 < c → c % 9 = 1 → c ≤ Row314BatchPointed.weight c)
    (b : ℕ) {x y : ℕ} {l : List (ℕ × Bool)} (w : HelperWalk x y l)
    (elig : ∀ e ∈ l, 0 < e.1 ∧ e.1 % 9 = 1 ∧
      Row314BatchPointed.weight e.1 < Row314BatchPointed.weight b) :
    ∃ l', HelperWalk x y l' ∧ (l'.map Prod.fst).Nodup ∧ l' ⊆ l ∧
      (∀ e ∈ l', 0 < e.1 ∧ e.1 % 9 = 1 ∧
        Row314BatchPointed.weight e.1 < Row314BatchPointed.weight b) ∧
      l'.length ≤ (Row314BatchPointed.weight b + 7)/9 :=
  bounded_walk meets_equiv _ _ floor w elig

#print axioms walk_nodup
#print axioms length_le
#print axioms batch_helpers

end CollatzConjecture.HelperWalkNodup
