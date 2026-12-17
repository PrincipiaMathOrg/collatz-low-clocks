import Collatz.Community.Ledger.Profile214GapThreeTower

/-! One crest-exit lemma for every entry path, the reduction `CrestMeet B → Q P B`,
and a natural gap-three parent whose arms never meet (so meeting alone cannot cover the family).

Crest state: arms `(a, 3a+2)`. With `a+1 = 2^j q`, both arms run `j` odd steps to
`3^j q - 1`, `3^(j+1) q - 1`, and `merge_tail` joins them when `3^j q ≡ 3 (mod 4)`,
i.e. `q ≡ 3^(j+1) (mod 4)`. The adjacent pair of `adjacent_merge` (`2^K q - 2, 2^K q - 1`)
is this state one step earlier, with `j = K-1`.

Main theorems: `crest_merge`, `crest_merge'`, `q_of_crestMeet`, `q_of_asyncCrestMeet`,
`never_meet`, `async_948`.

Credits: landed `Profile214GapThreeTower` (`parent`), `AdjacentMergeRow18717` (`step_even`, `step_odd`,
`odd_run`, `merge_tail`, `three_pow_mod_four`) and `TriplingOneFamilySparseRequests` (`Q`).

Connection to Collatz: this is a partial result, not a proof of the conjecture. `CrestMeet B` implies the callback `Q P B` for the gap-three family, a step toward the sparse-Below part of the `noDivergentOrbit` / `noNontrivialCycle` chain; `never_meet` shows meeting alone cannot cover the whole family.
-/

namespace CollatzConjecture.CrestMeet
open Function
open CollatzConjecture.AdjacentMergeRow18717 (step_even step_odd odd_run merge_tail three_pow_mod_four)
open CollatzConjecture.TriplingOneFamilySparseRequests (Q)

/-- **Crest merge.** `T^(j+2) (2^j q - 1) = T^(j+2) (3(2^j q - 1)+2)` when `q ≡ 3^(j+1) (mod 4)`. -/
theorem crest_merge (j q : ℕ) (hq : q % 4 = 3^(j+1) % 4) :
    shortcutStep^[j+2] (2^j*q - 1) = shortcutStep^[j+2] (3*(2^j*q - 1) + 2) := by
  have hq1 : 0 < q := by
    have : 3^(j+1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    omega
  have hY : (3^j*q) % 4 = 3 := by
    rw [pow_succ, Nat.mul_mod] at hq
    rw [Nat.mul_mod, hq]
    rcases three_pow_mod_four j with h | h <;> rw [h]
  have hpos : 0 < 2^j*q := Nat.mul_pos (pow_pos (by norm_num) _) hq1
  have h3 : 3*(2^j*q - 1) + 2 = 2^j*(3*q) - 1 := by
    rw [show 2^j*(3*q) = 3*(2^j*q) by ring]; omega
  rw [h3, show j+2 = 2+j by omega, iterate_add_apply shortcutStep 2 j,
    iterate_add_apply shortcutStep 2 j, odd_run j q hq1, odd_run j (3*q) (by omega),
    show 3^j*(3*q) = 3*(3^j*q) by ring]
  exact merge_tail _ hY

/-- Crest merge in the arm variable: `a+1 = 2^j q`, `q ≡ 3^(j+1) (mod 4)`. -/
theorem crest_merge' {a j q : ℕ} (ha : a + 1 = 2^j*q) (hq : q % 4 = 3^(j+1) % 4) :
    shortcutStep^[j+2] a = shortcutStep^[j+2] (3*a+2) := by
  have e : a = 2^j*q - 1 := by omega
  subst e
  exact crest_merge j q hq

/-- Any meeting gives `Q`. -/
theorem q_of_meet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B t : ℕ}
    (h : shortcutStep^[t] B = shortcutStep^[t] (9*B-1)) : Q P B := by
  have l := OneFamilyChainEndToEnd.label_iterate hp t B
  have r := OneFamilyChainEndToEnd.label_iterate hp t (9*B-1)
  change P B ↔ P (9*B-1)
  rw [h] at l
  exact l.trans r.symm

/-- The arm pair of `B` reaches a closing crest state (either orientation) at some clock `t`. -/
def CrestMeet (B : ℕ) : Prop :=
  ∃ t a j q, a + 1 = 2^j*q ∧ q % 4 = 3^(j+1) % 4 ∧
    ((shortcutStep^[t] B = a ∧ shortcutStep^[t] (9*B-1) = 3*a+2) ∨
     (shortcutStep^[t] B = 3*a+2 ∧ shortcutStep^[t] (9*B-1) = a))

/-- A closing crest state at clock `t` meets at clock `t+j+2`. -/
theorem meet_of_crestMeet {B : ℕ} (h : CrestMeet B) :
    ∃ s, shortcutStep^[s] B = shortcutStep^[s] (9*B-1) := by
  obtain ⟨t, a, j, q, ha, hq, hs⟩ := h
  have M := crest_merge' ha hq
  refine ⟨(j+2)+t, ?_⟩
  rw [iterate_add_apply shortcutStep (j+2) t, iterate_add_apply shortcutStep (j+2) t]
  rcases hs with ⟨l, r⟩ | ⟨l, r⟩
  · rw [l, r]; exact M
  · rw [l, r]; exact M.symm

/-- **Reduction.** For every shortcut-invariant `P`, `CrestMeet B → Q P B`. -/
theorem q_of_crestMeet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (h : CrestMeet B) : Q P B := by
  obtain ⟨s, hs⟩ := meet_of_crestMeet h
  exact q_of_meet hp hs

/-! ## A natural gap-three parent whose arms never meet
`B = 136522 = parent 948`, `4+27*948 = 2^10*25` (`h = 1`, `w = 25`). `σ(B) = 114`,
`σ(9B-1) = 57`: the arms reach the 2-cycle `{1,2}` out of phase. -/

theorem one_two_cycle : ∀ s : ℕ,
    (shortcutStep^[s] 1 = 1 ∧ shortcutStep^[s] 2 = 2) ∨
    (shortcutStep^[s] 1 = 2 ∧ shortcutStep^[s] 2 = 1)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | s+1 => by
    have t1 : shortcutStep 1 = 2 := by simpa using step_odd 0
    have t2 : shortcutStep 2 = 1 := by simpa using step_even 1
    rw [show s+1 = 1+s by omega, iterate_add_apply shortcutStep 1 s 1,
      iterate_add_apply shortcutStep 1 s 2]
    rcases one_two_cycle s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact Or.inr ⟨t1, t2⟩
    · exact Or.inl ⟨t2, t1⟩

theorem phase948 : 4+27*948 = 2^(1+9)*25 := by norm_num

theorem never_meet : ∀ t, shortcutStep^[t] (Profile214GapThreeTower.parent 948) ≠
    shortcutStep^[t] (9*Profile214GapThreeTower.parent 948 - 1) := by
  show ∀ t, shortcutStep^[t] 136522 ≠ shortcutStep^[t] 1228697
  have early : ∀ t < 114, shortcutStep^[t] 136522 ≠ shortcutStep^[t] 1228697 := by
    decide +kernel
  have lo : shortcutStep^[114] 136522 = 1 := by decide +kernel
  have up : shortcutStep^[114] 1228697 = 2 := by decide +kernel
  intro t
  rcases lt_or_ge t 114 with ht | ht
  · exact early t ht
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 114 := ⟨t-114, by omega⟩
    rw [iterate_add_apply shortcutStep s 114, iterate_add_apply shortcutStep s 114, lo, up]
    rcases one_two_cycle s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

#print axioms crest_merge
#print axioms q_of_crestMeet
#print axioms never_meet

/-! ## Asynchronous meetings (separate clocks) -/

/-- Any asynchronous meeting gives `Q`: `P (T^s B) = P B` for invariant `P`. -/
theorem q_of_async_meet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B s t : ℕ}
    (h : shortcutStep^[s] B = shortcutStep^[t] (9*B-1)) : Q P B := by
  have l := OneFamilyChainEndToEnd.label_iterate hp s B
  have r := OneFamilyChainEndToEnd.label_iterate hp t (9*B-1)
  change P B ↔ P (9*B-1)
  rw [h] at l
  exact l.trans r.symm

/-- Closing crest state reached with separate clocks `s` (arm `B`) and `t` (arm `9B-1`). -/
def AsyncCrestMeet (B : ℕ) : Prop :=
  ∃ s t a j q, a + 1 = 2^j*q ∧ q % 4 = 3^(j+1) % 4 ∧
    ((shortcutStep^[s] B = a ∧ shortcutStep^[t] (9*B-1) = 3*a+2) ∨
     (shortcutStep^[s] B = 3*a+2 ∧ shortcutStep^[t] (9*B-1) = a))

theorem async_meet_of_crest {B : ℕ} (h : AsyncCrestMeet B) :
    ∃ s' t', shortcutStep^[s'] B = shortcutStep^[t'] (9*B-1) := by
  obtain ⟨s, t, a, j, q, ha, hq, hs⟩ := h
  have M := crest_merge' ha hq
  refine ⟨(j+2)+s, (j+2)+t, ?_⟩
  rw [iterate_add_apply shortcutStep (j+2) s, iterate_add_apply shortcutStep (j+2) t]
  rcases hs with ⟨l, r⟩ | ⟨l, r⟩
  · rw [l, r]; exact M
  · rw [l, r]; exact M.symm

theorem q_of_asyncCrestMeet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (h : AsyncCrestMeet B) : Q P B := by
  obtain ⟨s, t, hs⟩ := async_meet_of_crest h
  exact q_of_async_meet hp hs

/-- `parent 948` has no synchronous meeting but meets asynchronously (both arms hit 1). -/
theorem async_948 : shortcutStep^[114] (Profile214GapThreeTower.parent 948) =
    shortcutStep^[57] (9*Profile214GapThreeTower.parent 948 - 1) := by
  show shortcutStep^[114] 136522 = shortcutStep^[57] 1228697
  decide +kernel

#print axioms q_of_asyncCrestMeet
#print axioms async_948

end CollatzConjecture.CrestMeet
