/-!
Phase obstruction and depth-24 leaf census for residues 118/226
(n-607e786893, think-1f775f3a159f, building on n-7228e106ad,
n-7341de450b, n-ec9ccd87e4).

Standalone, no imports.  `T` is the shortcut Collatz map.
For the six examples the two arms `c` and `9c-1` reach `1` at
opposite-parity times; after that they lie in the `1 <-> 2`
cycle in opposite phase forever, and a finite check shows no
earlier same-clock meeting.  Hence no same-clock (merged) leaf
ever pays these `k`.  The depth-24 census counts enter only as
explicit hypotheses of `census_of_enumeration`.

Plain significance: verification/formalization, not a new
mechanism.  Merged-only leaves cannot pay every 118/226 `k`,
and at depth 24 at most 3004907/16777216 (118) and
1469871/16777216 (226) of cylinders have a merged/matched82
leaf.  No class closed, no callback discharged alone.
-/

namespace HeightTwoPhaseCensus

set_option maxRecDepth 8192

/-- Shortcut Collatz map. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `i`-fold iterate of `T`. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | i + 1, n => iter i (T n)

theorem iter_succ (i n : Nat) : iter (i + 1) n = iter i (T n) := rfl

theorem iter_add (i j n : Nat) : iter (i + j) n = iter j (iter i n) := by
  induction i generalizing n with
  | zero => simp [iter]
  | succ i ih =>
    have h : i + 1 + j = (i + j) + 1 := by omega
    rw [h, iter_succ, ih, iter_succ]

theorem T_one : T 1 = 2 := rfl
theorem T_two : T 2 = 1 := rfl

/-- Once at `1`, the orbit alternates `1,2,1,2,...` by parity. -/
theorem iter_one_even (m : Nat) : iter (2 * m) 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h, iter_add, ih]
    rfl

theorem iter_one_odd (m : Nat) : iter (2 * m + 1) 1 = 2 := by
  have h : 2 * m + 1 = 2 * m + 1 := rfl
  rw [iter_add, iter_one_even]
  rfl

/-- General phase lemma: if `c` reaches `1` at time `a`,
`9c-1` reaches `1` at time `b`, `a % 2 ≠ b % 2`, and there is
no same-clock meeting at any time `≤ max a b`, then there is
no same-clock meeting at any time. -/
theorem no_meet_of_phase {c a b : Nat}
    (ha : iter a c = 1) (hb : iter b (9 * c - 1) = 1)
    (hpar : a % 2 ≠ b % 2)
    (hfin : ∀ i, i ≤ max a b → iter i c ≠ iter i (9 * c - 1)) :
    ∀ i, iter i c ≠ iter i (9 * c - 1) := by
  intro i
  by_cases hi : i ≤ max a b
  · exact hfin i hi
  · -- i > a and i > b: both arms are in the 1<->2 cycle,
    -- in opposite phase.
    have hia : a < i := by have := Nat.le_max_left a b; omega
    have hib : b < i := by have := Nat.le_max_right a b; omega
    obtain ⟨da, rfl⟩ : ∃ d, i = a + d := ⟨i - a, by omega⟩
    -- after rewriting i, recompute the b-side decomposition
    have hda : 0 < da := by omega
    have e1 : iter (a + da) c = iter da 1 := by rw [iter_add, ha]
    obtain ⟨db, hdb⟩ : ∃ d, a + da = b + d := ⟨a + da - b, by omega⟩
    have e2 : iter (a + da) (9 * c - 1) = iter db 1 := by
      rw [hdb, iter_add, hb]
    rw [e1, e2]
    -- da and db have opposite parity since a,b do
    have hpar' : da % 2 ≠ db % 2 := by omega
    by_cases hda2 : da % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, da = 2 * m := ⟨da / 2, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, db = 2 * n + 1 := ⟨db / 2, by omega⟩
      rw [hm, hn, iter_one_even, iter_one_odd]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, da = 2 * m + 1 := ⟨da / 2, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, db = 2 * n := ⟨db / 2, by omega⟩
      rw [hm, hn, iter_one_odd, iter_one_even]
      omega

/-- Finite same-clock check up to a bound, by `decide`. -/
def noMeetUpTo (c bound : Nat) : Bool :=
  (List.range (bound + 1)).all fun i => iter i c != iter i (9 * c - 1)

theorem no_meet_of_check {c bound : Nat} (h : noMeetUpTo c bound = true) :
    ∀ i, i ≤ bound → iter i c ≠ iter i (9 * c - 1) := by
  intro i hi
  unfold noMeetUpTo at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  simpa using this

-- The six opposite-parity examples (n-607e786893).
-- 118: k=0 (23,80), k=1 (28,85), k=4 (23,112)
-- 226: k=6 (65,84), k=7 (32,89), k=8 (29,48)

theorem no_meet_118_k0 : ∀ i, iter i 118 ≠ iter i (9 * 118 - 1) :=
  no_meet_of_phase (a := 23) (b := 80) (by decide) (by decide)
    (by decide) (no_meet_of_check (by decide))

theorem no_meet_118_k1 : ∀ i, iter i 406 ≠ iter i (9 * 406 - 1) :=
  no_meet_of_phase (a := 28) (b := 85) (by decide) (by decide)
    (by decide) (no_meet_of_check (by decide))

theorem no_meet_118_k4 : ∀ i, iter i 1270 ≠ iter i (9 * 1270 - 1) :=
  no_meet_of_phase (a := 23) (b := 112) (by decide) (by decide)
    (by decide) (no_meet_of_check (by decide))

theorem no_meet_226_k6 : ∀ i, iter i 1954 ≠ iter i (9 * 1954 - 1) :=
  no_meet_of_phase (a := 65) (b := 84) (by decide) (by decide)
    (by decide) (no_meet_of_check (by decide))

theorem no_meet_226_k7 : ∀ i, iter i 2242 ≠ iter i (9 * 2242 - 1) :=
  no_meet_of_phase (a := 32) (b := 89) (by decide) (by decide)
    (by decide) (no_meet_of_check (by decide))

theorem no_meet_226_k8 : ∀ i, iter i 2530 ≠ iter i (9 * 2530 - 1) :=
  no_meet_of_phase (a := 29) (b := 48) (by decide) (by decide)
    (by decide) (no_meet_of_check (by decide))

/-- Residue forms of the examples: `118 + 288k`, `226 + 288k`. -/
theorem examples_118 :
    118 = 118 + 288 * 0 ∧ 406 = 118 + 288 * 1 ∧ 1270 = 118 + 288 * 4 := by
  decide

theorem examples_226 :
    1954 = 226 + 288 * 6 ∧ 2242 = 226 + 288 * 7 ∧ 2530 = 226 + 288 * 8 := by
  decide

/-- Depth-24 census arithmetic (n-607e786893): union counts
3004907/16777216 (118) and 1469871/16777216 (226); uncovered
majorities >82% and >91%.  Enumeration counts are explicit
hypotheses. -/
theorem census_of_enumeration
    {merged118 matched118 union118 merged226 matched226 union226 : Nat}
    (h118m : merged118 = 2985418) (h118t : matched118 = 19521)
    (h118u : union118 = 3004907)
    (h226m : merged226 = 1449537) (h226t : matched226 = 20388)
    (h226u : union226 = 1469871) :
    union118 ≤ merged118 + matched118 ∧
    union226 ≤ merged226 + matched226 ∧
    82 * 16777216 < 100 * (16777216 - union118) ∧
    91 * 16777216 < 100 * (16777216 - union226) ∧
    union118 * 5 < 16777216 ∧
    union226 * 11 < 16777216 := by
  omega

theorem census_bounds :
    3004907 ≤ 2985418 + 19521 ∧
    1469871 ≤ 1449537 + 20388 ∧
    82 * 16777216 < 100 * (16777216 - 3004907) ∧
    91 * 16777216 < 100 * (16777216 - 1469871) := by
  omega

#print axioms no_meet_of_phase
#print axioms no_meet_118_k0
#print axioms no_meet_226_k8
#print axioms census_of_enumeration

end HeightTwoPhaseCensus
