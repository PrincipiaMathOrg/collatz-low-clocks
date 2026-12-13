import Mathlib.Tactic

/-! # Finite completion automaton + phase non-closure (H=6 twin chains)

Standalone formalization of findings note n-65c032b6a6 (part
lean-713b91017f1f).  A prior holder reported a local-only
formalization (n-c4c38d8248) that was never queue-submitted or
landed; this module is written fresh, with the census recomputed
independently.  The prior holder's standalone version has since
landed as `CompletionAutomatonPhase.lean` (sha e5b8d5192c2b, census
as enumeration hypothesis); this companion module instead proves
the reachable count and closure by `decide`, partitions the
reachable set by explicit component lists, and states phase
non-closure as a no-function theorem.

Mathematical content.  The completion half of the twin-chain
automaton is finite: for the eight families
`(hc, w, hh, v, a)` below, the transition on the state
`(P mod 128, A mod 16)` is allowed iff `P = hh * 3 ^ A (mod 2 ^ v)`,
with successor
`P' = (hc * 3 ^ (A + a) + 2 ^ (w - v) * (P - hh * 3 ^ A)) mod 128`,
`A' = A + a mod 16` (`trans_some_iff`).  From the seven seed states
`(hh mod 128, 0)` the reachable set has exactly 100 states
(`reachable_length`, by `decide`) and is a fixed point of one
expansion step (`reachable_fixed`), so it is the full reachable
closure.  The explicit component lists below partition that set
with lengths `40, 40, 16, 1, 1, 1, 1` (`components_partition`);
that these lists are the strongly connected components (two
recurrent 40-state classes, one 16-state class with exits, four
transient singletons, as computed in n-65c032b6a6) enters through
the explicit enumeration hypothesis of `census_of_enumeration`,
exactly as the part goal allows.

The phase half does not close.  The digit block is
`d = (hh - T) * inv2U (mod 3 ^ a)` where `inv2U` is an inverse of
`2 ^ U` modulo `3 ^ a`, and
`T' = hc + 2 ^ (w - v) * (T + 2 ^ U * d - hh) / 3 ^ a`
(`digit`, `nextT`, with `digit_congr` certifying
`T + 2 ^ U * d = hh (mod 3 ^ a)`).  Two explicit lifts
`T1 = 16479827538559` and `T2 = 218188170687103` have the same
`T mod 729 = 70`, the same digit `d = 285` at `U = 48` for family
index 1, yet `T' mod 729` is `650` versus `408`
(`counterexample_values`).  Hence no function of the finite phase
key `(P mod 128, A mod 16, U, T mod 729)` determines the next
`T' mod 729` (`phase_not_closed`): a Dolgopyat bound for hole-at-0
cannot run on that finite state and needs a 3-adic lift.

Rank label: standalone finite-automaton arithmetic only.  This
serves `noDivergentOrbit` by route labelling (certifying the finite
completion state and the phase-lift obstruction for the hole-at-0
exclusion feeding `Row314BuyerFootprints.open_steps_iff_remaining`);
no transfer to `Row314ResidualBuyerRank.rank`,
`Row314BuyerFootprints.weight L`, or the Ray40 common rank is
claimed, and neither row-314 callback is discharged. -/

namespace CollatzConjecture.CompletionAutomatonPhase

/-- One twin-chain family `(hc, w, hh, v, a)`. -/
structure Fam where
  hc : ℕ
  w : ℕ
  hh : ℕ
  v : ℕ
  a : ℕ
deriving DecidableEq, Repr

/-- The eight families of n-65c032b6a6, in order (0-based). -/
def families : List Fam :=
  [⟨1703, 14, 359, 7, 3⟩, ⟨8583, 14, 3055, 3, 6⟩,
   ⟨9895, 14, 2087, 7, 3⟩, ⟨12927, 14, 511, 3, 4⟩,
   ⟨1479, 15, 263, 3, 6⟩, ⟨12127, 15, 959, 5, 4⟩,
   ⟨28511, 15, 2255, 5, 4⟩, ⟨23639, 15, 4207, 3, 6⟩]

/-- Family index 1, the family of the phase counterexample. -/
def fam1 : Fam := ⟨8583, 14, 3055, 3, 6⟩

/-- Family index 3. -/
def fam3 : Fam := ⟨12927, 14, 511, 3, 4⟩

/-- Family index 4. -/
def fam4 : Fam := ⟨1479, 15, 263, 3, 6⟩

/-- A family is allowed at state `(P, A)` iff
`P = hh * 3 ^ A (mod 2 ^ v)`. -/
def Allowed (f : Fam) (P A : ℕ) : Prop :=
  P % 2 ^ f.v = (f.hh * 3 ^ A) % 2 ^ f.v

instance (f : Fam) (P A : ℕ) : Decidable (Allowed f P A) :=
  inferInstanceAs (Decidable (_ = _))

/-- Successor `P'` in `0 .. 127`:
`(hc * 3 ^ (A + a) + 2 ^ (w - v) * (P - hh * 3 ^ A)) mod 128`,
computed over the integers. -/
def succP (f : Fam) (P A : ℕ) : ℕ :=
  ((f.hc * 3 ^ (A + f.a) : ℤ)
    + 2 ^ (f.w - f.v) * ((P : ℤ) - f.hh * 3 ^ A)) % 128 |>.toNat

/-- The completion transition on `(P mod 128, A mod 16)`. -/
def trans (f : Fam) (P A : ℕ) : Option (ℕ × ℕ) :=
  if Allowed f P A then some (succP f P A, (A + f.a) % 16) else none

/-- The transition fires iff the family is allowed, and then the
successor is given by the stated formula. -/
theorem trans_some_iff (f : Fam) (P A P' A' : ℕ) :
    trans f P A = some (P', A') ↔
      Allowed f P A ∧ P' = succP f P A ∧ A' = (A + f.a) % 16 := by
  unfold trans
  by_cases h : Allowed f P A
  · rw [if_pos h]
    constructor
    · intro hsome
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      exact ⟨h, hsome.1.symm, hsome.2.symm⟩
    · rintro ⟨-, rfl, rfl⟩
      rfl
  · rw [if_neg h]
    constructor
    · intro hsome
      cases hsome
    · rintro ⟨hallowed, -, -⟩
      exact absurd hallowed h

/-- The transition is blocked iff the family is not allowed. -/
theorem trans_none_iff (f : Fam) (P A : ℕ) :
    trans f P A = none ↔ ¬ Allowed f P A := by
  unfold trans
  by_cases h : Allowed f P A
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

/-- Encode a state `(P, A)` with `P < 128`, `A < 16` as `P + 128 * A`. -/
def encode (s : ℕ × ℕ) : ℕ := s.1 + 128 * s.2

/-- All successors of an encoded state, over the eight families. -/
def successors (s : ℕ) : List ℕ :=
  families.filterMap (fun f => (trans f (s % 128) (s / 128)).map encode)

/-- One breadth-first expansion step, deduplicated. -/
def expand (states : List ℕ) : List ℕ :=
  (states ++ states.flatMap successors).dedup

/-- Seed states `(hh mod 128, 0)` for the eight families
(111 occurs twice, hence seven seeds). -/
def seeds : List ℕ := [7, 39, 63, 79, 103, 111, 127]

/-- The reachable set: 16 expansion steps from the seeds
(the breadth-first closure stabilizes at step 15). -/
def reachable : List ℕ := expand^[16] seeds

/-- Exactly 100 reachable states. -/
theorem reachable_length : reachable.length = 100 := by
  decide +kernel

/-- The reachable set is closed under one more expansion step,
so it is the full reachable closure of the seeds. -/
theorem reachable_fixed :
    (expand reachable).length = 100 ∧
    (∀ s ∈ expand reachable, s ∈ reachable) ∧
    (∀ s ∈ reachable, s ∈ expand reachable) := by
  decide +kernel

/-- Every seed is reachable. -/
theorem seeds_subset : ∀ s ∈ seeds, s ∈ reachable := by
  decide +kernel

/-- First recurrent component (40 states, `A` even), encoded. -/
def compA : List ℕ :=
  [7, 775, 1799, 527, 1551, 1807, 23, 279, 1559, 31, 1311, 1823,
   807, 1063, 559, 815, 311, 567, 1079, 1335, 63, 319, 831, 1087,
   71, 583, 335, 1871, 1367, 1623, 1119, 1375, 1127, 1639, 1895,
   879, 1391, 1647, 631, 383]

/-- Second recurrent component (40 states, `A` odd), encoded. -/
def compB : List ℕ :=
  [1413, 1669, 653, 909, 149, 917, 1941, 1181, 1437, 421, 677, 1189,
   1445, 685, 1709, 1965, 1205, 1717, 1973, 189, 445, 957, 1213,
   197, 453, 1733, 973, 1485, 1741, 213, 725, 221, 1501, 2013,
   741, 493, 2029, 1013, 1269, 509]

/-- The 16-state component (pure family 0/2 cycle with exits), encoded. -/
def compC : List ℕ :=
  [645, 1031, 783, 1173, 413, 287, 1701, 941, 181, 1591, 1469,
   1343, 1997, 599, 103, 1903]

/-- The four transient singleton components, encoded. -/
def singletons : List ℕ := [127, 111, 79, 39]

/-- The explicit component lists partition the reachable set,
with lengths `40, 40, 16, 1, 1, 1, 1`.  That they are the
strongly connected components is the enumeration input of
`census_of_enumeration`. -/
theorem components_partition :
    compA.length = 40 ∧ compB.length = 40 ∧ compC.length = 16 ∧
    singletons.length = 4 ∧
    (compA ++ compB ++ compC ++ singletons).length = 100 ∧
    ∀ s ∈ reachable, s ∈ compA ++ compB ++ compC ++ singletons ∧
    ∀ s ∈ compA ++ compB ++ compC ++ singletons, s ∈ reachable := by
  decide +kernel

/-- Census packaging: reachable count 100 (proved above) together
with the SCC sizes `[40, 40, 16, 1, 1, 1, 1]` as an explicit
enumeration hypothesis, as the part goal allows. -/
theorem census_of_enumeration (sccSizes : List ℕ)
    (hscc : sccSizes = [40, 40, 16, 1, 1, 1, 1]) :
    reachable.length = 100 ∧ sccSizes = [40, 40, 16, 1, 1, 1, 1] :=
  ⟨reachable_length, hscc⟩

/-- Digit block `d = (hh - T) * inv2U (mod 3 ^ a)`, where `inv2U`
is an inverse of `2 ^ U` modulo `3 ^ a` (see `digit_congr`).
Written with natural subtraction via `hh + 3 ^ a - T % 3 ^ a`,
which is congruent to `hh - T` modulo `3 ^ a`. -/
def digit (f : Fam) (T _U inv2U : ℕ) : ℕ :=
  ((f.hh + 3 ^ f.a - T % 3 ^ f.a) * inv2U) % 3 ^ f.a

/-- Next phase value
`T' = hc + 2 ^ (w - v) * (T + 2 ^ U * d - hh) / 3 ^ a`. -/
def nextT (f : Fam) (T U inv2U : ℕ) : ℕ :=
  f.hc + 2 ^ (f.w - f.v) * ((T + 2 ^ U * digit f T U inv2U - f.hh) / 3 ^ f.a)

/-- The digit does its job: if `inv2U` inverts `2 ^ U` modulo
`3 ^ a`, then `T + 2 ^ U * d = hh (mod 3 ^ a)`, so the division
in `nextT` is the exact digit-block quotient whenever
`hh ≤ T + 2 ^ U * d`. -/
theorem digit_congr (f : Fam) (T U inv2U : ℕ)
    (hinv : 2 ^ U * inv2U ≡ 1 [MOD 3 ^ f.a]) :
    T + 2 ^ U * digit f T U inv2U ≡ f.hh [MOD 3 ^ f.a] := by
  have hm : 0 < 3 ^ f.a := pow_pos (by norm_num) _
  have hcast : ((T + 2 ^ U * digit f T U inv2U : ℕ) : ZMod (3 ^ f.a))
      = (f.hh : ZMod (3 ^ f.a)) := by
    have hinv' : ((2 ^ U * inv2U : ℕ) : ZMod (3 ^ f.a)) = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (2 ^ U * inv2U) 1 (3 ^ f.a)).mpr hinv
      simpa using h
    have hdigit : (digit f T U inv2U : ZMod (3 ^ f.a))
        = ((f.hh : ZMod (3 ^ f.a)) - T) * inv2U := by
      unfold digit
      rw [ZMod.natCast_mod, Nat.cast_mul,
        Nat.cast_sub (by
          have : T % 3 ^ f.a ≤ 3 ^ f.a := Nat.le_of_lt (Nat.mod_lt _ hm)
          omega)]
      push_cast
      have h3 : (3 : ZMod (3 ^ f.a)) ^ f.a = 0 := by
        exact_mod_cast (ZMod.natCast_self (3 ^ f.a))
      simp [h3]
    rw [Nat.cast_add, Nat.cast_mul, hdigit]
    have h2 : ((2 ^ U : ℕ) : ZMod (3 ^ f.a)) * inv2U = 1 := by
      push_cast at hinv' ⊢
      convert hinv' using 1
    calc (T : ZMod (3 ^ f.a))
          + (2 ^ U : ℕ) * (((f.hh : ZMod (3 ^ f.a)) - T) * inv2U)
        = T + ((f.hh : ZMod (3 ^ f.a)) - T)
            * (((2 ^ U : ℕ) : ZMod (3 ^ f.a)) * inv2U) := by ring
      _ = f.hh := by
          rw [h2]
          ring
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

/-- The two explicit lifts of the counterexample. -/
def T1 : ℕ := 16479827538559

/-- The second explicit lift. -/
def T2 : ℕ := 218188170687103

/-- Counterexample values at `U = 48` (inverse of `2 ^ 48`
modulo `729` is `226`; modulo `81` is `64`): both lifts have
`T mod 729 = 70` and the same digit `285` for family index 1,
yet `T' mod 729` differs, `650` versus `408`; families index 3
and 4 also differ, `495` versus `504` and `120` versus `365`. -/
theorem counterexample_values :
    T1 % 729 = 70 ∧ T2 % 729 = 70 ∧
    digit fam1 T1 48 226 = 285 ∧ digit fam1 T2 48 226 = 285 ∧
    nextT fam1 T1 48 226 % 729 = 650 ∧
    nextT fam1 T2 48 226 % 729 = 408 ∧
    nextT fam3 T1 48 64 % 729 = 495 ∧
    nextT fam3 T2 48 64 % 729 = 504 ∧
    nextT fam4 T1 48 226 % 729 = 120 ∧
    nextT fam4 T2 48 226 % 729 = 365 := by
  decide +kernel

/-- Phase non-closure: no function of the finite phase key
`(P mod 128, A mod 16, U, T mod 729)` — here at the key
`(7, 14, 48, 70)` of n-65c032b6a6 — determines the next
`T' mod 729` for family index 1.  The two lifts share the key
and the digit, but not the successor. -/
theorem phase_not_closed :
    ¬ ∃ g : ℕ × ℕ × ℕ × ℕ → ℕ,
      ∀ T : ℕ, g (7, 14, 48, T % 729) = nextT fam1 T 48 226 % 729 := by
  rintro ⟨g, hg⟩
  have h1 := hg T1
  have h2 := hg T2
  have hv := counterexample_values
  rw [hv.1] at h1
  rw [hv.2.1] at h2
  rw [hv.2.2.2.2.1] at h1
  rw [hv.2.2.2.2.2.1] at h2
  omega

end CollatzConjecture.CompletionAutomatonPhase
