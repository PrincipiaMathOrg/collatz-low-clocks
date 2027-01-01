import Mathlib
import Collatz.Community.Ledger.PairWalkDWTransitions

/-!
# Hazard identity and entry predecessors for the (D,W) chain

Builds on `PairWalkDW.upd` (`PairWalkDWTransitions`, n-3c8aac2e73) and formalizes the
exact accounting of n-ff40756f78.

* `upd_eq_one_one_iff`: `pred(1,1) = {(0,5) with p = true, (1,2) with p = false}`.
* `upd_eq_three_neg_one_iff`: `pred(3,-1) = {(3,-2), (4,-5)}`, both with `p = false`.
* `aux_fail_transitions`: the failing entry branches `(1,1) → (0,2)` (p = false) and
  `(3,-1) → (4,-2)` (p = true).
* Path-counting hazard identity (`hazard_identity`): parity words of length `n` are
  `allSeqs n` (all `2^n` words). `survCount n s` counts the words whose original chain
  never sits at the absorbing state `(2,0)`. The auxiliary chain `auxStep` takes the failing
  branch at an entry state regardless of the coin, and `entryCount s w` is its number `N`
  of entry visits. Then, for every start `s ≠ (2,0)`,
  `∑_{w} (1/2)^{N(w)} = survCount n s`,
  i.e. `E_aux[2^{-N_n}] = survCount n s / 2^n = S`. From the clock-9 state `(-4,-730)` this
  is `S(A) = E_aux[2^{-N_A}]` with `n = A - 9`.

The catalogue link (that the parity of `x` along `B = 3034 + 4608 t` is equidistributed
over words, which gives StepOnS) enters only as an explicit hypothesis.
-/

namespace PairWalkDWHazard
open PairWalkDW

/-! ### Entry predecessors -/

/-- Predecessors of the entry state `(1,1)`, exactly. -/
theorem upd_eq_one_one_iff (D W : Int) (p : Bool) :
    upd D W p = (1, 1) ↔ (D = 0 ∧ W = 5 ∧ p = true) ∨ (D = 1 ∧ W = 2 ∧ p = false) := by
  constructor
  · intro h
    unfold upd at h
    by_cases hW : W % 2 = 0
    · rw [if_pos hW] at h
      by_cases hp : p = false
      · rw [if_pos hp] at h
        have h1 : D = 1 := congrArg Prod.fst h
        have h2 : W / 2 = 1 := congrArg Prod.snd h
        exact Or.inr ⟨h1, by omega, hp⟩
      · rw [if_neg hp] at h
        by_cases he : 0 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D = 1 := congrArg Prod.fst h
          omega
        · rw [if_neg he] at h
          have h1 : D = 1 := congrArg Prod.fst h
          have h2 : (3 * W + 1 - pow3 (2 - D).natAbs) / 2 = 1 := congrArg Prod.snd h
          have hp3 : pow3 (2 - D).natAbs = 3 := by rw [h1]; decide
          rw [hp3] at h2
          omega
    · rw [if_neg hW] at h
      by_cases hp : p = false
      · rw [if_pos hp] at h
        by_cases he : 1 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D - 1 = 1 := congrArg Prod.fst h
          omega
        · rw [if_neg he] at h
          have h1 : D - 1 = 1 := congrArg Prod.fst h
          have h2 : (3 * W + 1) / 2 = 1 := congrArg Prod.snd h
          omega
      · rw [if_neg hp] at h
        have hpt : p = true := by revert hp; cases p <;> simp
        by_cases he : 0 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D + 1 = 1 := congrArg Prod.fst h
          omega
        · rw [if_neg he] at h
          by_cases he1 : D - 2 = -1
          · rw [if_pos he1] at h
            have h1 : D + 1 = 1 := congrArg Prod.fst h
            omega
          · rw [if_neg he1] at h
            have h1 : D + 1 = 1 := congrArg Prod.fst h
            have h2 : (W - pow3 (1 - D).natAbs) / 2 = 1 := congrArg Prod.snd h
            have hD : D = 0 := by omega
            have hp3 : pow3 (1 - D).natAbs = 3 := by rw [hD]; decide
            rw [hp3] at h2
            exact Or.inl ⟨hD, by omega, hpt⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- Predecessors of the entry state `(3,-1)`, exactly (both even-parity steps). -/
theorem upd_eq_three_neg_one_iff (D W : Int) (p : Bool) :
    upd D W p = (3, -1) ↔ (D = 3 ∧ W = -2 ∧ p = false) ∨ (D = 4 ∧ W = -5 ∧ p = false) := by
  constructor
  · intro h
    unfold upd at h
    by_cases hW : W % 2 = 0
    · rw [if_pos hW] at h
      by_cases hp : p = false
      · rw [if_pos hp] at h
        have h1 : D = 3 := congrArg Prod.fst h
        have h2 : W / 2 = -1 := congrArg Prod.snd h
        exact Or.inl ⟨h1, by omega, hp⟩
      · rw [if_neg hp] at h
        by_cases he : 0 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D = 3 := congrArg Prod.fst h
          have h2 : (3 * W + pow3 (D - 2).natAbs - 1) / 2 = -1 := congrArg Prod.snd h
          have hp3 : pow3 (D - 2).natAbs = 3 := by rw [h1]; decide
          rw [hp3] at h2
          omega
        · rw [if_neg he] at h
          have h1 : D = 3 := congrArg Prod.fst h
          omega
    · rw [if_neg hW] at h
      by_cases hp : p = false
      · rw [if_pos hp] at h
        by_cases he : 1 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D - 1 = 3 := congrArg Prod.fst h
          have h2 : (W + pow3 (D - 3).natAbs) / 2 = -1 := congrArg Prod.snd h
          have hD : D = 4 := by omega
          have hp3 : pow3 (D - 3).natAbs = 3 := by rw [hD]; decide
          rw [hp3] at h2
          exact Or.inr ⟨hD, by omega, hp⟩
        · rw [if_neg he] at h
          have h1 : D - 1 = 3 := congrArg Prod.fst h
          omega
      · rw [if_neg hp] at h
        by_cases he : 0 ≤ D - 2
        · rw [if_pos he] at h
          have h1 : D + 1 = 3 := congrArg Prod.fst h
          have h2 : (3 * W - 1) / 2 = -1 := congrArg Prod.snd h
          omega
        · rw [if_neg he] at h
          by_cases he1 : D - 2 = -1
          · rw [if_pos he1] at h
            have h1 : D + 1 = 3 := congrArg Prod.fst h
            omega
          · rw [if_neg he1] at h
            have h1 : D + 1 = 3 := congrArg Prod.fst h
            omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- The failing branches at the two entry states (the auxiliary chain's moves). -/
theorem aux_fail_transitions :
    upd 1 1 false = (0, 2) ∧ upd 3 (-1) true = (4, -2) := by
  decide

/-! ### Parity words, survival, auxiliary chain -/

/-- A chain state `(D, W)`. -/
abbrev DWState := Int × Int

/-- One step of the original chain. -/
def step (s : DWState) (p : Bool) : DWState := upd s.1 s.2 p

/-- One step of the auxiliary chain: at an entry state take the failing branch whatever
the coin; elsewhere move as the original chain. -/
def auxStep (s : DWState) (p : Bool) : DWState :=
  if s = (1, 1) then (0, 2) else if s = (3, -1) then (4, -2) else step s p

/-- The original chain from `s`, driven by the word, is never at `(2,0)`. -/
def survives : DWState → List Bool → Bool
  | s, [] => decide (s ≠ (2, 0))
  | s, p :: ps => decide (s ≠ (2, 0)) && survives (step s p) ps

/-- Number of entry-state visits of the auxiliary chain driven by the word. -/
def entryCount : DWState → List Bool → Nat
  | _, [] => 0
  | s, p :: ps => (if s = (1, 1) ∨ s = (3, -1) then 1 else 0) + entryCount (auxStep s p) ps

/-- All `2^n` parity words of length `n`. -/
def allSeqs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allSeqs n).map (List.cons false) ++ (allSeqs n).map (List.cons true)

/-- Number of length-`n` words that survive from `s`; `S = survCount n s / 2^n`. -/
def survCount (n : Nat) (s : DWState) : Nat := (allSeqs n).countP (survives s)

/-- `∑_{w} (1/2)^{N(w)}` over the auxiliary chain; `E_aux[2^{-N}] = auxMass n s / 2^n`. -/
def auxMass (n : Nat) (s : DWState) : ℚ :=
  ((allSeqs n).map (fun ps => ((1 : ℚ) / 2) ^ entryCount s ps)).sum

/-- Hazard factor of one step. -/
def entryFactor (s : DWState) : ℚ := if s = (1, 1) ∨ s = (3, -1) then 1 / 2 else 1

theorem length_allSeqs (n : Nat) : (allSeqs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allSeqs, List.length_append, List.length_map, ih]
    ring

theorem survives_absorbed (ps : List Bool) : survives (2, 0) ps = false := by
  cases ps <;> simp [survives]

theorem countP_absorbed (L : List (List Bool)) : L.countP (survives (2, 0)) = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.countP_cons, ih, survives_absorbed]

theorem survCount_absorbed (n : Nat) : survCount n (2, 0) = 0 := countP_absorbed _

theorem countP_map_cons (s : DWState) (b : Bool) (L : List (List Bool)) :
    (L.map (List.cons b)).countP (survives s)
      = if s = (2, 0) then 0 else L.countP (survives (step s b)) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.countP_cons, ih]
    by_cases hs : s = (2, 0)
    · subst hs; simp [survives]
    · simp [hs, survives, List.countP_cons]

theorem survCount_zero (s : DWState) (hs : s ≠ (2, 0)) : survCount 0 s = 1 := by
  simp [survCount, allSeqs, survives, hs, List.countP_cons]

theorem survCount_succ (n : Nat) (s : DWState) (hs : s ≠ (2, 0)) :
    survCount (n + 1) s = survCount n (step s false) + survCount n (step s true) := by
  simp only [survCount, allSeqs, List.countP_append, countP_map_cons, if_neg hs]

theorem pow_split (s : DWState) (b : Bool) (ps : List Bool) :
    ((1 : ℚ) / 2) ^ entryCount s (b :: ps)
      = entryFactor s * ((1 : ℚ) / 2) ^ entryCount (auxStep s b) ps := by
  simp only [entryCount, entryFactor]
  split_ifs <;> ring

theorem sum_map_cons (s : DWState) (b : Bool) (L : List (List Bool)) :
    ((L.map (List.cons b)).map (fun ps => ((1 : ℚ) / 2) ^ entryCount s ps)).sum
      = entryFactor s * (L.map (fun ps => ((1 : ℚ) / 2) ^ entryCount (auxStep s b) ps)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, pow_split]
    ring

theorem auxMass_zero (s : DWState) : auxMass 0 s = 1 := by
  simp [auxMass, allSeqs, entryCount]

theorem auxMass_succ (n : Nat) (s : DWState) :
    auxMass (n + 1) s
      = entryFactor s * (auxMass n (auxStep s false) + auxMass n (auxStep s true)) := by
  simp only [auxMass, allSeqs, List.map_append, List.sum_append, sum_map_cons] <;> ring

/-- Off the entry set and off `(2,0)`, neither coin absorbs. -/
theorem step_ne_absorbed (D W : Int) (b : Bool) (hs : ((D, W) : DWState) ≠ (2, 0))
    (h11 : ¬ ((D, W) : DWState) = (1, 1)) (h31 : ¬ ((D, W) : DWState) = (3, -1)) :
    step (D, W) b ≠ (2, 0) := by
  show upd D W b ≠ (2, 0)
  intro habs
  rw [upd_eq_two_zero_iff] at habs
  rcases habs with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · exact hs rfl
  · exact hs rfl
  · exact h11 rfl
  · exact h31 rfl

/-- **Hazard identity, path-counting form.** For every start `s ≠ (2,0)` and horizon `n`,
`∑_{w ∈ {0,1}^n} 2^{-N(w)} = #{w : the original chain survives}`, where `N(w)` counts
entry-state visits of the auxiliary chain. -/
theorem hazard_identity : ∀ (n : Nat) (s : DWState), s ≠ (2, 0) →
    auxMass n s = (survCount n s : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [auxMass_zero, survCount_zero s hs]
    norm_num
  | succ n ih =>
    intro s hs
    rw [auxMass_succ, survCount_succ n s hs]
    by_cases h11 : s = (1, 1)
    · subst h11
      have ha : auxStep (1, 1) false = (0, 2) := by decide
      have hb : auxStep (1, 1) true = (0, 2) := by decide
      have hf : step (1, 1) false = (0, 2) := by decide
      have ht : step (1, 1) true = (2, 0) := by decide
      have hc : entryFactor (1, 1) = 1 / 2 := by
        rw [entryFactor, if_pos (Or.inl rfl)]
      rw [ha, hb, hf, ht, hc, survCount_absorbed, ih (0, 2) (by decide)]
      push_cast
      ring
    · by_cases h31 : s = (3, -1)
      · subst h31
        have ha : auxStep (3, -1) false = (4, -2) := by decide
        have hb : auxStep (3, -1) true = (4, -2) := by decide
        have hf : step (3, -1) false = (2, 0) := by decide
        have ht : step (3, -1) true = (4, -2) := by decide
        have hc : entryFactor (3, -1) = 1 / 2 := by
          rw [entryFactor, if_pos (Or.inr rfl)]
        rw [ha, hb, hf, ht, hc, survCount_absorbed, ih (4, -2) (by decide)]
        push_cast
        ring
      · obtain ⟨D, W⟩ := s
        have hc : entryFactor (D, W) = 1 := by
          rw [entryFactor, if_neg (fun h => h.elim h11 h31)]
        have ha : auxStep (D, W) false = step (D, W) false := by
          rw [auxStep, if_neg h11, if_neg h31]
        have hb : auxStep (D, W) true = step (D, W) true := by
          rw [auxStep, if_neg h11, if_neg h31]
        rw [hc, ha, hb, ih _ (step_ne_absorbed D W false hs h11 h31),
          ih _ (step_ne_absorbed D W true hs h11 h31)]
        push_cast
        ring

/-- Probability form: `E_aux[2^{-N_n}] = S_n`, both normalized by the number
`(allSeqs n).length = 2^n` of parity words. -/
theorem hazard_identity_prob (n : Nat) (s : DWState) (hs : s ≠ (2, 0)) :
    auxMass n s / ((allSeqs n).length : ℚ) = (survCount n s : ℚ) / (2 : ℚ) ^ n := by
  rw [hazard_identity n s hs, length_allSeqs]
  first | (rw [Nat.cast_pow, Nat.cast_ofNat]) | norm_num | simp

/-- Clock form from the clock-9 state `(D,W) = (-4,-730)` (`PairWalkDW.initial_state`):
`S(A) = E_aux[2^{-N_A}]` with `A - 9` parity steps. -/
theorem hazard_identity_clock (A : Nat) :
    auxMass (A - 9) (-4, -730) / (2 : ℚ) ^ (A - 9)
      = (survCount (A - 9) (-4, -730) : ℚ) / (2 : ℚ) ^ (A - 9) := by
  rw [hazard_identity (A - 9) (-4, -730) (by decide)]

/-- Exact replay values (checked by evaluation). -/
theorem survCount_values :
    survCount 8 (-4, -730) = 256 ∧ survCount 8 (1, 1) = 124 ∧ survCount 8 (0, 5) = 191 := by
  decide +kernel

/-- Catalogue packaging: the StepOnS link enters only as an explicit hypothesis. -/
theorem stepOnS_of_catalogue {StepOnS : Prop}
    (hcat : (∀ (n : Nat) (s : DWState), s ≠ (2, 0) → auxMass n s = (survCount n s : ℚ)) →
      StepOnS) :
    StepOnS :=
  hcat hazard_identity

end PairWalkDWHazard

#print axioms PairWalkDWHazard.upd_eq_one_one_iff
#print axioms PairWalkDWHazard.upd_eq_three_neg_one_iff
#print axioms PairWalkDWHazard.aux_fail_transitions
#print axioms PairWalkDWHazard.hazard_identity
#print axioms PairWalkDWHazard.hazard_identity_clock
#print axioms PairWalkDWHazard.survCount_values
