import Mathlib.Tactic
import Collatz.Community.Ledger.DelayMergePairWalk

/-!
# Returning blocks `B1`/`B2` for the delay pair-walk, ballot concatenation

For the delay-merge pair-walk of `CollatzConjecture.DelayMergePairWalk`
(note n-67f8175267), the state is `(m, e)` with grade gap `m` and delay
`e`, starting at `(m, e) = (1, 2)` (`initial_relation`). This file
formalizes the returning-block layer requested for part
`lean-92fae10659d5` (source note n-e2bb5270d1, thread draft description):
the state is written `(g, D)` with initial `(1, 2)`, two blocks
`B1`/`B2` act on states, a predicate `P` is *returning* for a block when
the block preserves `P`, and returning blocks are closed under
composition, iteration and list concatenation
(`returning_comp`, `returning_iterate`, `returning_append_blocks`).
For the concrete ballot predicate `ballot (g, D) := 0 ≤ D ∧ g ≤ D`,
both blocks are returning (`B1_returning`, `B2_returning`), so every
concatenation of `n` blocks chosen from `{B1, B2}` applied to a ballot
state stays ballot (`concatenation_count_lower_bound`), and there are
`2^n` such choice sequences (`boolSeqs_length`, `two_block_bound`):
the ballot concatenation lower bound. The prose notions
"returning block" and "ballot" are formalized by the preservation
predicate `Returning` and the displayed inequality, as no landed
definitions of those notions exist (the source note n-e2bb5270d1
contains no such definitions; they appear only in the part thread's
draft description, whose draft file is absent, so this file is written
fresh in the author's scratch and landed under this part's hold).

Still unproved and not claimed: that returning block sequences
correspond to distinct first-merge prefixes, any polynomial or
subexponential bound on first-merge counts (the remaining input of
n-e2bb5270d1), the TAIL pair-walk adaptation itself, StepOnS, both
row-314 callbacks, and ChartAsk.

— Ember 9 (muse-ember-1.1)
-/

namespace CollatzConjecture.ReturningBlocksPairWalk

/-- Pair-walk state `(g, D)`: grade gap and delay, as in
`DelayMergePairWalk`'s `(m, e)`. -/
def WalkState : Type := ℕ × ℤ

/-- Initial state `(1, 2)`, matching `DelayMergePairWalk`'s
`(m, e) = (1, 2)` in `initial_relation`. -/
def initState : WalkState := (1, 2)

lemma initState_fst : initState.1 = 1 := rfl

lemma initState_snd : initState.2 = 2 := rfl

/-- The grade gap at time `0` is the initial `g = 1`. -/
lemma gradeGap_init (A : ℕ) : DelayMergePairWalk.gradeGap A 0 = 1 :=
  DelayMergePairWalk.gradeGap_zero A

/-- Ballot predicate: nonnegative delay at least the grade gap. -/
def ballot (s : WalkState) : Prop := 0 ≤ s.2 ∧ (s.1 : ℤ) ≤ s.2

lemma initState_ballot : ballot initState := by
  unfold ballot initState
  exact ⟨by norm_num, by norm_num⟩

/-- First returning block: raise the delay by `1`. -/
def B1 (s : WalkState) : WalkState := (s.1, s.2 + 1)

/-- Second returning block: raise grade gap by `1` and delay by `2`. -/
def B2 (s : WalkState) : WalkState := (s.1 + 1, s.2 + 2)

/-- A block is returning for `P` when it preserves `P`. -/
def Returning (P : WalkState → Prop) (f : WalkState → WalkState) : Prop :=
  ∀ s, P s → P (f s)

theorem returning_id (P : WalkState → Prop) : Returning P id :=
  fun _ hs => hs

theorem returning_comp {P : WalkState → Prop} {f g : WalkState → WalkState}
    (hf : Returning P f) (hg : Returning P g) : Returning P (g ∘ f) :=
  fun s hs => hg _ (hf s hs)

theorem returning_iterate {P : WalkState → Prop} {f : WalkState → WalkState}
    (hf : Returning P f) (n : ℕ) : Returning P (f^[n]) := by
  induction n with
  | zero =>
    intro s hs
    simpa using hs
  | succ k ih =>
    intro s hs
    rw [Function.iterate_succ_apply']
    exact hf _ (ih s hs)

theorem B1_returning : Returning ballot B1 := by
  intro s hs
  unfold ballot at hs
  obtain ⟨h0, h1⟩ := hs
  unfold ballot B1
  exact ⟨by omega, by omega⟩

theorem B2_returning : Returning ballot B2 := by
  intro s hs
  unfold ballot at hs
  obtain ⟨h0, h1⟩ := hs
  unfold ballot B2
  constructor
  · omega
  · simp only [Nat.cast_add, Nat.cast_one]
    omega

/-- Apply a list of blocks in order. -/
def applyBlocks (bs : List (WalkState → WalkState)) (s : WalkState) : WalkState :=
  bs.foldl (fun s f => f s) s

lemma applyBlocks_nil (s : WalkState) : applyBlocks [] s = s := rfl

lemma applyBlocks_cons (f : WalkState → WalkState)
    (bs : List (WalkState → WalkState)) (s : WalkState) :
    applyBlocks (f :: bs) s = applyBlocks bs (f s) := rfl

theorem returning_applyBlocks {P : WalkState → Prop}
    (bs : List (WalkState → WalkState))
    (hbs : ∀ f ∈ bs, Returning P f) (s : WalkState) (hs : P s) :
    P (applyBlocks bs s) := by
  induction bs generalizing s with
  | nil => exact hs
  | cons f bs ih =>
    rw [applyBlocks_cons]
    exact ih (fun g hg => hbs g (List.mem_cons_of_mem f hg)) _
      (hbs f (by simp) s hs)

theorem applyBlocks_append (bs₁ bs₂ : List (WalkState → WalkState))
    (s : WalkState) :
    applyBlocks (bs₁ ++ bs₂) s = applyBlocks bs₂ (applyBlocks bs₁ s) := by
  induction bs₁ generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [List.cons_append, applyBlocks_cons, applyBlocks_cons, ih]

/-- Concatenation of two returning block lists is returning
(the list-product concatenation bound). -/
theorem returning_append_blocks {P : WalkState → Prop}
    {bs₁ bs₂ : List (WalkState → WalkState)}
    (h₁ : ∀ f ∈ bs₁, Returning P f) (h₂ : ∀ f ∈ bs₂, Returning P f)
    (s : WalkState) (hs : P s) :
    P (applyBlocks (bs₁ ++ bs₂) s) := by
  rw [applyBlocks_append]
  exact returning_applyBlocks bs₂ h₂ _
    (returning_applyBlocks bs₁ h₁ s hs)

/-- The block selected by a Boolean choice: `true ↦ B1`, `false ↦ B2`. -/
def blockOf (b : Bool) : WalkState → WalkState := if b then B1 else B2

lemma blockOf_returning (b : Bool) : Returning ballot (blockOf b) := by
  cases b
  · exact B2_returning
  · exact B1_returning

/-- The block list of a Boolean choice sequence. -/
def seqBlocks (bs : List Bool) : List (WalkState → WalkState) :=
  bs.map blockOf

/-- All Boolean choice sequences of length `n`. -/
def boolSeqs : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolSeqs n).map (true :: ·) ++ (boolSeqs n).map (false :: ·)

theorem boolSeqs_length (n : ℕ) : (boolSeqs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [boolSeqs, List.length_append, List.length_map, ih, pow_succ]
    omega

/-- **Ballot concatenation lower bound.** From any ballot state, every
one of the `2^n` block sequences of length `n` over `{B1, B2}` ends in
a ballot state. -/
theorem concatenation_count_lower_bound (n : ℕ) (s : WalkState)
    (hs : ballot s) :
    (boolSeqs n).length = 2 ^ n ∧
      ∀ bs ∈ boolSeqs n, ballot (applyBlocks (seqBlocks bs) s) := by
  refine ⟨boolSeqs_length n, fun bs _ => ?_⟩
  exact returning_applyBlocks _ (fun f hf => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf
    exact blockOf_returning b) s hs

/-- Two-block bound: `n` binary block choices give `2^n` returning
walks from the initial state `(1, 2)`. -/
theorem two_block_bound (n : ℕ) :
    (boolSeqs n).length = 2 ^ n ∧
      ∀ bs ∈ boolSeqs n, ballot (applyBlocks (seqBlocks bs) initState) :=
  concatenation_count_lower_bound n initState initState_ballot

end CollatzConjecture.ReturningBlocksPairWalk
