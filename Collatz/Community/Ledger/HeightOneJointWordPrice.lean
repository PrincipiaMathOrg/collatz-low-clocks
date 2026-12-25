import Collatz.Community.Ledger.HeightOneJointReturn

/-!
# Exact price of a word of return blocks

`HeightOneJointReturn.word` realises a list of return blocks on a progression whose first lift is
existential.  Here the first lift is computed.  A `State` records the parameter progression
`K + M * j` of the grid chain, the head `c + A * j` and the number `N` of steps.  `compose` follows a
list of blocks, each with the residue `k` at which the head meets the class of the block, and
`compose_sound` shows that the result is the exact affine map of the whole word.

`heads_affordable` is the price statement: if `F * (27 * c - 7) ≤ B0` at the first lift and
`F * (27 * A) ≤ D` for the strides, both returned heads cost at most the buyer at every lift.
-/

namespace CollatzConjecture.HeightOneJointWordPrice

open HeightOneJointReturn (Block Returns returns returns_checked Chain extend_at three_base
  sparse_base)

set_option exponentiation.threshold 4096

/-- Parameter `K + M * j`, head `c + A * j`, after `N` steps. -/
structure State where
  K : ℕ
  M : ℕ
  c : ℕ
  A : ℕ
  N : ℕ
  deriving DecidableEq

/-- The quotient at which the head `c + A * k` meets the class `t + 2 ^ e * m` of the block. -/
def quotient (s : State) (b : Block) (k : ℕ) : ℕ := (s.c + s.A * k - b.t) / 2 ^ b.e

/-- One block at the residue `k`; `none` when the head at `k` is not in the class of the block. -/
def stage (s : State) (b : Block) (k : ℕ) : Option State :=
  if s.c + s.A * k = b.t + 2 ^ b.e * quotient s b k then
    some ⟨s.K + s.M * k, s.M * 2 ^ b.e, b.c + b.a * quotient s b k, b.a * s.A, b.e + s.N⟩
  else none

/-- A list of blocks with their residues, in order. -/
def compose : State → List (Block × ℕ) → Option State
  | s, [] => some s
  | s, x :: L =>
    match stage s x.1 x.2 with
    | some s' => compose s' L
    | none => none

/-- The state describes the two points `lo`, `hi` of a grid chain. -/
def Holds (lo hi : ℕ → ℕ) (s : State) : Prop :=
  Chain (fun j => lo (s.K + s.M * j)) (fun j => hi (s.K + s.M * j)) s.N s.c s.A

theorem holds_start {lo hi : ℕ → ℕ} {N c A : ℕ} (chain : Chain lo hi N c A) :
    Holds lo hi ⟨0, 1, c, A, N⟩ := by
  intro j
  have same := chain j
  simpa using same

theorem stage_sound {lo hi : ℕ → ℕ} {s s' : State} {b : Block} {k : ℕ} (holds : Holds lo hi s)
    (valid : Returns b) (step : stage s b k = some s') : Holds lo hi s' := by
  unfold stage at step
  split at step
  · rename_i meet
    obtain rfl := Option.some.inj step
    intro j
    have next := extend_at holds valid meet j
    have argument : s.K + s.M * (k + 2 ^ b.e * j) = s.K + s.M * k + s.M * 2 ^ b.e * j := by ring
    beta_reduce at next
    rw [argument] at next
    exact next
  · exact absurd step (by simp)

theorem compose_sound {lo hi : ℕ → ℕ} : ∀ (L : List (Block × ℕ)) (s s' : State),
    Holds lo hi s → (∀ x ∈ L, Returns x.1) → compose s L = some s' → Holds lo hi s' := by
  intro L
  induction L with
  | nil =>
    intro s s' holds _ run
    obtain rfl := Option.some.inj run
    exact holds
  | cons x L ih =>
    intro s s' holds valid run
    simp only [compose] at run
    cases step : stage s x.1 x.2 with
    | none => rw [step] at run; exact absurd run (by simp)
    | some t =>
      rw [step] at run
      exact ih t s' (stage_sound holds (valid x List.mem_cons_self) step)
        (fun y hy => valid y (List.mem_cons_of_mem _ hy)) run

/-- Base and stride inequalities pay both returned heads at every lift. -/
theorem heads_affordable {F B0 D c A : ℕ} (pos : 0 < c) (base : F * (27 * c - 7) ≤ B0)
    (stride : F * (27 * A) ≤ D) (j : ℕ) :
    0 < c + A * j ∧ F * (c + A * j) ≤ B0 + D * j ∧
      0 < 27 * (c + A * j) - 7 ∧ F * (27 * (c + A * j) - 7) ≤ B0 + D * j := by
  have upper : 27 * (c + A * j) - 7 = 27 * c - 7 + 27 * A * j := by
    rw [Nat.mul_add, Nat.mul_assoc]
    exact Nat.sub_add_comm (by omega)
  have high : F * (27 * (c + A * j) - 7) ≤ B0 + D * j := by
    rw [upper, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right j stride)
  have order : c + A * j ≤ 27 * (c + A * j) - 7 := by
    generalize A * j = w
    omega
  exact ⟨by omega, (Nat.mul_le_mul_left F order).trans high, by omega, high⟩

/-- An affordable positive value reached by original steps from `X`. -/
def Reached (F B X : ℕ) : Prop := ∃ z i, 0 < z ∧ F * z ≤ B ∧ shortcutStep^[i] X = z

/-- The whole word on a grid `lo p = B0' + D' * p`: both original points reach affordable heads at
every lift of the computed progression. -/
theorem word_reached {lo hi : ℕ → ℕ} {s0 s : State} {F B0 D : ℕ} (start : Holds lo hi s0)
    (L : List (Block × ℕ)) (valid : ∀ x ∈ L, Returns x.1) (run : compose s0 L = some s)
    (pos : 0 < s.c) (base : F * (27 * s.c - 7) ≤ B0) (stride : F * (27 * s.A) ≤ D)
    (grid : ∀ j, lo (s.K + s.M * j) = B0 + D * j) (j : ℕ) :
    Reached F (lo (s.K + s.M * j)) (lo (s.K + s.M * j)) ∧
      Reached F (lo (s.K + s.M * j)) (hi (s.K + s.M * j)) := by
  obtain ⟨low, high⟩ := compose_sound L s0 s start valid run j
  obtain ⟨p1, c1, p2, c2⟩ := heads_affordable pos base stride j
  beta_reduce at low high
  rw [grid j]
  exact ⟨⟨_, s.N, p1, c1, by rw [← grid j]; exact low⟩, ⟨_, s.N, p2, c2, high⟩⟩

/-- Three Rows grid: `B = 82 + 576 * (5 + 64 * p)`, fee `2 ^ 1029`. -/
theorem three_reached (L : List (Block × ℕ)) (inside : ∀ x ∈ L, x.1 ∈ returns) {s : State}
    (run : compose ⟨0, 1, 176, 2187, 12⟩ L = some s) (pos : 0 < s.c)
    (base : 2 ^ 1029 * (27 * s.c - 7) ≤ 82 + 576 * (5 + 64 * s.K))
    (stride : 2 ^ 1029 * (27 * s.A) ≤ 36864 * s.M) (j : ℕ) :
    Reached (2 ^ 1029) (82 + 576 * (5 + 64 * (s.K + s.M * j)))
        (82 + 576 * (5 + 64 * (s.K + s.M * j))) ∧
      Reached (2 ^ 1029) (82 + 576 * (5 + 64 * (s.K + s.M * j)))
        (9 * (82 + 576 * (5 + 64 * (s.K + s.M * j))) - 1) :=
  word_reached (lo := fun p => 82 + 576 * (5 + 64 * p)) (holds_start three_base) L
    (fun x hx => returns_checked x.1 (inside x hx)) run pos base stride (fun j => by ring) j

/-- Sparse grid: `B = 10 + 144 * (247 + 256 * p)`, fee `196609`. -/
theorem sparse_reached (L : List (Block × ℕ)) (inside : ∀ x ∈ L, x.1 ∈ returns) {s : State}
    (run : compose ⟨0, 1, 2111, 2187, 12⟩ L = some s) (pos : 0 < s.c)
    (base : 196609 * (27 * s.c - 7) ≤ 10 + 144 * (247 + 256 * s.K))
    (stride : 196609 * (27 * s.A) ≤ 36864 * s.M) (j : ℕ) :
    Reached 196609 (10 + 144 * (247 + 256 * (s.K + s.M * j)))
        (10 + 144 * (247 + 256 * (s.K + s.M * j))) ∧
      Reached 196609 (10 + 144 * (247 + 256 * (s.K + s.M * j)))
        (9 * (10 + 144 * (247 + 256 * (s.K + s.M * j))) - 1) :=
  word_reached (lo := fun p => 10 + 144 * (247 + 256 * p)) (holds_start sparse_base) L
    (fun x hx => returns_checked x.1 (inside x hx)) run pos base stride (fun j => by ring) j

/-- Sparse word: 3 return blocks with the residues at which each is met. -/
def sparseWord : List (Block × ℕ) := [
  (⟨8,21,1,9⟩, 66), (⟨10,84,1,9⟩, 925), (⟨10,84,1,9⟩, 662)
]

/-- Its exact affine map: parameter `K + M * j`, head `c + A * j`, 40 steps. -/
def sparseState : State :=
  ⟨173776194, 268435456, 1032112, 1594323, 40⟩

theorem sparse_inside : ∀ x ∈ sparseWord, x.1 ∈ returns := by decide +kernel

theorem sparse_state : compose ⟨0, 1, 2111, 2187, 12⟩ sparseWord = some sparseState := by decide +kernel

theorem sparse_positive : 0 < sparseState.c := by decide +kernel

theorem sparse_word_base : 196609 * (27 * sparseState.c - 7) ≤ 10 + 144 * (247 + 256 * sparseState.K) := by
  decide +kernel

theorem sparse_word_stride : 196609 * (27 * sparseState.A) ≤ 36864 * sparseState.M := by decide +kernel

/-- Explicit progression: both original points reach affordable heads at every lift. -/
theorem sparse_explicit (j : ℕ) :
    Reached (196609) (10 + 144 * (247 + 256 * (sparseState.K + sparseState.M * j)))
        (10 + 144 * (247 + 256 * (sparseState.K + sparseState.M * j))) ∧
      Reached (196609) (10 + 144 * (247 + 256 * (sparseState.K + sparseState.M * j)))
        (9 * (10 + 144 * (247 + 256 * (sparseState.K + sparseState.M * j))) - 1) :=
  sparse_reached sparseWord sparse_inside sparse_state sparse_positive sparse_word_base sparse_word_stride j

/-- Rejecting control: the same word with the head raised by one is not its affine map. -/
theorem sparse_changed_endpoint_fails :
    compose ⟨0, 1, 2111, 2187, 12⟩ sparseWord ≠ some
      ⟨173776194, 268435456, 1032113, 1594323, 40⟩ := by
  decide +kernel

/-- Rejecting control: twice the fee is not paid at the first lift. -/
theorem sparse_doubled_fee_fails :
    ¬(2 * 196609 * (27 * sparseState.c - 7) ≤ 10 + 144 * (247 + 256 * sparseState.K)) := by
  decide +kernel

/-- Rejecting control: the first two blocks alone fail the stride inequality. -/
theorem sparse_two_blocks_fail :
    compose ⟨0, 1, 2111, 2187, 12⟩ (sparseWord.take 2) = some ⟨236866, 262144, 160066, 177147, 30⟩ ∧
      ¬(196609 * (27 * 177147) ≤ 36864 * 262144) := by
  decide +kernel

/-- Three Rows word: 151 return blocks with the residues at which each is met. -/
def threeWord : List (Block × ℕ) := [
  (⟨10,84,1,9⟩, 876), (⟨10,84,1,9⟩, 260), (⟨10,84,1,9⟩, 407), (⟨10,84,1,9⟩, 754),
  (⟨10,84,1,9⟩, 749), (⟨10,84,1,9⟩, 709), (⟨10,84,1,9⟩, 954), (⟨10,84,1,9⟩, 713),
  (⟨10,84,1,9⟩, 949), (⟨10,84,1,9⟩, 751), (⟨10,84,1,9⟩, 148), (⟨10,84,1,9⟩, 861),
  (⟨10,84,1,9⟩, 988), (⟨10,84,1,9⟩, 588), (⟨10,84,1,9⟩, 121), (⟨10,84,1,9⟩, 340),
  (⟨10,84,1,9⟩, 370), (⟨10,84,1,9⟩, 442), (⟨10,84,1,9⟩, 778), (⟨10,84,1,9⟩, 356),
  (⟨10,84,1,9⟩, 971), (⟨10,84,1,9⟩, 236), (⟨10,84,1,9⟩, 508), (⟨10,84,1,9⟩, 983),
  (⟨10,84,1,9⟩, 758), (⟨10,84,1,9⟩, 558), (⟨10,84,1,9⟩, 297), (⟨10,84,1,9⟩, 807),
  (⟨10,84,1,9⟩, 185), (⟨10,84,1,9⟩, 660), (⟨10,84,1,9⟩, 765), (⟨10,84,1,9⟩, 76),
  (⟨10,84,1,9⟩, 972), (⟨10,84,1,9⟩, 473), (⟨10,84,1,9⟩, 403), (⟨10,84,1,9⟩, 190),
  (⟨10,84,1,9⟩, 916), (⟨10,84,1,9⟩, 440), (⟨10,84,1,9⟩, 358), (⟨10,84,1,9⟩, 802),
  (⟨10,84,1,9⟩, 7), (⟨10,84,1,9⟩, 963), (⟨10,84,1,9⟩, 833), (⟨10,84,1,9⟩, 850),
  (⟨10,84,1,9⟩, 339), (⟨10,84,1,9⟩, 674), (⟨10,84,1,9⟩, 846), (⟨10,84,1,9⟩, 376),
  (⟨10,84,1,9⟩, 495), (⟨10,84,1,9⟩, 1000), (⟨10,84,1,9⟩, 9), (⟨10,84,1,9⟩, 596),
  (⟨10,84,1,9⟩, 283), (⟨10,84,1,9⟩, 1021), (⟨10,84,1,9⟩, 794), (⟨10,84,1,9⟩, 230),
  (⟨10,84,1,9⟩, 16), (⟨10,84,1,9⟩, 791), (⟨10,84,1,9⟩, 201), (⟨10,84,1,9⟩, 754),
  (⟨10,84,1,9⟩, 508), (⟨10,84,1,9⟩, 36), (⟨10,84,1,9⟩, 335), (⟨10,84,1,9⟩, 953),
  (⟨10,84,1,9⟩, 718), (⟨10,84,1,9⟩, 81), (⟨10,84,1,9⟩, 72), (⟨10,84,1,9⟩, 959),
  (⟨10,84,1,9⟩, 836), (⟨10,84,1,9⟩, 423), (⟨10,84,1,9⟩, 434), (⟨10,84,1,9⟩, 251),
  (⟨10,84,1,9⟩, 344), (⟨10,84,1,9⟩, 856), (⟨10,84,1,9⟩, 297), (⟨10,84,1,9⟩, 697),
  (⟨10,84,1,9⟩, 348), (⟨10,84,1,9⟩, 957), (⟨10,84,1,9⟩, 418), (⟨10,84,1,9⟩, 234),
  (⟨10,84,1,9⟩, 177), (⟨10,84,1,9⟩, 267), (⟨10,84,1,9⟩, 332), (⟨10,84,1,9⟩, 516),
  (⟨10,84,1,9⟩, 943), (⟨10,84,1,9⟩, 340), (⟨10,84,1,9⟩, 310), (⟨10,84,1,9⟩, 63),
  (⟨10,84,1,9⟩, 185), (⟨10,84,1,9⟩, 423), (⟨10,84,1,9⟩, 870), (⟨10,84,1,9⟩, 869),
  (⟨10,84,1,9⟩, 814), (⟨10,84,1,9⟩, 591), (⟨10,84,1,9⟩, 342), (⟨10,84,1,9⟩, 195),
  (⟨10,84,1,9⟩, 70), (⟨10,84,1,9⟩, 138), (⟨10,84,1,9⟩, 290), (⟨10,84,1,9⟩, 28),
  (⟨10,84,1,9⟩, 640), (⟨10,84,1,9⟩, 762), (⟨10,84,1,9⟩, 390), (⟨10,84,1,9⟩, 664),
  (⟨10,84,1,9⟩, 760), (⟨10,84,1,9⟩, 114), (⟨10,84,1,9⟩, 171), (⟨10,84,1,9⟩, 583),
  (⟨10,84,1,9⟩, 219), (⟨10,84,1,9⟩, 942), (⟨10,84,1,9⟩, 48), (⟨10,84,1,9⟩, 192),
  (⟨10,84,1,9⟩, 607), (⟨10,84,1,9⟩, 904), (⟨10,84,1,9⟩, 415), (⟨10,84,1,9⟩, 877),
  (⟨10,84,1,9⟩, 2), (⟨10,84,1,9⟩, 731), (⟨10,84,1,9⟩, 900), (⟨10,84,1,9⟩, 396),
  (⟨10,84,1,9⟩, 73), (⟨10,84,1,9⟩, 976), (⟨10,84,1,9⟩, 33), (⟨10,84,1,9⟩, 225),
  (⟨10,84,1,9⟩, 922), (⟨10,84,1,9⟩, 448), (⟨10,84,1,9⟩, 863), (⟨10,84,1,9⟩, 437),
  (⟨10,84,1,9⟩, 1001), (⟨10,84,1,9⟩, 627), (⟨10,84,1,9⟩, 471), (⟨10,84,1,9⟩, 507),
  (⟨10,84,1,9⟩, 714), (⟨10,84,1,9⟩, 1004), (⟨10,84,1,9⟩, 974), (⟨10,84,1,9⟩, 397),
  (⟨10,84,1,9⟩, 1008), (⟨10,84,1,9⟩, 89), (⟨10,84,1,9⟩, 521), (⟨10,84,1,9⟩, 993),
  (⟨10,84,1,9⟩, 601), (⟨10,84,1,9⟩, 782), (⟨10,84,1,9⟩, 319), (⟨10,84,1,9⟩, 126),
  (⟨10,84,1,9⟩, 83), (⟨10,84,1,9⟩, 875), (⟨10,84,1,9⟩, 882), (⟨10,84,1,9⟩, 451),
  (⟨10,84,1,9⟩, 571), (⟨10,84,1,9⟩, 98), (⟨10,84,1,9⟩, 860)
]

/-- Its exact affine map: parameter `K + M * j`, head `c + A * j`, 1522 steps. -/
def threeState : State :=
  ⟨30167585284344329993814376450494599709083712098272303807393729413169960144186699208716081493126163634578580660112641593366774417222308899020523861857160847466694086715306401391129266505172008415521702527907598851880605904394959804110628696018865756525400231993485333977188293495509328236465834702123357360490379764425893393397967945678274388060058469368807021636211046455364610469280731578055472411192896909372862874210049357945334802482276006032850555756, 35916454001084455677570650071327598585368592261458768715853617177385946982976841936544850827863008523932826016558528017816877618116065238788271143852036813668239315440976995598834485976661466057253562556764301956558187989263305054745992826254658519700137013812993476951561471153521797484335216342922834610497489111262881635771009802990596867353924804744882896448893730096171001064501927253676554190848179254636061756293564602919307996696252122325554561024, 2263157635759624816484412373021320303926656796152171031168292456124777878320270009654074552701307860654770705070674589430088058885660658288256982850, 2694434982310195004637270196961644323167904920993516762068144581312536971444714324595769457762425433344934285244290316744698371119027189930782597683, 1522⟩

theorem three_inside : ∀ x ∈ threeWord, x.1 ∈ returns := by decide +kernel

theorem three_state : compose ⟨0, 1, 176, 2187, 12⟩ threeWord = some threeState := by decide +kernel

theorem three_positive : 0 < threeState.c := by decide +kernel

theorem three_word_base : 2 ^ 1029 * (27 * threeState.c - 7) ≤ 82 + 576 * (5 + 64 * threeState.K) := by
  decide +kernel

theorem three_word_stride : 2 ^ 1029 * (27 * threeState.A) ≤ 36864 * threeState.M := by decide +kernel

/-- Explicit progression: both original points reach affordable heads at every lift. -/
theorem three_explicit (j : ℕ) :
    Reached (2 ^ 1029) (82 + 576 * (5 + 64 * (threeState.K + threeState.M * j)))
        (82 + 576 * (5 + 64 * (threeState.K + threeState.M * j))) ∧
      Reached (2 ^ 1029) (82 + 576 * (5 + 64 * (threeState.K + threeState.M * j)))
        (9 * (82 + 576 * (5 + 64 * (threeState.K + threeState.M * j))) - 1) :=
  three_reached threeWord three_inside three_state three_positive three_word_base three_word_stride j

/-- Rejecting control: the same word with the head raised by one is not its affine map. -/
theorem three_changed_endpoint_fails :
    compose ⟨0, 1, 176, 2187, 12⟩ threeWord ≠ some
      ⟨30167585284344329993814376450494599709083712098272303807393729413169960144186699208716081493126163634578580660112641593366774417222308899020523861857160847466694086715306401391129266505172008415521702527907598851880605904394959804110628696018865756525400231993485333977188293495509328236465834702123357360490379764425893393397967945678274388060058469368807021636211046455364610469280731578055472411192896909372862874210049357945334802482276006032850555756, 35916454001084455677570650071327598585368592261458768715853617177385946982976841936544850827863008523932826016558528017816877618116065238788271143852036813668239315440976995598834485976661466057253562556764301956558187989263305054745992826254658519700137013812993476951561471153521797484335216342922834610497489111262881635771009802990596867353924804744882896448893730096171001064501927253676554190848179254636061756293564602919307996696252122325554561024, 2263157635759624816484412373021320303926656796152171031168292456124777878320270009654074552701307860654770705070674589430088058885660658288256982851, 2694434982310195004637270196961644323167904920993516762068144581312536971444714324595769457762425433344934285244290316744698371119027189930782597683, 1522⟩ := by
  decide +kernel

/-- Rejecting control: the first 150 blocks fail the stride inequality. -/
theorem three_150_blocks_fail :
    ∃ s, compose ⟨0, 1, 176, 2187, 12⟩ (threeWord.take 150) = some s ∧
      ¬(2 ^ 1029 * (27 * s.A) ≤ 36864 * s.M) :=
  ⟨⟨3375869371056670854650804653061834653058441187791018688543111849731232702242113570991930663090069556871310268565328403381105132644733631936768387676804737508724137923377743670616173210230281500155849375079630552440210287105949538798783344054890370988286798979093568650339206418756130481180351621757980580379143638707644605908931447890300243285684133846776571710452819908496294015441111100553852472746363487107883572875960962322227131908012673498092396, 35074662110434038747627587960280857993524015880330828824075798024790963850563322203657080886584969261653150406795437517399294548941469959754171038918004700847889956485329097264486802711583462946536682184340138629451355458264946342525383619389314960644665052551751442335509249173361130355796109709885580674313954210217657847432626760733004753275317192133674703563372783297041993227052663333668509952000175053355529058880434182538386715523683713208549376, 28814914565345343553988954090874810722036356155413393080792793665639106389130081490067587828152959315746298031234130663285904061458971855790714528, 299381664701132778293030021884627147018656102332612973563127175701392996827190480510641050862491714816103809471587812971633152346558576658975844187, 1512⟩,
    by decide +kernel⟩

#print axioms compose_sound
#print axioms heads_affordable
#print axioms word_reached
#print axioms three_reached
#print axioms sparse_reached
#print axioms sparse_state
#print axioms sparse_explicit
#print axioms three_state
#print axioms three_explicit
#print axioms sparse_changed_endpoint_fails
#print axioms sparse_doubled_fee_fails
#print axioms sparse_two_blocks_fail
#print axioms three_changed_endpoint_fails
#print axioms three_150_blocks_fail

end CollatzConjecture.HeightOneJointWordPrice
