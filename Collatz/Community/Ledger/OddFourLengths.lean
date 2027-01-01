import Collatz.Community.Ledger.OddNextLabel

/-!
# A seven-state descent on the four run lengths `12`, `112`, `1112`, `11112`

Exponent words as in `OddBlockDescent.Graph`: `RunsWord u x y` is an exact odd trajectory from `x`
to `y` with halving counts `u`. Put `A = 12`, `B = 112`, `C = 1112`, `D = 11112`.

This module formalizes anton's paper theorem n-8f904d49ae: if the odd itinerary of `m` is a
finite string of `A` blocks followed by an infinite concatenation of the words

  `B A^j` (`j ≥ 1`), `C A`, `D A`, `C B A`, `D B A`

in any order, then some `0 < z < m` never reaches `1` and is bounded exactly when `m` is. There is
no congruence condition on `m`.

The companion at the start of a word depends on its first piece: `P(x) = (61x - 11)/64` before
`B`, `(183x - 89)/256` before `C A`, `(61x - 35)/64` before `D A` and `D B A`,
`(1647x - 161)/2048` before `C B A`. Inside a word the companion passes through
`R(x) = (61x - 31)/48` (each `A` of `B A^j`) or `T(x) = (61x - 79)/96` (the last `A` of the other
words), and the last `A` leaves for the state of the next word. Only the states at word starts
enter the propagation, and their denominators are powers of two, so the integrality at every cut
comes from the word that starts there (`cut`). Words are coded by numbers: `0, 1, 2, 3` for
`C A, D A, C B A, D B A` and `j + 4` for `B A^(j+1)` (`word`).

An initial string `A^n` is handled by `entry`: the start is the companion itself if `n = 0`,
`(61m - 47)/64` or `(61m - 47)/128` (one output letter after `T(m)`) if `n = 1`, and
`(61m - 15)/64` (one output letter after `R(m)`) if `n ≥ 2`.

Main results: `descent`, `must_exit_divergent`, `must_exit_cycle`.
-/

namespace CollatzConjecture.OddFourLengths

open CollatzConjecture.OddBlockDescent.Graph
open CollatzConjecture.OddCompanionGraph (F phi Edge check_iff good_nil good_cons good_append
  good_of_list)
open CollatzConjecture.OddTranslation (off_cons off_nil)
open CollatzConjecture.OddRunCompanions (exit_divergent exit_cycle)
open CollatzConjecture.OddNextLabel (reach_next)

variable {x y z w m : ℕ}

/-! ## Splitting a run -/

theorem stop (u : List ℕ) : ∀ {x y : ℕ}, RunsWord u x y → y % 2 = 1 := by
  induction u with
  | nil => intro x y h; exact h.2
  | cons e u ih =>
    intro x y h
    obtain ⟨-, -, t, -, r⟩ := h
    exact ih r

theorem split {v : List ℕ} (u : List ℕ) : ∀ {x y : ℕ}, RunsWord (u ++ v) x y →
    ∃ t, RunsWord u x t ∧ RunsWord v t y := by
  induction u with
  | nil => intro x y h; exact ⟨x, ⟨rfl, h.start⟩, h⟩
  | cons e u ih =>
    intro x y h
    obtain ⟨he, hx, t, ht, r⟩ := h
    obtain ⟨s, h1, h2⟩ := ih r
    exact ⟨s, ⟨he, hx, t, ht, h1⟩, h2⟩

/-! ## Words -/

/-- `A^n` with `A = 12`. -/
def As : ℕ → List ℕ
  | 0 => []
  | n + 1 => 1 :: 2 :: As n

/-- `(21)^n`, the output of `A^n` from the state `R`. -/
def Bs : ℕ → List ℕ
  | 0 => []
  | n + 1 => 2 :: 1 :: Bs n

theorem As_comm (n : ℕ) : As n ++ [1, 2] = [1, 2] ++ As n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show 1 :: 2 :: (As n ++ [1, 2]) = [1, 2] ++ (1 :: 2 :: As n)
    rw [ih]
    rfl

/-- A word without its last `A`. -/
def pre : ℕ → List ℕ
  | 0 => [1, 1, 1, 2]
  | 1 => [1, 1, 1, 1, 2]
  | 2 => [1, 1, 1, 2, 1, 1, 2]
  | 3 => [1, 1, 1, 1, 2, 1, 1, 2]
  | j + 4 => [1, 1, 2] ++ As j

/-- The words `C A`, `D A`, `C B A`, `D B A` (codes `0` to `3`) and `B A^(j+1)` (code `j + 4`). -/
def word (k : ℕ) : List ℕ := pre k ++ [1, 2]

theorem wordP (j : ℕ) : word (j + 4) = [1, 1, 2, 1, 2] ++ As j := by
  show ([1, 1, 2] ++ As j) ++ [1, 2] = [1, 1, 2, 1, 2] ++ As j
  rw [List.append_assoc, As_comm]
  rfl

/-! ## States -/

/-- Before `B A^j`. -/
def SP : State := ⟨61, 0, 11, 64, by decide, by decide⟩
/-- Before `C A`. -/
def SC : State := ⟨183, 0, 89, 256, by decide, by decide⟩
/-- Before `D A` and `D B A`. -/
def SD : State := ⟨61, 0, 35, 64, by decide, by decide⟩
/-- Before `C B A`. -/
def SE : State := ⟨1647, 0, 161, 2048, by decide, by decide⟩
/-- Before each `A` of `B A^j`. -/
def SR : State := ⟨61, 0, 31, 48, by decide, by decide⟩
/-- Before the last `A` of the other words. -/
def ST : State := ⟨61, 0, 79, 96, by decide, by decide⟩
/-- One output letter after `R`. -/
def S1 : State := ⟨61, 0, 15, 64, by decide, by decide⟩
/-- One output letter `1` after `T`. -/
def S2 : State := ⟨61, 0, 47, 64, by decide, by decide⟩
/-- One output letter `2` after `T`. -/
def S3 : State := ⟨61, 0, 47, 128, by decide, by decide⟩

/-- The state at the start of a word. -/
def sta : ℕ → State
  | 0 => SC
  | 1 => SD
  | 2 => SE
  | 3 => SD
  | _ + 4 => SP

/-- The state before the last `A` of a word. -/
def mid : ℕ → State
  | 0 => ST
  | 1 => ST
  | 2 => ST
  | 3 => ST
  | _ + 4 => SR

/-! ## Outputs -/

def opre : ℕ → List ℕ
  | 0 => [1, 1]
  | 1 => [1, 2, 1, 1]
  | 2 => [1, 1, 1]
  | 3 => [1, 1, 1, 3, 1, 1, 1]
  | j + 4 => [1, 1] ++ Bs j

/-- The output of the last `A` from `R`, by the next word. -/
def oR : ℕ → List ℕ
  | 0 => [1, 1, 1, 4]
  | 1 => [1, 1, 3]
  | 2 => [1, 1, 1, 3, 1, 3]
  | 3 => [1, 1, 3]
  | _ + 4 => [1, 3, 1]

/-- The output of the last `A` from `T`, by the next word. -/
def oT : ℕ → List ℕ
  | 0 => [1, 1, 2, 2]
  | 1 => [1, 2, 1]
  | 2 => [1, 1, 2, 1, 1, 3]
  | 3 => [1, 2, 1]
  | _ + 4 => [2, 1, 1]

def out (k k' : ℕ) : List ℕ :=
  match k with
  | 0 => oT k'
  | 1 => oT k'
  | 2 => oT k'
  | 3 => oT k'
  | _ + 4 => oR k'

/-! ## The affine edges -/

theorem eP : Edge SP SR [1, 1, 2] [1, 1] := by
  intro q
  simp only [phi, F, SP, SR, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eC : Edge SC ST [1, 1, 1, 2] [1, 1] := by
  intro q
  simp only [phi, F, SC, ST, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eD : Edge SD ST [1, 1, 1, 1, 2] [1, 2, 1, 1] := by
  intro q
  simp only [phi, F, SD, ST, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eE : Edge SE ST [1, 1, 1, 2, 1, 1, 2] [1, 1, 1] := by
  intro q
  simp only [phi, F, SE, ST, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eF : Edge SD ST [1, 1, 1, 1, 2, 1, 1, 2] [1, 1, 1, 3, 1, 1, 1] := by
  intro q
  simp only [phi, F, SD, ST, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eRR : Edge SR SR [1, 2] [2, 1] := by
  intro q
  simp only [phi, F, SR, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eRC : Edge SR SC [1, 2] [1, 1, 1, 4] := by
  intro q
  simp only [phi, F, SR, SC, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eRD : Edge SR SD [1, 2] [1, 1, 3] := by
  intro q
  simp only [phi, F, SR, SD, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eRE : Edge SR SE [1, 2] [1, 1, 1, 3, 1, 3] := by
  intro q
  simp only [phi, F, SR, SE, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eRP : Edge SR SP [1, 2] [1, 3, 1] := by
  intro q
  simp only [phi, F, SR, SP, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eTC : Edge ST SC [1, 2] [1, 1, 2, 2] := by
  intro q
  simp only [phi, F, ST, SC, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eTD : Edge ST SD [1, 2] [1, 2, 1] := by
  intro q
  simp only [phi, F, ST, SD, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eTE : Edge ST SE [1, 2] [1, 1, 2, 1, 1, 3] := by
  intro q
  simp only [phi, F, ST, SE, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eTP : Edge ST SP [1, 2] [2, 1, 1] := by
  intro q
  simp only [phi, F, ST, SP, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e1R : Edge S1 SR [1, 2] [1] := by
  intro q
  simp only [phi, F, S1, SR, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e2C : Edge S2 SC [1, 2] [1, 2, 2] := by
  intro q
  simp only [phi, F, S2, SC, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e2D : Edge S2 SD [1, 2] [2, 1] := by
  intro q
  simp only [phi, F, S2, SD, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e2E : Edge S2 SE [1, 2] [1, 2, 1, 1, 3] := by
  intro q
  simp only [phi, F, S2, SE, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e3P : Edge S3 SP [1, 2] [1, 1] := by
  intro q
  simp only [phi, F, S3, SP, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

/-! ## Composite edges -/

theorem loopR : ∀ n, Edge SR SR (As n) (Bs n)
  | 0 => Edge.nil SR
  | n + 1 => eRR.trans (loopR n)

theorem eR : ∀ k', Edge SR (sta k') [1, 2] (oR k')
  | 0 => eRC
  | 1 => eRD
  | 2 => eRE
  | 3 => eRD
  | _ + 4 => eRP

theorem eT : ∀ k', Edge ST (sta k') [1, 2] (oT k')
  | 0 => eTC
  | 1 => eTD
  | 2 => eTE
  | 3 => eTD
  | _ + 4 => eTP

theorem edge_in : ∀ k, Edge (sta k) (mid k) (pre k) (opre k)
  | 0 => eC
  | 1 => eD
  | 2 => eE
  | 3 => eF
  | j + 4 => eP.trans (loopR j)

theorem edge_out : ∀ k k', Edge (mid k) (sta k') [1, 2] (out k k')
  | 0, k' => eT k'
  | 1, k' => eT k'
  | 2, k' => eT k'
  | 3, k' => eT k'
  | _ + 4, k' => eR k'

theorem edge (k k' : ℕ) : Edge (sta k) (sta k') (word k) (opre k ++ out k k') :=
  (edge_in k).trans (edge_out k k')

/-! ## Good and nonempty outputs -/

theorem good_Bs : ∀ n, Good (Bs n)
  | 0 => good_nil
  | n + 1 => good_cons (by decide) (good_cons (by decide) (good_Bs n))

theorem good_opre : ∀ k, Good (opre k)
  | 0 => good_of_list _ (by decide)
  | 1 => good_of_list _ (by decide)
  | 2 => good_of_list _ (by decide)
  | 3 => good_of_list _ (by decide)
  | j + 4 => good_append (good_of_list _ (by decide)) (good_Bs j)

theorem good_oR : ∀ k', Good (oR k')
  | 0 => good_of_list _ (by decide)
  | 1 => good_of_list _ (by decide)
  | 2 => good_of_list _ (by decide)
  | 3 => good_of_list _ (by decide)
  | _ + 4 => good_of_list [1, 3, 1] (by decide)

theorem good_oT : ∀ k', Good (oT k')
  | 0 => good_of_list _ (by decide)
  | 1 => good_of_list _ (by decide)
  | 2 => good_of_list _ (by decide)
  | 3 => good_of_list _ (by decide)
  | _ + 4 => good_of_list [2, 1, 1] (by decide)

theorem good_out : ∀ k k', Good (out k k')
  | 0, k' => good_oT k'
  | 1, k' => good_oT k'
  | 2, k' => good_oT k'
  | 3, k' => good_oT k'
  | _ + 4, k' => good_oR k'

theorem opre_cons : ∀ k, ∃ r, opre k = 1 :: r
  | 0 => ⟨_, rfl⟩
  | 1 => ⟨_, rfl⟩
  | 2 => ⟨_, rfl⟩
  | 3 => ⟨_, rfl⟩
  | _ + 4 => ⟨_, rfl⟩

theorem pair (h : RunsWord (word k) x y) (k' : ℕ) : Pair (sta k) (sta k') x y := by
  obtain ⟨r, hr⟩ := opre_cons k
  refine ⟨word k, opre k ++ out k k', by simp [word], by rw [hr]; simp, h,
    good_append (good_opre k) (good_out k k'), check_iff.mpr (edge k k')⟩

/-! ## The companion at a word start -/

/-- The companion value at the start of the word coded `k`. -/
def val (k x : ℕ) : ℕ := ((sta k).a * x - (sta k).c) / (sta k).d

theorem small : ∀ k, Small 2048 (sta k)
  | 0 => by show _ ∧ _ ∧ _ ∧ _; decide
  | 1 => by show _ ∧ _ ∧ _ ∧ _; decide
  | 2 => by show _ ∧ _ ∧ _ ∧ _; decide
  | 3 => by show _ ∧ _ ∧ _ ∧ _; decide
  | _ + 4 => by show Small 2048 SP; show _ ∧ _ ∧ _ ∧ _; decide

/-- At the start `x` of a word the companion is an odd integer with `4 < val k x < x`. -/
theorem cutC (h : RunsWord (word 0) x y) :
    Rel (sta 0) x (val 0 x) ∧ val 0 x % 2 = 1 ∧ 4 < val 0 x ∧ val 0 x < x := by
  have r : RunsWord [1, 1, 1, 2, 1, 2] x y := h
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hx : x % 512 = 111 := by omega
  clear e o r h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 256 * ((183 * x - 89) / 256) + 89 = 183 * x + 0
    omega
  · show (183 * x - 89) / 256 % 2 = 1
    omega
  · show 4 < (183 * x - 89) / 256
    omega
  · show (183 * x - 89) / 256 < x
    omega

theorem cutD (h : RunsWord (word 1) x y) :
    Rel (sta 1) x (val 1 x) ∧ val 1 x % 2 = 1 ∧ 4 < val 1 x ∧ val 1 x < x := by
  have r : RunsWord [1, 1, 1, 1, 2, 1, 2] x y := h
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hx : x % 1024 = 415 := by omega
  clear e o r h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 64 * ((61 * x - 35) / 64) + 35 = 61 * x + 0
    omega
  · show (61 * x - 35) / 64 % 2 = 1
    omega
  · show 4 < (61 * x - 35) / 64
    omega
  · show (61 * x - 35) / 64 < x
    omega

theorem cutE (h : RunsWord (word 2) x y) :
    Rel (sta 2) x (val 2 x) ∧ val 2 x % 2 = 1 ∧ 4 < val 2 x ∧ val 2 x < x := by
  have r : RunsWord [1, 1, 1, 2, 1, 1, 2, 1, 2] x y := h
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hx : x % 8192 = 6639 := by omega
  clear e o r h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 2048 * ((1647 * x - 161) / 2048) + 161 = 1647 * x + 0
    omega
  · show (1647 * x - 161) / 2048 % 2 = 1
    omega
  · show 4 < (1647 * x - 161) / 2048
    omega
  · show (1647 * x - 161) / 2048 < x
    omega

theorem cutF (h : RunsWord (word 3) x y) :
    Rel (sta 3) x (val 3 x) ∧ val 3 x % 2 = 1 ∧ 4 < val 3 x ∧ val 3 x < x := by
  have r : RunsWord [1, 1, 1, 1, 2, 1, 1, 2, 1, 2] x y := h
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hx : x % 16384 = 9887 := by omega
  clear e o r h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 64 * ((61 * x - 35) / 64) + 35 = 61 * x + 0
    omega
  · show (61 * x - 35) / 64 % 2 = 1
    omega
  · show 4 < (61 * x - 35) / 64
    omega
  · show (61 * x - 35) / 64 < x
    omega

theorem cutP (j : ℕ) (h : RunsWord (word (j + 4)) x y) :
    Rel (sta (j + 4)) x (val (j + 4) x) ∧ val (j + 4) x % 2 = 1 ∧ 4 < val (j + 4) x ∧ val (j + 4) x < x := by
  rw [wordP] at h
  obtain ⟨t, r, -⟩ := split _ h
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hx : x % 256 = 167 := by omega
  clear e o r h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 64 * ((61 * x - 11) / 64) + 11 = 61 * x + 0
    omega
  · show (61 * x - 11) / 64 % 2 = 1
    omega
  · show 4 < (61 * x - 11) / 64
    omega
  · show (61 * x - 11) / 64 < x
    omega

theorem cut (k : ℕ) (h : RunsWord (word k) x y) :
    Rel (sta k) x (val k x) ∧ val k x % 2 = 1 ∧ 4 < val k x ∧ val k x < x := by
  match k, h with
  | 0, h => exact cutC h
  | 1, h => exact cutD h
  | 2, h => exact cutE h
  | 3, h => exact cutF h
  | j + 4, h => exact cutP j h

/-! ## The descent -/

/-- One word `C A`, `D A`, `C B A`, `D B A` or `B A^j` (`j ≥ 1`). -/
def Hop (x y : ℕ) : Prop := ∃ k, RunsWord (word k) x y

/-- A finite string `A^n`, then an infinite concatenation of words. -/
def Walk (m : ℕ) : Prop :=
  ∃ n w, RunsWord (As n) m w ∧ ∃ X : ℕ → ℕ, X 0 = w ∧ ∀ i, Hop (X i) (X (i + 1))

theorem reach_start (n : ℕ) (h : RunsWord (As n) m w) : OddBlockDescent.Reaches m w := by
  match n, h with
  | 0, h => exact ⟨0, h.1⟩
  | n + 1, h => exact (h.moves (List.cons_ne_nil _ _)).reaches

/-- One `A` before the first word: one output letter after `T(m)`. -/
theorem entryC (hA : RunsWord [1, 2] m w) (h : RunsWord (word 0) w y)
    (c1 : Rel (sta 0) w (val 0 w)) (c2 : val 0 w % 2 = 1) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val 0 w) := by
  have e8 : 8 * w = 9 * m + 5 := by
    have e := hA.eqn
    simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
      List.sum_nil] at e
    norm_num at e
    omega
  have h' : RunsWord ([1, 1, 1] ++ [2, 1, 2]) w y := h
  obtain ⟨t, r, -⟩ := split _ h'
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 128 = 27 := by omega
  clear e o r h' e8
  have q : Rel S2 m ((61 * m - 47) / 64) := by
    show 64 * ((61 * m - 47) / 64) + 47 = 61 * m + 0
    omega
  have p : Pair S2 (sta 0) m w :=
    ⟨[1, 2], [1, 2, 2], by simp, by simp, hA, good_of_list _ (by decide), check_iff.mpr e2C⟩
  exact ⟨(61 * m - 47) / 64, by omega, by omega, reach_next q p c1 c2⟩

theorem entryD (hA : RunsWord [1, 2] m w) (h : RunsWord (word 1) w y)
    (c1 : Rel (sta 1) w (val 1 w)) (c2 : val 1 w % 2 = 1) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val 1 w) := by
  have e8 : 8 * w = 9 * m + 5 := by
    have e := hA.eqn
    simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
      List.sum_nil] at e
    norm_num at e
    omega
  have h' : RunsWord ([1, 1, 1] ++ [1, 2, 1, 2]) w y := h
  obtain ⟨t, r, -⟩ := split _ h'
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 128 = 27 := by omega
  clear e o r h' e8
  have q : Rel S2 m ((61 * m - 47) / 64) := by
    show 64 * ((61 * m - 47) / 64) + 47 = 61 * m + 0
    omega
  have p : Pair S2 (sta 1) m w :=
    ⟨[1, 2], [2, 1], by simp, by simp, hA, good_of_list _ (by decide), check_iff.mpr e2D⟩
  exact ⟨(61 * m - 47) / 64, by omega, by omega, reach_next q p c1 c2⟩

theorem entryE (hA : RunsWord [1, 2] m w) (h : RunsWord (word 2) w y)
    (c1 : Rel (sta 2) w (val 2 w)) (c2 : val 2 w % 2 = 1) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val 2 w) := by
  have e8 : 8 * w = 9 * m + 5 := by
    have e := hA.eqn
    simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
      List.sum_nil] at e
    norm_num at e
    omega
  have h' : RunsWord ([1, 1, 1] ++ [2, 1, 1, 2, 1, 2]) w y := h
  obtain ⟨t, r, -⟩ := split _ h'
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 128 = 27 := by omega
  clear e o r h' e8
  have q : Rel S2 m ((61 * m - 47) / 64) := by
    show 64 * ((61 * m - 47) / 64) + 47 = 61 * m + 0
    omega
  have p : Pair S2 (sta 2) m w :=
    ⟨[1, 2], [1, 2, 1, 1, 3], by simp, by simp, hA, good_of_list _ (by decide), check_iff.mpr e2E⟩
  exact ⟨(61 * m - 47) / 64, by omega, by omega, reach_next q p c1 c2⟩

theorem entryF (hA : RunsWord [1, 2] m w) (h : RunsWord (word 3) w y)
    (c1 : Rel (sta 3) w (val 3 w)) (c2 : val 3 w % 2 = 1) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val 3 w) := by
  have e8 : 8 * w = 9 * m + 5 := by
    have e := hA.eqn
    simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
      List.sum_nil] at e
    norm_num at e
    omega
  have h' : RunsWord ([1, 1, 1] ++ [1, 2, 1, 1, 2, 1, 2]) w y := h
  obtain ⟨t, r, -⟩ := split _ h'
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 128 = 27 := by omega
  clear e o r h' e8
  have q : Rel S2 m ((61 * m - 47) / 64) := by
    show 64 * ((61 * m - 47) / 64) + 47 = 61 * m + 0
    omega
  have p : Pair S2 (sta 3) m w :=
    ⟨[1, 2], [2, 1], by simp, by simp, hA, good_of_list _ (by decide), check_iff.mpr e2D⟩
  exact ⟨(61 * m - 47) / 64, by omega, by omega, reach_next q p c1 c2⟩

theorem entryP (j : ℕ) (hA : RunsWord [1, 2] m w) (h : RunsWord (word (j + 4)) w y)
    (c1 : Rel (sta (j + 4)) w (val (j + 4) w)) (c2 : val (j + 4) w % 2 = 1) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val (j + 4) w) := by
  have e8 : 8 * w = 9 * m + 5 := by
    have e := hA.eqn
    simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
      List.sum_nil] at e
    norm_num at e
    omega
  rw [wordP] at h
  have h' : RunsWord ([1, 1, 2] ++ (1 :: 2 :: As j)) w y := h
  obtain ⟨t, r, -⟩ := split _ h'
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 256 = 91 := by omega
  clear e o r h' e8
  have q : Rel S3 m ((61 * m - 47) / 128) := by
    show 128 * ((61 * m - 47) / 128) + 47 = 61 * m + 0
    omega
  have p : Pair S3 (sta (j + 4)) m w :=
    ⟨[1, 2], [1, 1], by simp, by simp, hA, good_of_list _ (by decide), check_iff.mpr e3P⟩
  exact ⟨(61 * m - 47) / 128, by omega, by omega, reach_next q p c1 c2⟩

/-- Two or more `A` before the first word: one output letter after `R(m)`. -/
theorem entryR (n k : ℕ) (hA : RunsWord (As (n + 2)) m w)
    (c1 : Rel (sta k) w (val k w)) (c2 : val k w % 2 = 1) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val k w) := by
  have h' : RunsWord ([1, 2, 1, 2] ++ As n) m w := hA
  obtain ⟨t, r, -⟩ := split _ h'
  have e := r.eqn
  have o := stop _ r
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  have hm : m % 128 = 123 := by omega
  clear e o r h'
  have q : Rel S1 m ((61 * m - 15) / 64) := by
    show 64 * ((61 * m - 15) / 64) + 15 = 61 * m + 0
    omega
  have ed : Edge S1 (sta k) (As (n + 2)) ([1] ++ (Bs n ++ oR k)) := by
    have g := e1R.trans ((loopR n).trans (eR k))
    rw [As_comm] at g
    exact g
  have p : Pair S1 (sta k) m w :=
    ⟨As (n + 2), [1] ++ (Bs n ++ oR k), List.cons_ne_nil _ _, List.cons_ne_nil _ _, hA,
      good_append (good_of_list _ (by decide)) (good_append (good_Bs n) (good_oR k)),
      check_iff.mpr ed⟩
  exact ⟨(61 * m - 15) / 64, by omega, by omega, reach_next q p c1 c2⟩

/-- The smaller start, for each length of the initial string of `A`. -/
theorem entry (n k : ℕ) (hA : RunsWord (As n) m w) (h : RunsWord (word k) w y) :
    ∃ z, 0 < z ∧ z < m ∧ OddBlockDescent.Reaches z (val k w) := by
  have c := cut k h
  match n, hA with
  | 0, hA =>
    obtain ⟨e, -⟩ := hA
    obtain ⟨-, -, c3, c4⟩ := c
    exact ⟨val k w, by omega, by omega, ⟨0, rfl⟩⟩
  | 1, hA =>
    match k, h, c with
    | 0, h, c => exact entryC hA h c.1 c.2.1
    | 1, h, c => exact entryD hA h c.1 c.2.1
    | 2, h, c => exact entryE hA h c.1 c.2.1
    | 3, h, c => exact entryF hA h c.1 c.2.1
    | j + 4, h, c => exact entryP j hA h c.1 c.2.1
  | n + 2, hA => exact entryR n k hA c.1 c.2.1

theorem descent (g : Walk m) : Descent m := by
  obtain ⟨n, w, hA, X, h0, hX⟩ := g
  have hX' : ∀ i, ∃ k, RunsWord (word k) (X i) (X (i + 1)) := hX
  choose k hk using hX'
  subst h0
  obtain ⟨z, z0, zm, rz⟩ := entry n (k 0) hA (hk 0)
  refine ⟨z, z0, zm, ?_⟩
  exact propagate (X := X) (Y := fun i => val (k i) (X i)) (s := fun i => sta (k i)) (K := 2048)
    (reach_start n hA) rz (fun i => small (k i)) (fun i => (cut (k i) (hk i)).1)
    (fun i => (cut (k i) (hk i)).2.1) (fun i => (cut (k i) (hk i)).2.2.1)
    (fun i => pair (hk i) (k (i + 1)))

theorem must_exit_divergent (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ Walk m :=
  fun g => bad (exit_divergent (descent g) below)

theorem must_exit_cycle
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ Walk m :=
  fun g => exit_cycle (descent g) below b

#print axioms split
#print axioms edge
#print axioms pair
#print axioms cut
#print axioms entry
#print axioms descent
#print axioms must_exit_divergent
#print axioms must_exit_cycle

end CollatzConjecture.OddFourLengths
