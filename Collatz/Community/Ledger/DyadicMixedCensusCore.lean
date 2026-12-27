import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.DeepSliceSignedShort

/-! Orbit census core for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7, one-merge model of n-64042fbed8).

`Checkpoint y` collects the integers which a long merge line through the mixed
point would have to meet in the forward orbit of its target: the seven padded
integers of `DyadicMergeThresholdEight.bank`, and every signed checkpoint
`2 ^ (h - 5) * 504291 - v`, where `v` is the magnitude of a signed inverse path
from `-1` with `h ≥ 5` doublings.  `Safe y` says that no iterate of `y` under
the shortcut map is a checkpoint.

`go cut` follows an orbit until it drops below `cut`, carrying the octave scale
`p` (`p * 2^18 ≤ y < p * 2^19`, or `p = 0` below `2^18`), so that the only
possible checkpoint interval is found with one comparison; it accepts a landing
value other than `56028`.  With `cut = n` it is a stopping-time sieve: every
`n < 2^16` other than the checkpoint `56028` is safe.  With `cut = 2^16` it
checks a target from its tenth iterate `1180979 + 14348907 * j` on. -/

namespace CollatzConjecture.DyadicMixedCensus

open CollatzConjecture.DeepSliceSignedShort (Reach reach_bounds reach_length endpointTest
  endpointTest_of_reach)

/-- The shortcut map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The seven integral checkpoints reached by padding the three short signed prefixes. -/
def bank : List ℕ := [56028, 168081, 168085, 168086, 504259, 504267, 504269]

/-- Every integer checkpoint of a long line at the mixed point `(-1, 504259/32)`. -/
def Checkpoint (y : ℕ) : Prop :=
  y ∈ bank ∨ ∃ k s, Reach k s ∧ 5 ≤ s.doubles ∧ y + s.value = 504291 * 2 ^ (s.doubles - 5)

/-- No iterate of `y` is a checkpoint. -/
def Safe (y : ℕ) : Prop := ∀ i, ¬ Checkpoint (T^[i] y)

private theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  have h2 : Nat.ble a b = true := Nat.ble_eq_true_of_le (by omega)
  rw [h] at h2
  exact Bool.false_ne_true h2

private theorem le_two_pow (j : ℕ) : j ≤ 2 ^ j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hpos : 0 < 2 ^ j := by positivity
    rw [pow_succ]
    omega

/-- Binary logarithm by repeated halving; exact on powers of two. -/
def lg : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, p => bif Nat.ble p 1 then 0 else lg f (p / 2) + 1

theorem lg_two_pow (k : ℕ) : ∀ f, k ≤ f → lg f (2 ^ k) = k := by
  induction k with
  | zero =>
    intro f _
    cases f with
    | zero => rfl
    | succ f => rfl
  | succ k ih =>
    intro f hf
    cases f with
    | zero => omega
    | succ f =>
      have h1 : 0 < 2 ^ k := by positivity
      have h2 : Nat.ble (2 ^ (k + 1)) 1 = false := by
        cases hx : Nat.ble (2 ^ (k + 1)) 1 with
        | false => rfl
        | true =>
          have := Nat.le_of_ble_eq_true hx
          rw [pow_succ] at this
          omega
      have h3 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
      rw [lg, h2]
      show lg f (2 ^ (k + 1) / 2) + 1 = k + 1
      rw [h3, ih f (by omega)]

def small (y : ℕ) : Bool :=
  Nat.beq y 56028 || Nat.beq y 168081 || Nat.beq y 168085 || Nat.beq y 168086

/-- The exact test on a candidate `504259 * p ≤ y < 504291 * p`. -/
def deep (y p : ℕ) : Bool :=
  (Nat.beq p 1 && (Nat.beq y 504259 || Nat.beq y 504267 || Nat.beq y 504269)) ||
    endpointTest (4 * (lg p p + 5)) (504291 * p - y) (lg p p + 5)

def slow (y p : ℕ) : Bool :=
  bif Nat.beq p 0 then (Nat.ble 56028 y && small y)
  else (Nat.ble (y + 1) (504291 * p) && deep y p)

/-- The octave scale after an odd step. -/
def next (y p : ℕ) : ℕ :=
  bif Nat.ble (p * 524288) y then
    (bif Nat.beq p 0 then (bif Nat.ble 262144 y then 1 else 0) else 2 * p)
  else p

/-- Follow the orbit of `y` until it drops below `cut`, where any value but
`56028` is accepted; `false` on a possible checkpoint or when the fuel ends. -/
def go (cut : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, y, p =>
    bif Nat.ble cut y then
      (!(Nat.ble (504259 * p) y && slow y p) &&
        (bif Nat.beq (y % 2) 0 then go cut f (y / 2) (p / 2)
         else go cut f ((3 * y + 1) / 2) (next ((3 * y + 1) / 2) p)))
    else !(Nat.beq y 56028)

/-- The scale invariant carried by `go`. -/
def Inv (y p : ℕ) : Prop :=
  (p = 0 ∧ y < 262144) ∨ ∃ k, p = 2 ^ k ∧ p * 262144 ≤ y ∧ y < p * 524288

theorem inv_even {y p : ℕ} (h : Inv y p) : Inv (y / 2) (p / 2) := by
  rcases h with ⟨hp, hy⟩ | ⟨k, hp, hlo, hhi⟩
  · subst hp
    exact Or.inl ⟨rfl, by omega⟩
  · cases k with
    | zero =>
      rw [pow_zero] at hp
      subst hp
      exact Or.inl ⟨rfl, by omega⟩
    | succ k =>
      obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ k := ⟨_, rfl⟩
      rw [pow_succ, ← hq] at hp
      have hq2 : p / 2 = q := by omega
      rw [hq2]
      obtain ⟨A, hA⟩ : ∃ A, A = q * 262144 := ⟨_, rfl⟩
      have e1 : p * 262144 = 2 * A := by
        rw [hA, hp]
        ring
      have e2 : p * 524288 = 4 * A := by
        rw [hA, hp]
        ring
      have e3 : q * 524288 = 2 * A := by
        rw [hA]
        ring
      rw [e1] at hlo
      rw [e2] at hhi
      refine Or.inr ⟨k, hq, ?_, ?_⟩
      · rw [← hA]
        clear hA e1 e2 e3 hp hq2
        omega
      · rw [e3]
        clear hA e1 e2 e3 hp hq2
        omega

theorem inv_odd {y p : ℕ} (h : Inv y p) :
    Inv ((3 * y + 1) / 2) (next ((3 * y + 1) / 2) p) := by
  unfold next
  rcases h with ⟨hp, hy⟩ | ⟨k, hp, hlo, hhi⟩
  · subst hp
    have h0 : Nat.ble (0 * 524288) ((3 * y + 1) / 2) = true :=
      Nat.ble_eq_true_of_le (by omega)
    rw [h0]
    cases hx : Nat.ble 262144 ((3 * y + 1) / 2) with
    | true =>
      have hge := Nat.le_of_ble_eq_true hx
      show Inv ((3 * y + 1) / 2) 1
      exact Or.inr ⟨0, rfl, by omega, by omega⟩
    | false =>
      have hlt := ble_false hx
      show Inv ((3 * y + 1) / 2) 0
      exact Or.inl ⟨rfl, hlt⟩
  · have hk : 0 < 2 ^ k := by positivity
    cases hx : Nat.ble (p * 524288) ((3 * y + 1) / 2) with
    | true =>
      have hge := Nat.le_of_ble_eq_true hx
      have hp0 : Nat.beq p 0 = false := by
        cases hz : Nat.beq p 0 with
        | false => rfl
        | true =>
          have := Nat.eq_of_beq_eq_true hz
          omega
      rw [hp0]
      show Inv ((3 * y + 1) / 2) (2 * p)
      obtain ⟨q, hq⟩ : ∃ q, q = 2 * p := ⟨_, rfl⟩
      rw [← hq]
      refine Or.inr ⟨k + 1, by rw [hq, pow_succ]; omega, ?_, by omega⟩
      have e1 : q * 262144 = p * 524288 := by
        rw [hq]
        ring
      rw [e1]
      exact hge
    | false =>
      have hlt := ble_false hx
      show Inv ((3 * y + 1) / 2) p
      exact Or.inr ⟨k, hp, by omega, hlt⟩

theorem T_le_two (y : ℕ) (h : y ≤ 2) (i : ℕ) : T^[i] y ≤ 2 := by
  induction i generalizing y with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    have hc : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide

theorem checkpoint_large {y : ℕ} (h : Checkpoint y) : 56028 ≤ y := by
  rcases h with hb | ⟨k, s, hr, h5, hy⟩
  · simp only [bank, List.mem_cons, List.mem_nil_iff, or_false] at hb
    omega
  · obtain ⟨hv, _, _, hw, _⟩ := reach_bounds hr
    obtain ⟨j, hj⟩ : ∃ j, s.doubles = j + 5 := ⟨s.doubles - 5, by omega⟩
    rw [hj] at hw hy
    have hq : 0 < 2 ^ j := by positivity
    have h32 : (2 : ℕ) ^ (j + 5) = 32 * 2 ^ j := by ring
    rw [show j + 5 - 5 = j by omega] at hy
    rw [h32] at hw
    omega

theorem safe_small {y : ℕ} (h : y ≤ 2) : Safe y := by
  intro i hc
  have h56 := checkpoint_large hc
  have h2 := T_le_two y h i
  omega

/-- A genuine checkpoint is always reported, whatever the fuel. -/
theorem hit_complete {y p : ℕ} (hinv : Inv y p) (hc : Checkpoint y) :
    (Nat.ble (504259 * p) y && slow y p) = true := by
  rcases hc with hb | ⟨k, s, hr, h5, hy⟩
  · simp only [bank, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hinv with ⟨hp, hlt⟩ | ⟨j, hp, hlo, hhi⟩
    · subst hp
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | omega
    · have hq : 0 < 2 ^ j := by positivity
      have hp1 : p = 1 := by omega
      subst hp1
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | omega
  · obtain ⟨hv, _, _, hw, _⟩ := reach_bounds hr
    have hlen := reach_length hr
    obtain ⟨j, hj⟩ : ∃ j, s.doubles = j + 5 := ⟨s.doubles - 5, by omega⟩
    rw [hj] at hw hy
    have h32 : (2 : ℕ) ^ (j + 5) = 32 * 2 ^ j := by ring
    rw [show j + 5 - 5 = j by omega] at hy
    rw [h32] at hw
    have hq : 0 < 2 ^ j := by positivity
    have hpq : p = 2 ^ j := by
      rcases hinv with ⟨hp, hlt⟩ | ⟨i, hp, hlo, hhi⟩
      · omega
      · rcases Nat.lt_trichotomy i j with hij | hij | hij
        · have hmono : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
          rw [pow_succ] at hmono
          omega
        · rw [hp, hij]
        · have hmono : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hij
          rw [pow_succ] at hmono
          omega
    have h1 : Nat.ble (504259 * p) y = true := Nat.ble_eq_true_of_le (by omega)
    have h2 : Nat.beq p 0 = false := by
      cases hz : Nat.beq p 0 with
      | false => rfl
      | true =>
        have := Nat.eq_of_beq_eq_true hz
        omega
    have h3 : Nat.ble (y + 1) (504291 * p) = true := Nat.ble_eq_true_of_le (by omega)
    have hlg : lg p p = j := by
      rw [hpq]
      exact lg_two_pow j _ (le_two_pow j)
    have hval : 504291 * p - y = s.value := by omega
    have h4 : endpointTest (4 * (lg p p + 5)) (504291 * p - y) (lg p p + 5) = true := by
      rw [hlg, hval, ← hj]
      exact endpointTest_of_reach hr _ (by omega)
    rw [h1]
    show slow y p = true
    unfold slow
    rw [h2]
    show (Nat.ble (y + 1) (504291 * p) && deep y p) = true
    rw [h3]
    show deep y p = true
    unfold deep
    rw [h4]
    exact Bool.or_true _

theorem go_sound {cut : ℕ} (hsmall : ∀ y, y < cut → y ≠ 56028 → Safe y) :
    ∀ (f y p : ℕ), Inv y p → go cut f y p = true → Safe y := by
  intro f
  induction f with
  | zero =>
    intro y p _ h
    simp [go] at h
  | succ f ih =>
    intro y p hinv h
    rw [go] at h
    cases hA : Nat.ble cut y with
    | false =>
      rw [hA] at h
      cases hD : Nat.beq y 56028 with
      | true =>
        rw [hD] at h
        have h2 : (!true) = true := h
        exact absurd h2 (by decide)
      | false => exact hsmall y (ble_false hA) (Nat.ne_of_beq_eq_false hD)
    | true =>
      rw [hA] at h
      cases hB : (Nat.ble (504259 * p) y && slow y p) with
      | true =>
        rw [hB] at h
        have h2 : (!true && (bif Nat.beq (y % 2) 0 then go cut f (y / 2) (p / 2)
          else go cut f ((3 * y + 1) / 2) (next ((3 * y + 1) / 2) p))) = true := h
        simp at h2
      | false =>
        rw [hB] at h
        have hnc : ¬ Checkpoint y := fun hc => by
          rw [hit_complete hinv hc] at hB
          exact absurd hB (by decide)
        cases hC : Nat.beq (y % 2) 0 with
        | true =>
          rw [hC] at h
          have he : y % 2 = 0 := Nat.eq_of_beq_eq_true hC
          have hT : T y = y / 2 := by simp [T, he]
          have h' : go cut f (y / 2) (p / 2) = true := h
          have hs := ih (y / 2) (p / 2) (inv_even hinv) h'
          intro i
          cases i with
          | zero => exact hnc
          | succ i =>
            rw [Function.iterate_succ_apply, hT]
            exact hs i
        | false =>
          rw [hC] at h
          have ho : y % 2 ≠ 0 := Nat.ne_of_beq_eq_false hC
          have hT : T y = (3 * y + 1) / 2 := by simp [T, ho]
          have h' : go cut f ((3 * y + 1) / 2) (next ((3 * y + 1) / 2) p) = true := h
          have hs := ih _ _ (inv_odd hinv) h'
          intro i
          cases i with
          | zero => exact hnc
          | succ i =>
            rw [Function.iterate_succ_apply, hT]
            exact hs i

/-! ### The sieve below `2^16` -/

/-- Stopping-time checks for `start ≤ n < start + len`. -/
def sscan (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => go start 200 start 0 && sscan (start + 1) len

theorem sscan_sound : ∀ (len start : ℕ), sscan start len = true →
    ∀ n, start ≤ n → n < start + len → go n 200 n 0 = true := by
  intro len
  induction len with
  | zero =>
    intro start _ n h1 h2
    omega
  | succ len ih =>
    intro start h n h1 h2
    rw [sscan] at h
    cases hA : go start 200 start 0 with
    | false =>
      rw [hA] at h
      simp at h
    | true =>
      rw [hA] at h
      have h' : sscan (start + 1) len = true := h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq]
        exact hA
      · exact ih (start + 1) h' n hlt (by omega)

/-- Every `n < 2^16` other than `56028` is safe, given the stopping-time checks. -/
theorem sieve_of_checks
    (h : ∀ n, 2 ≤ n → n < 65536 → n ≠ 56028 → go n 200 n 0 = true) :
    ∀ n, n < 65536 → n ≠ 56028 → Safe n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hne
    by_cases h2 : n < 2
    · exact safe_small (by omega)
    · exact go_sound (fun y hy hy56 => ih y hy (by omega) hy56) 200 n 0
        (Or.inl ⟨rfl, by omega⟩) (h n (by omega) hn hne)

/-! ### Targets, from their tenth iterate -/

/-- Initial octave scale: double `p` while `p * 2^19 ≤ m`. -/
def scaleUp : ℕ → ℕ → ℕ → ℕ
  | 0, _, p => p
  | f + 1, m, p => bif Nat.ble (p * 524288) m then scaleUp f m (2 * p) else p

theorem scaleUp_pow : ∀ (f m k : ℕ), ∃ j, scaleUp f m (2 ^ k) = 2 ^ j := by
  intro f
  induction f with
  | zero =>
    intro m k
    exact ⟨k, rfl⟩
  | succ f ih =>
    intro m k
    rw [scaleUp]
    cases hx : Nat.ble (2 ^ k * 524288) m with
    | true =>
      have hk : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; omega
      show ∃ j, scaleUp f m (2 * 2 ^ k) = 2 ^ j
      rw [hk]
      exact ih m (k + 1)
    | false => exact ⟨k, rfl⟩

def mainAt (s p : ℕ) : Bool :=
  Nat.ble (p * 262144) s && (Nat.ble (s + 1) (p * 524288) && go 65536 500 s p)

theorem mainAt_sound (hsieve : ∀ n, n < 65536 → n ≠ 56028 → Safe n) {s p : ℕ}
    (hp : ∃ k, p = 2 ^ k) (h : mainAt s p = true) : Safe s := by
  unfold mainAt at h
  cases hA : Nat.ble (p * 262144) s with
  | false =>
    rw [hA] at h
    simp at h
  | true =>
    rw [hA] at h
    cases hB : Nat.ble (s + 1) (p * 524288) with
    | false =>
      rw [hB] at h
      simp at h
    | true =>
      rw [hB] at h
      have h' : go 65536 500 s p = true := h
      obtain ⟨k, hk⟩ := hp
      have hlo := Nat.le_of_ble_eq_true hA
      have hhi := Nat.le_of_ble_eq_true hB
      exact go_sound hsieve 500 s p (Or.inr ⟨k, hk, hlo, by omega⟩) h'

/-- Check the tenth iterates `1180979 + 14348907 * j`, `start ≤ j < start + len`;
`p0` is a power of two below the octave scale of the first one. -/
def mscan (p0 start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    mainAt (1180979 + 14348907 * start) (scaleUp 64 (1180979 + 14348907 * start) p0) &&
      mscan p0 (start + 1) len

theorem mscan_sound (hsieve : ∀ n, n < 65536 → n ≠ 56028 → Safe n) {p0 : ℕ}
    (hp0 : ∃ k, p0 = 2 ^ k) :
    ∀ (len start : ℕ), mscan p0 start len = true →
      ∀ j, start ≤ j → j < start + len → Safe (1180979 + 14348907 * j) := by
  obtain ⟨k, rfl⟩ := hp0
  intro len
  induction len with
  | zero =>
    intro start _ j h1 h2
    omega
  | succ len ih =>
    intro start h j h1 h2
    rw [mscan] at h
    cases hA : mainAt (1180979 + 14348907 * start)
        (scaleUp 64 (1180979 + 14348907 * start) (2 ^ k)) with
    | false =>
      rw [hA] at h
      simp at h
    | true =>
      rw [hA] at h
      have h' : mscan (2 ^ k) (start + 1) len = true := h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq]
        exact mainAt_sound hsieve (scaleUp_pow 64 _ k) hA
      · exact ih (start + 1) h' j hlt (by omega)

/-! ### The sieve, checked by the kernel -/

set_option maxRecDepth 100000 in
theorem sieve_2 : sscan 2 7500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_7502 : sscan 7502 7500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_15002 : sscan 15002 7500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_22502 : sscan 22502 7500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_30002 : sscan 30002 7500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_37502 : sscan 37502 7500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_45002 : sscan 45002 7500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_52502 : sscan 52502 3526 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_56029 : sscan 56029 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sieve_61029 : sscan 61029 4507 = true := by decide +kernel

/-- Every `n < 2^16` other than the checkpoint `56028` is safe. -/
theorem sieve : ∀ n, n < 65536 → n ≠ 56028 → Safe n := by
  apply sieve_of_checks
  intro n h2 hn hne
  by_cases c0 : n < 7502
  · exact sscan_sound 7500 2 sieve_2 n (by omega) (by omega)
  by_cases c1 : n < 15002
  · exact sscan_sound 7500 7502 sieve_7502 n (by omega) (by omega)
  by_cases c2 : n < 22502
  · exact sscan_sound 7500 15002 sieve_15002 n (by omega) (by omega)
  by_cases c3 : n < 30002
  · exact sscan_sound 7500 22502 sieve_22502 n (by omega) (by omega)
  by_cases c4 : n < 37502
  · exact sscan_sound 7500 30002 sieve_30002 n (by omega) (by omega)
  by_cases c5 : n < 45002
  · exact sscan_sound 7500 37502 sieve_37502 n (by omega) (by omega)
  by_cases c6 : n < 52502
  · exact sscan_sound 7500 45002 sieve_45002 n (by omega) (by omega)
  by_cases c7 : n < 56028
  · exact sscan_sound 3526 52502 sieve_52502 n (by omega) (by omega)
  by_cases c8 : n < 61029
  · exact sscan_sound 5000 56029 sieve_56029 n (by omega) (by omega)
  exact sscan_sound 4507 61029 sieve_61029 n (by omega) (by omega)

/-- A checked block of targets `start ≤ j < start + len`. -/
theorem block_safe {p0 : ℕ} (hp0 : ∃ k, p0 = 2 ^ k) {start len : ℕ}
    (h : mscan p0 start len = true) :
    ∀ j, start ≤ j → j < start + len → Safe (1180979 + 14348907 * j) :=
  mscan_sound sieve hp0 len start h

#print axioms sieve
#print axioms block_safe

end CollatzConjecture.DyadicMixedCensus
