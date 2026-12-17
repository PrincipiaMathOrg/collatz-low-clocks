import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The signed inverse paths in the short single-merge cases of
Principia Findings n-f12ca1a324. The first signed letter is D. -/

namespace CollatzConjecture.DeepSliceSignedShort

structure State where
  value : ℕ
  doubles : ℕ
  inverses : ℕ
  trailing : ℕ
  deriving DecidableEq

def first : State := ⟨2, 1, 0, 0⟩

def double (p : State) : State := ⟨2 * p.value, p.doubles + 1, p.inverses, 0⟩

def inverse (p : State) : State :=
  ⟨(2 * p.value + 1) / 3, p.doubles, p.inverses + 1, p.trailing + 1⟩

/-- Reach k p records k inverse edges after the first doubling. -/
inductive Reach : ℕ → State → Prop
  | first : Reach 0 first
  | double {k p} : Reach k p → Reach (k + 1) (double p)
  | inverse {k p} : Reach k p → p.value % 3 = 1 → Reach (k + 1) (inverse p)

private theorem inverse_bounds {v : ℕ} (hv : 2 ≤ v) (hlegal : v % 3 = 1) :
    2 ≤ (2 * v + 1) / 3 ∧ 4 * ((2 * v + 1) / 3) ≤ 3 * v := by
  constructor <;> omega

theorem reach_bounds {k p} (hp : Reach k p) :
    2 ≤ p.value ∧ 1 ≤ p.doubles ∧ p.doubles + p.inverses = k + 1 ∧
      p.value ≤ 2 ^ p.doubles ∧ p.value ^ 3 * 2 ^ p.inverses ≤ 2 ^ (3 * p.doubles) := by
  induction hp with
  | first => norm_num [first]
  | @double k p hp ih =>
    rcases ih with ⟨hv, hd, hlen, hval, hcube⟩
    refine ⟨by simp [double]; omega, by simp [double], by simp [double]; omega, ?_, ?_⟩
    · change 2 * p.value ≤ 2 ^ (p.doubles + 1)
      rw [pow_succ]
      omega
    · change (2 * p.value) ^ 3 * 2 ^ p.inverses ≤ 2 ^ (3 * (p.doubles + 1))
      rw [show 3 * (p.doubles + 1) = 3 * p.doubles + 3 by omega]
      simpa [pow_add, mul_pow, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_left 8 hcube
  | @inverse k p hp hlegal ih =>
    rcases ih with ⟨hv, hd, hlen, hval, hcube⟩
    obtain ⟨hw, hcontract⟩ := inverse_bounds hv hlegal
    let w := (2 * p.value + 1) / 3
    have hpower : (4 * w) ^ 3 ≤ (3 * p.value) ^ 3 := Nat.pow_le_pow_left hcontract 3
    have hfactor : 2 * w ^ 3 ≤ p.value ^ 3 := by
      simp only [mul_pow] at hpower
      norm_num at hpower
      omega
    refine ⟨hw, hd, by simp [inverse]; omega, ?_, ?_⟩
    · change w ≤ 2 ^ p.doubles
      change 4 * w ≤ 3 * p.value at hcontract
      omega
    · change w ^ 3 * 2 ^ (p.inverses + 1) ≤ 2 ^ (3 * p.doubles)
      rw [pow_succ]
      calc
        w ^ 3 * (2 ^ p.inverses * 2) = (2 * w ^ 3) * 2 ^ p.inverses := by ring
        _ ≤ p.value ^ 3 * 2 ^ p.inverses := Nat.mul_le_mul_right _ hfactor
        _ ≤ _ := hcube

theorem reach_length {k p} (hp : Reach k p) : k + 1 < 4 * p.doubles := by
  obtain ⟨hv, _, hlen, _, hcube⟩ := reach_bounds hp
  have hv3 : 8 ≤ p.value ^ 3 := by
    have h := Nat.pow_le_pow_left hv 3
    exact h
  have hpow : 2 ^ p.inverses < 2 ^ (3 * p.doubles) := by
    have hpos : 0 < 2 ^ p.inverses := by positivity
    have hmul := Nat.mul_le_mul_right (2 ^ p.inverses) hv3
    omega
  have hinv : p.inverses < 3 * p.doubles := by
    by_contra hle
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 * p.doubles ≤ p.inverses by omega)
    omega
  omega

def next (p : State) : List State :=
  (if p.doubles < 16 then [double p] else []) ++
  (if p.value % 3 = 1 then [inverse p] else [])

def layer : ℕ → List State
  | 0 => [first]
  | k + 1 => (layer k).flatMap next

theorem reach_mem_layer {k p} (hp : Reach k p) (hh : p.doubles ≤ 16) :
    p ∈ layer k := by
  induction hp with
  | first => simp [layer]
  | @double k p hp ih =>
    have hh' : p.doubles < 16 := by
      change p.doubles + 1 ≤ 16 at hh
      omega
    rw [layer, List.mem_flatMap]
    exact ⟨p, ih (by omega), by simp [next, hh']⟩
  | @inverse k p hp hlegal ih =>
    rw [layer, List.mem_flatMap]
    exact ⟨p, ih hh, by simp [next, hlegal]⟩

def towerRemainder (v : ℤ) (n : ℕ) : ℤ :=
  (2 ^ n * (v + 1) - 68 * 3 ^ n) % 3 ^ (n + 5)

def signedCheckpoint (p : State) : ℤ := 9593 * 3 ^ p.doubles - p.value

def shortSlope (h n : ℕ) : Prop := 4 * 3 ^ h * 2 ^ n ≤ 5308443 * 3 ^ n

def remainingSlope (h e : ℕ) : Prop := 4 * 3 ^ (h + e) ≤ 5308443 * 2 ^ e

instance (h n : ℕ) : Decidable (shortSlope h n) := inferInstanceAs (Decidable (_ ≤ _))

instance (h e : ℕ) : Decidable (remainingSlope h e) := inferInstanceAs (Decidable (_ ≤ _))

def remainingRemainder (p : State) (e : ℕ) : ℤ :=
  (9593 * 3 ^ (p.doubles + e) - (67 + (p.value : ℤ)) * 2 ^ e) % 243

theorem pure_towers : ∀ n < 11, towerRemainder 9592 n ≠ 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem short_checked :
    ∀ k < 64, ∀ p ∈ layer k, ∀ n < 11, 11 ≤ n + p.trailing →
      shortSlope p.doubles n → towerRemainder (signedCheckpoint p) n ≠ 0 := by
  decide +kernel

private def remainingAt (p : State) (e : ℕ) : Bool :=
  if e = 0 then true
  else if 11 ≤ p.trailing then
    if remainingSlope p.doubles e then decide (remainingRemainder p e ≠ 0) else true
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem remaining_checked :
    ∀ k < 64, ∀ p ∈ layer k, ∀ e < 35, remainingAt p e = true := by
  decide +kernel

theorem short_height {h n : ℕ} (hn : n < 11) (hs : shortSlope h n) : h ≤ 16 := by
  by_contra hlarge
  let d := 10 - n
  have hd : n + d = 10 := by dsimp [d]; omega
  have hp : 3 ^ 17 ≤ 3 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) _
  have hnum : 4 * (3 : ℕ) ^ 17 * 2 ^ 10 ≤ 5308443 * 3 ^ 10 := calc
    _ ≤ 4 * 3 ^ h * 2 ^ 10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ = 4 * 3 ^ h * 2 ^ n * 2 ^ d := by rw [← hd, pow_add, Nat.mul_assoc (4 * 3 ^ h)]
    _ ≤ 5308443 * 3 ^ n * 2 ^ d := Nat.mul_le_mul_right _ hs
    _ ≤ 5308443 * 3 ^ n * 3 ^ d := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, hd]
  norm_num at hnum

theorem remaining_height {h e : ℕ} (hs : remainingSlope h e) : h ≤ 16 := by
  apply short_height (n := 0) (by decide)
  have hb : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by decide) _
  have hmul : (4 * 3 ^ h) * 2 ^ e ≤ 5308443 * 2 ^ e := calc
    _ ≤ (4 * 3 ^ h) * 3 ^ e := Nat.mul_le_mul_left _ hb
    _ = 4 * 3 ^ (h + e) := by rw [pow_add, Nat.mul_assoc]
    _ ≤ _ := hs
  simpa [shortSlope] using Nat.le_of_mul_le_mul_right hmul (by positivity : 0 < (2 : ℕ) ^ e)

theorem remaining_clock {h e : ℕ} (hs : remainingSlope h e) : e < 35 := by
  by_contra hl
  let d := e - 35
  have hd : e = 35 + d := by dsimp [d]; omega
  have hb : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) _
  have hp : 0 < (2 : ℕ) ^ d := by positivity
  have hbase : 5308443 * (2 : ℕ) ^ 35 < 4 * 3 ^ 35 := by decide
  have hbad : 5308443 * 2 ^ e < 4 * 3 ^ (h + e) := calc
    _ = (5308443 * 2 ^ 35) * 2 ^ d := by rw [hd, pow_add, Nat.mul_assoc]
    _ < (4 * 3 ^ 35) * 2 ^ d := Nat.mul_lt_mul_of_pos_right hbase hp
    _ ≤ (4 * 3 ^ 35) * 3 ^ d := Nat.mul_le_mul_left _ hb
    _ = 4 * 3 ^ e := by rw [hd, pow_add, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.not_lt_of_ge hs hbad

/-- Every legal signed prefix with a short positive-integer suffix misses the residue. -/
theorem no_short_suffix {k p n} (hp : Reach k p) (hn : n < 11)
    (ht : 11 ≤ n + p.trailing) (hs : shortSlope p.doubles n) :
    towerRemainder (signedCheckpoint p) n ≠ 0 := by
  have hh := short_height hn hs
  have hk := reach_length hp
  exact short_checked k (by omega) p (reach_mem_layer hp hh) n hn ht hs

/-- Every legal signed prefix shorter than the forward segment misses the residue. -/
theorem no_remaining_forward {k p e} (hp : Reach k p) (he : 0 < e)
    (ht : 11 ≤ p.trailing) (hs : remainingSlope p.doubles e) :
    remainingRemainder p e ≠ 0 := by
  have hh := remaining_height hs
  have hk := reach_length hp
  have h := remaining_checked k (by omega) p (reach_mem_layer hp hh) e (remaining_clock hs)
  simpa [remainingAt, Nat.ne_of_gt he, ht, hs] using h

/-- Forward parent on the magnitudes of negative shortcut states. -/
def parent (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v - 1) / 2

def endpointTest : ℕ → ℕ → ℕ → Bool
  | 0, v, h => v == 1 && h == 0
  | f + 1, v, h =>
    if v == 1 then h == 0
    else if v % 2 = 0 then
      if h = 0 then false else endpointTest f (parent v) (h - 1)
    else endpointTest f (parent v) h

theorem endpointTest_of_reach {k p} (hp : Reach k p) (f : ℕ) (hf : k + 1 ≤ f) :
    endpointTest f p.value p.doubles = true := by
  induction hp generalizing f with
  | first =>
    cases f with
    | zero => omega
    | succ f =>
      have hone : endpointTest f 1 0 = true := by cases f <;> rfl
      simpa [endpointTest, first, parent] using hone
  | @double k p hp ih =>
    have hb := reach_bounds hp
    cases f with
    | zero => omega
    | succ f =>
      have heven : (double p).value % 2 = 0 := by change (2 * p.value) % 2 = 0; omega
      have hne : (double p).value ≠ 1 := by change 2 * p.value ≠ 1; omega
      have pd : parent (double p).value = p.value := by
        simp [parent, double]
      have hh : (double p).doubles ≠ 0 := by simp [double]
      have ih' := ih f (by omega)
      simp only [endpointTest, beq_iff_eq, ite_eq_right hne, ite_eq_left heven, ite_eq_right hh, pd]
      simpa [double] using ih'
  | @inverse k p hp hl ih =>
    have hb := reach_bounds hp
    have hodd : (inverse p).value % 2 ≠ 0 := by
      change ((2 * p.value + 1) / 3) % 2 ≠ 0
      omega
    have hne : (inverse p).value ≠ 1 := by
      have hi := (inverse_bounds hb.1 hl).1
      change (2 * p.value + 1) / 3 ≠ 1
      omega
    have pi : parent (inverse p).value = p.value := by
      rw [parent, ite_eq_right hodd]
      change (3 * ((2 * p.value + 1) / 3) - 1) / 2 = p.value
      omega
    cases f with
    | zero => omega
    | succ f =>
      have ih' := ih f (by omega)
      simp only [endpointTest, beq_iff_eq, ite_eq_right hne, ite_eq_right hodd, pi]
      exact ih'

#print axioms no_short_suffix
#print axioms no_remaining_forward
#print axioms endpointTest_of_reach

end CollatzConjecture.DeepSliceSignedShort
