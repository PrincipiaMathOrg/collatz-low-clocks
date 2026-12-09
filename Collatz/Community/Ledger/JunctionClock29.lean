import Collatz.Community.Ledger.ParityCylinder
namespace CollatzConjecture.JunctionClock
def advance (r : Nat) (a : Bool) : Nat :=
  (5 * (if a then 3*r+1 else r)) % 9
def ways : Nat → Nat → Nat → Nat → Bool → Nat
  | 0, _, _, _, _ => 0
  | h+1, i, k, r, a =>
    let s := advance r a
    let j := k + a.toNat
    ways h (i+1) j s false +
      (if r = 2 ∧ a = true ∧ 3^k < 2^i then 2^h else ways h (i+1) j s true)
set_option maxHeartbeats 0 in
theorem ways29 : ways 29 1 1 8 true = 386006266 := by cbv
-- A continuation is read least significant bit first. The binary sum below
-- visits each word of length h once, with initial zeroes allowed.
def accept : Nat → Nat → Nat → Nat → Bool → Nat → Bool
  | 0, _, _, _, _, _ => false
  | h+1, i, k, r, a, w =>
    let b := w % 2 == 1
    (b && decide (r = 2 ∧ a = true ∧ 3^k < 2^i)) ||
      accept h (i+1) (k+a.toNat) (advance r a) b (w/2)

def tally : Nat → (Nat → Bool) → Nat
  | 0, f => (f 0).toNat
  | h+1, f => tally h (fun w => f (2*w)) + tally h (fun w => f (2*w+1))

theorem tally_true (h : Nat) : tally h (fun _ => true) = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [tally, ih, Nat.pow_succ, Nat.mul_two]

theorem tally_accept (h i k r : Nat) (a : Bool) :
    tally h (accept h i k r a) = ways h i k r a := by
  induction h generalizing i k r a with
  | zero => rfl
  | succ h ih =>
    have ev (w : Nat) : 2*w%2=0 := by omega
    have od (w : Nat) : (2*w+1)%2=1 := by omega
    have ed (w : Nat) : 2*w/2=w := by omega
    have dd (w : Nat) : (2*w+1)/2=w := by omega
    by_cases ok : r = 2 ∧ a = true ∧ 3^k < 2^i <;>
      simp [tally, accept, ways, ev, od, ed, dd, ok, ih, tally_true]

def step (x : Nat) := if x%2 = 0 then x/2 else (3*x+1)/2
def oddBit (x : Nat) : Bool := x%2 == 1

theorem advance_correct (x : Nat) :
    advance (x%9) (oddBit x) = step x % 9 := by
  by_cases h : x%2=0
  · simp [step, advance, oddBit, h]
    omega
  · have h' : x%2=1 := by omega
    simp [step, advance, oddBit, h']
    omega

theorem junction (x : Nat) :
    (x%9=2 ∧ oddBit x=true ∧ oddBit (step x)=true) ↔ x%36=11 := by
  simp [step, oddBit]
  split <;> omega

def code : Nat → Nat → Nat
  | 0, _ => 0
  | h+1, x => (oddBit x).toNat + 2 * code h (step x)

def orbit : Nat → Nat → Nat
  | 0, x => x
  | h+1, x => orbit h (step x)

def odds : Nat → Nat → Nat
  | 0, _ => 0
  | h+1, x => (oddBit x).toNat + odds h (step x)

theorem accept_orbit (h i k x : Nat) :
    accept h i k (x%9) (oddBit x) (code h (step x)) = true ↔
    ∃ j < h, orbit j x % 36 = 11 ∧ 3^(k+odds j x) < 2^(i+j) := by
  induction h generalizing i k x with
  | zero => simp [accept]
  | succ h ih =>
    have low (z : Nat) (b : Bool) : ((b.toNat+2*z)%2 == 1) = b := by cases b <;> simp <;> omega
    have shift (z : Nat) (b : Bool) : (b.toNat+2*z)/2 = z := by cases b <;> simp <;> omega
    simp only [accept, code, low, shift, advance_correct, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hb, hr, ha, hs⟩ | ⟨j, hj, hr, hs⟩)
      · exact ⟨0, by omega, (junction x).mp ⟨hr, ha, hb⟩, by simpa [odds] using hs⟩
      · exact ⟨j+1, by omega, hr, by simpa [odds, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs⟩
    · rintro ⟨j, hj, hr, hs⟩
      cases j with
      | zero =>
        obtain ⟨hr, ha, hb⟩ := (junction x).mpr hr
        exact Or.inl ⟨hb, hr, ha, by simpa [odds] using hs⟩
      | succ j =>
        exact Or.inr ⟨j, by omega, hr, by simpa [odds, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs⟩

theorem progression29 {y : Nat} (hy : y%36 = 11) :
    accept 29 1 1 8 true (code 29 (step (step y))) = true ↔
    ∃ j < 29, orbit (j+1) y % 36 = 11 ∧ 3^(odds (j+1) y) < 2^(j+1) := by
  have h : y%2 = 1 := by omega
  have h2 : y%2 ≠ 0 := by omega
  have hr : step y % 9 = 8 := by simp [step, h2]; omega
  have hb := ((junction y).mpr hy).2.2
  have hh := accept_orbit 29 1 1 (step y)
  rw [hr, hb] at hh
  have ho : (oddBit y).toNat = 1 := by simp [oddBit, h]
  change _ ↔ ∃ j < 29, orbit j (step y) % 36 = 11 ∧ 3^((oddBit y).toNat + odds j (step y)) < 2^(j+1)
  rw [ho]
  simpa only [Nat.add_comm 1] using hh


theorem odds_le (t x : Nat) : odds t x ≤ t := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have := ih (step x)
    simp only [odds]
    cases oddBit x <;> simp <;> omega

theorem coefficient_upper (t x : Nat) :
    2^t * (orbit t x + 1) ≤ 3^(odds t x) * (x + 2^(t-odds t x)) := by
  induction t generalizing x with
  | zero => simp [orbit, odds]
  | succ t ih =>
    let k := odds t (step x)
    have hk : k ≤ t := odds_le _ _
    have hi := Nat.mul_le_mul_left 2 (ih (step x))
    change 2*(2^t*(orbit t (step x)+1)) ≤ 2*(3^k*(step x+2^(t-k))) at hi
    have he : 0 < 2^(t-k) := Nat.pow_pos (by decide)
    simp only [orbit, odds]
    change 2^(t+1)*(orbit t (step x)+1) ≤ 3^((oddBit x).toNat+k)*(x+2^(t+1-((oddBit x).toNat+k)))
    by_cases h : x%2=0
    · have hb : (oddBit x).toNat = 0 := by simp [oddBit, h]
      have hs : 2*step x ≤ x := by simp [step,h]; omega
      have hd : t+1-k=t-k+1 := by omega
      rw [hb, Nat.zero_add, hd, Nat.pow_succ, Nat.pow_succ]
      have hl : 2*(step x+2^(t-k)) ≤ x+2^(t-k)*2 := by omega
      have hm := Nat.mul_le_mul_left (3^k) hl
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at hi hm ⊢
      exact Nat.le_trans hi hm
    · have h' : x%2=1 := by omega
      have hb : (oddBit x).toNat = 1 := by simp [oddBit,h']
      have hs : 2*step x ≤ 3*x+1 := by simp [step,h]; omega
      have hd : t+1-(1+k)=t-k := by omega
      rw [hb, hd, Nat.pow_add 3, Nat.pow_one, Nat.pow_succ]
      have hlocal : 2*(step x + 2^(t-k)) ≤ 3*(x+2^(t-k)) := by omega
      have hm := Nat.mul_le_mul_left (3^k) hlocal
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at hi hm ⊢
      exact Nat.le_trans hi hm

set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem coeff_table : ∀ i k : Fin 30, k.val ≤ i.val → 3^k.val < 2^i.val →
    3^k.val*2^(i.val-k.val) < (2^i.val-3^k.val)*26018 + 2^i.val := by decide +kernel

private theorem small_table : ∀ a : Fin 723, ∀ i : Fin 30,
    let y := 36*a.val+11
    orbit i.val y % 36 = 11 → 3^(odds i.val y) < 2^i.val → orbit i.val y < y := by
  decide +kernel

theorem strict_return {i y : Nat} (hi : i ≤ 29) (hy : y%36=11)
    (hr : orbit i y % 36=11) (hs : 3^(odds i y)<2^i) : orbit i y<y := by
  by_cases h : y<26018
  · have he : 36*(y/36)+11=y := by omega
    have ht := small_table ⟨y/36, by omega⟩ ⟨i, by omega⟩
    simpa only [he] using ht (by simpa only [he] using hr) (by simpa only [he] using hs)
  · let k := odds i y
    have hk : k ≤ i := odds_le _ _
    have ht := coeff_table ⟨i, by omega⟩ ⟨k, by omega⟩ hk hs
    change 3^k*2^(i-k) < (2^i-3^k)*26018 + 2^i at ht
    have hd := Nat.mul_le_mul_left (2^i-3^k) (Nat.le_of_not_lt h)
    have he : 2^i = (2^i-3^k)+3^k := by change 3^k < 2^i at hs; omega
    have he' := congrArg (fun z : Nat => z*y) he
    simp only [Nat.add_mul] at he'
    have hu := coefficient_upper i y
    change 2^i*(orbit i y+1) ≤ 3^k*(y+2^(i-k)) at hu
    simp only [Nat.mul_add, Nat.mul_one] at hu
    apply Nat.lt_of_not_ge
    intro hn
    have hl := Nat.mul_le_mul_left (2^i) hn
    omega

theorem accepted_descends {y : Nat} (hy : y%36=11)
    (ha : accept 29 1 1 8 true (code 29 (step (step y)))=true) :
    ∃ j < 29, orbit (j+1) y %36=11 ∧ orbit (j+1) y < y := by
  obtain ⟨j,hj,hr,hs⟩ := (progression29 hy).mp ha
  exact ⟨j,hj,hr,strict_return (by omega) hy hr hs⟩
theorem accepted_word_count :
    tally 29 (accept 29 1 1 8 true) = 386006266 := (tally_accept ..).trans ways29

theorem step_eq_shortcut (x : Nat) : step x = shortcutStep x := by
  simp [step, shortcutStep, Nat.even_iff]

theorem orbit_eq_iterate (t x : Nat) : orbit t x = shortcutStep^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [orbit, ih, Function.iterate_succ_apply, step_eq_shortcut]

theorem shortcut_lower_junction {y : Nat} (hy : y%36=11)
    (ha : accept 29 1 1 8 true (code 29 (shortcutStep (shortcutStep y))) = true) :
    ∃ i, 1 ≤ i ∧ i ≤ 29 ∧ shortcutStep^[i] y % 36 = 11 ∧ shortcutStep^[i] y < y := by
  obtain ⟨j,hj,hr,hl⟩ := accepted_descends hy (by simpa only [step_eq_shortcut] using ha)
  exact ⟨j+1, by omega, by omega, by simpa only [orbit_eq_iterate] using hr,
    by simpa only [orbit_eq_iterate] using hl⟩
end CollatzConjecture.JunctionClock
