import Collatz.Community.Ledger.MinusEightLowerArmWallet
import Mathlib
import Collatz.Ledger.NegativeCycleMerger
import Collatz.Community.Ledger.UpperSignedExitRelayCore

/-!
At the phase-nine upper exit with coefficient 13 modulo 16, the forced
word is `EEOE` followed by an odd run. No prefix of this run has an equal
signed affine numerator from the negative cycles through −1 or −5.
The witness is the coefficient 55/3, whose scaled orbit reaches −81.
-/

namespace CollatzConjecture.PhaseNineSignedBarrier

open Function TriplingPhysicalBitHorizonWords

/-- The first four steps at the exit. `true` is an odd shortcut. -/
def departure : List Bool := [false, false, true, false]

/-- The first four steps followed by the prescribed odd run. -/
def ride (h : ℕ) : List Bool := departure ++ List.replicate h true

private theorem odds_append (w v : List Bool) : odds (w ++ v) = odds w + odds v := by
  induction w with
  | nil => simp [odds]
  | cons a w ih => cases a <;> simp [odds, ih, Nat.add_right_comm]

private theorem offset_append (w v : List Bool) :
    offset (w ++ v) = 3^(odds v)*offset w + 2^w.length*offset v := by
  induction w with
  | nil => simp [offset]
  | cons a w ih =>
    cases a <;>
      simp only [List.cons_append, List.length_cons, offset, odds_append, ih, pow_add,
        pow_succ] <;> ring

private theorem replicate_true_data (h : ℕ) :
    odds (List.replicate h true) = h ∧ offset (List.replicate h true) + 2^h = 3^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [List.replicate_succ, odds, offset, ih.1, pow_succ (2 : ℕ), pow_succ (3 : ℕ)]
    constructor
    · rfl
    · omega

theorem ride_length (h : ℕ) : (ride h).length = h+4 := by
  simp [ride, departure]

theorem ride_odds (h : ℕ) : odds (ride h) = h+1 := by
  rw [ride, odds_append, (replicate_true_data h).1]
  simp [departure, odds, Nat.add_comm]

theorem ride_offset (h : ℕ) : offset (ride h) + 16*2^h = 20*3^h := by
  have hr := (replicate_true_data h).2
  rw [ride, offset_append, (replicate_true_data h).1]
  change 3^h*4+16*offset (List.replicate h true)+16*2^h = 20*3^h
  omega

private def advance (state : ℤ × ℕ) : ℤ × ℕ :=
  if state.1 % 2 = 0 then (state.1 / 2, state.2+1) else ((3*state.1+81)/2, state.2)

private theorem pow_three_mod_two (a : ℕ) : (3:ℤ)^a % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ, Int.mul_emod, ih]; decide

private theorem trace_of_affine (w : List Bool) {x z : ℤ} (n : ℕ)
    (ha : (2:ℤ)^w.length*z = (3:ℤ)^(odds w)*x+81*(offset w : ℤ)) :
    advance^[w.length] (x,n) = (z,n+(w.length-odds w)) := by
  induction w generalizing x n with
  | nil => simp [odds, offset] at ha ⊢; exact ha.symm
  | cons a w ih =>
    have ho := odds_le w
    cases a
    · simp only [List.length_cons, odds, offset, pow_succ, Nat.cast_mul, Nat.cast_ofNat] at ha ⊢
      have parity : (3:ℤ)^(odds w)*x % 2 = 0 := by
        have h := congrArg (fun j : ℤ => j % 2) ha
        simpa only [show (2:ℤ)^w.length*2*z = 2*(2^w.length*z) by ring,
          show (81:ℤ)*(2*(offset w : ℤ)) = 2*(81*(offset w : ℤ)) by ring,
          Int.mul_emod_right, Int.add_mul_emod_self_left] using h.symm
      rw [Int.mul_emod, pow_three_mod_two, one_mul, Int.emod_emod] at parity
      have hx : 2*(x/2) = x := by omega
      have h' : (2:ℤ)^w.length*z = (3:ℤ)^(odds w)*(x/2)+81*(offset w : ℤ) := by
        rw [← hx] at ha
        linarith only [ha]
      rw [iterate_succ_apply, advance, ite_eq_left parity, ih (n+1) h']
      congr 1
      omega
    · simp only [List.length_cons, odds, offset, pow_succ, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat] at ha ⊢
      have packed : (2:ℤ)^w.length*2*z = (3:ℤ)^(odds w)*(3*x+81)+2*(81*(offset w : ℤ)) := by
        linarith only [ha]
      have parity : (3:ℤ)^(odds w)*(3*x+81) % 2 = 0 := by
        have h := congrArg (fun j : ℤ => j % 2) packed
        simpa only [show (2:ℤ)^w.length*2*z = 2*(2^w.length*z) by ring,
          Int.mul_emod_right, Int.add_mul_emod_self_left] using h.symm
      rw [Int.mul_emod, pow_three_mod_two, one_mul, Int.emod_emod] at parity
      have hx : 2*((3*x+81)/2) = 3*x+81 := by omega
      have h' : (2:ℤ)^w.length*z = (3:ℤ)^(odds w)*((3*x+81)/2)+81*(offset w : ℤ) := by
        rw [← hx] at packed
        linarith only [packed]
      rw [iterate_succ_apply, advance, ite_eq_right (by omega : x % 2 ≠ 0), ih n h']
      congr 1
      omega

private theorem trace_bounds (s : ℕ) (state : ℤ × ℕ) :
    state.2 ≤ (advance^[s] state).2 ∧ (0 ≤ state.1 → 0 ≤ (advance^[s] state).1) := by
  induction s generalizing state with
  | zero => simp
  | succ s ih =>
    rw [iterate_succ_apply]
    refine ⟨(show state.2 ≤ (advance state).2 from ?_).trans (ih _).1, fun hs => (ih _).2 ?_⟩
    all_goals unfold advance; split <;> simp <;> omega

private theorem model_small (j M : ℕ) (hj : j < 3) (hm : M = 1 ∨ M = 5 ∨ M = 7 ∨ M = 10) :
    let initial : ℤ × ℕ := (55*3^j-81*(M:ℤ),0)
    (advance^[4] initial).1 ≠ -81 ∧
      (0 ≤ (advance^[5] initial).1 ∨ j < (advance^[5] initial).2) := by
  interval_cases j <;> rcases hm with rfl | rfl | rfl | rfl <;> decide

/-- Equal signed affine numerators are impossible through any number of
odd steps after the four-step departure. The alternate word is arbitrary. -/
theorem no_match_ride (h M : ℕ) (alt : List Bool) (len : alt.length = h+4)
    (hm : M = 1 ∨ M = 5 ∨ M = 7 ∨ M = 10) :
    offset (ride h)+3^(odds alt)*M ≠ offset alt+3^(odds (ride h))*25 := by
  intro matchEq
  let j := alt.length-odds alt
  have hj : odds alt+j = h+4 := by have := odds_le alt; omega
  have ho : (3:ℤ)^(odds alt)*3^j = 81*3^h := by
    rw [← pow_add, hj, pow_add]
    norm_num
    ring
  have hw := ride_offset h
  rw [ride_odds] at matchEq
  have hcast := congrArg (fun z : ℕ => (z:ℤ)) matchEq
  have hw' := congrArg (fun z : ℕ => (z:ℤ)) hw
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hcast hw'
  have htwo : (2:ℤ)^alt.length = 16*2^h := by rw [len, pow_add]; norm_num; ring
  have aff : (2:ℤ)^alt.length*(-81) =
      (3:ℤ)^(odds alt)*(55*3^j-81*(M:ℤ))+81*(offset alt : ℤ) := by
    rw [htwo]
    linear_combination 81*hcast - 81*hw' - 55*ho
  have ht := trace_of_affine alt 0 aff
  simp only [Nat.zero_add] at ht
  let initial : ℤ × ℕ := (55*3^j-81*(M:ℤ),0)
  change advance^[alt.length] initial = (-81,j) at ht
  rw [len] at ht
  have hM : M ≤ 10 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  by_cases hlarge : 3 ≤ j
  · have hp : (3:ℤ)^3 ≤ (3:ℤ)^j := pow_le_pow_right₀ (by decide) hlarge
    have hb := (trace_bounds (h+4) initial).2 (by dsimp [initial]; omega)
    rw [ht] at hb
    norm_num at hb
  · obtain ⟨h4,h5⟩ := model_small j M (by omega) hm
    change (advance^[4] initial).1 ≠ -81 at h4
    change 0 ≤ (advance^[5] initial).1 ∨ j < (advance^[5] initial).2 at h5
    cases h with
    | zero => exact h4 (congrArg Prod.fst ht)
    | succ h =>
      rw [show h+1+4 = h+5 by omega, iterate_add_apply] at ht
      have hb := trace_bounds h (advance^[5] initial)
      rw [ht] at hb
      rcases h5 with hpos | hcount
      · have := hb.2 hpos
        norm_num at this
      · exact (not_lt_of_ge hb.1) hcount

/-- Also excludes stopping before the four-step departure is complete. -/
theorem no_match_prefix (s M : ℕ) (alt : List Bool) (short : s < 4) (len : alt.length = s)
    (hm : M = 1 ∨ M = 5 ∨ M = 7 ∨ M = 10) :
    offset (departure.take s)+3^(odds alt)*M ≠ offset alt+3^(odds (departure.take s))*25 := by
  rcases alt with _ | ⟨a,alt⟩
  · simp only [List.length_nil] at len
    subst s
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  rcases alt with _ | ⟨b,alt⟩
  · simp only [List.length_cons, List.length_nil] at len
    subst s
    cases a <;> rcases hm with rfl | rfl | rfl | rfl <;> decide
  rcases alt with _ | ⟨c,alt⟩
  · simp only [List.length_cons, List.length_nil] at len
    subst s
    cases a <;> cases b <;> rcases hm with rfl | rfl | rfl | rfl <;> decide
  rcases alt with _ | ⟨d,alt⟩
  · simp only [List.length_cons, List.length_nil] at len
    subst s
    cases a <;> cases b <;> cases c <;> rcases hm with rfl | rfl | rfl | rfl <;> decide
  · simp only [List.length_cons] at len
    omega

#print axioms no_match_ride
#print axioms no_match_prefix

end CollatzConjecture.PhaseNineSignedBarrier

/-!
The canonical −8 parents with `q = 20*t+10` have odd cofactors and phase nine.
Their exit coefficients realize every odd residue to arbitrary binary
precision, cofinally in `t`. This includes the residue of the signed
model 55/3. The bit lift uses a change in the cofactor at one power of
two, while the window's ternary scale is unchanged at that precision.
-/

namespace CollatzConjecture.CanonicalPhaseNinePrecision

/-- `3^(q-2)` for `q = 20*t+10`. -/
def height (t : ℕ) : ℕ := 3^(20*t+8)

def laps (t : ℕ) : ℕ := height t / 11

def cofactor (t : ℕ) : ℕ := (13*3^(20*t+9)+1)/8

def coefficient (t : ℕ) : ℕ := 3^(7*laps t+7)*cofactor t

theorem phase (t : ℕ) : height t+4 = 11*laps t+9 := by
  have ht : height t ≡ 5 [MOD 11] := by
    unfold height
    rw [pow_add, pow_mul]
    have ha : 3^20 ≡ 1 [MOD 11] := by decide
    have hb : 3^8 ≡ 5 [MOD 11] := by decide
    simpa using (ha.pow t).mul hb
  have hm : height t % 11 = 5 := ht
  have h := Nat.mod_add_div (height t) 11
  dsimp [laps]
  omega

private theorem cofactor_eq (t : ℕ) : 8*cofactor t = 13*3^(20*t+9)+1 := by
  have ht : 3^(20*t+9) ≡ 3 [MOD 16] := by
    rw [pow_add, pow_mul]
    have ha : 3^20 ≡ 1 [MOD 16] := by decide
    have hb : 3^9 ≡ 3 [MOD 16] := by decide
    simpa using (ha.pow t).mul hb
  have hm := (ht.mul_left 13).add_right 1
  change (13*3^(20*t+9)+1)%16 = 8 at hm
  dsimp [cofactor]
  omega

theorem cofactor_odd (t : ℕ) : cofactor t % 2 = 1 := by
  have ht : 3^(20*t+9) ≡ 3 [MOD 16] := by
    rw [pow_add, pow_mul]
    have ha : 3^20 ≡ 1 [MOD 16] := by decide
    have hb : 3^9 ≡ 3 [MOD 16] := by decide
    simpa using (ha.pow t).mul hb
  have hm := (ht.mul_left 13).add_right 1
  change (13*3^(20*t+9)+1)%16 = 8 at hm
  dsimp [cofactor]
  omega

private theorem jump_power (n : ℕ) :
    ∃ a : ℕ, a % 2 = 1 ∧ 3^(20*2^n) = 1+2^(n+4)*a := by
  induction n with
  | zero => exact ⟨(3^20-1)/16,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨a,odd,eq⟩ := ih
    refine ⟨a+2^(n+3)*a^2, ?_, ?_⟩
    · rw [show 2^(n+3)*a^2 = 2*(2^(n+2)*a^2) by ring]
      omega
    · rw [show 20*2^(n+1) = (20*2^n)*2 by ring, pow_mul, eq]
      simp only [pow_add]
      ring

private theorem power_period (n : ℕ) :
    ∃ a : ℕ, 3^(2^(n+1)) = 1+2^(n+2)*a := by
  induction n with
  | zero => exact ⟨2,by decide⟩
  | succ n ih =>
    obtain ⟨a,eq⟩ := ih
    refine ⟨a+2^(n+1)*a^2,?_⟩
    rw [show 2^(n+1+1) = 2^(n+1)*2 by ring, pow_mul, eq]
    simp only [pow_add]
    ring

private theorem exponent_jump {t n a : ℕ} (ha : 3^(20*2^n) = 1+2^(n+4)*a) :
    ∃ b, 7*laps (t+2^n)+7 = (7*laps t+7)+2^(n+4)*b := by
  have ht : height (t+2^n) = height t+2^(n+4)*(height t*a) := by
    rw [height, show 20*(t+2^n)+8 = (20*t+8)+(20*2^n) by ring, pow_add, ha]
    unfold height
    ring
  have ht' := phase (t+2^n)
  have ht₀ := phase t
  have hl : laps t ≤ laps (t+2^n) := by omega
  have dvd : 2^(n+4) ∣ 11*(laps (t+2^n)-laps t) := ⟨height t*a,by omega⟩
  have coprime : Nat.Coprime (2^(n+4)) 11 := (by decide : Nat.Coprime 2 11).pow_left _
  obtain ⟨v, hv⟩ := coprime.dvd_of_dvd_mul_left dvd
  refine ⟨7*v,?_⟩
  rw [← mul_assoc, mul_comm (2^(n+4)) 7, mul_assoc, ← hv]
  omega

private theorem cofactor_jump {t n a : ℕ} (ha : 3^(20*2^n) = 1+2^(n+4)*a) :
    cofactor (t+2^n) = cofactor t+2^(n+1)*(13*3^(20*t+9)*a) := by
  have ht := cofactor_eq (t+2^n)
  rw [show 20*(t+2^n)+9 = (20*t+9)+(20*2^n) by ring, pow_add, ha] at ht
  have ht₀ := cofactor_eq t
  have ht₁ : 13*(3^(20*t+9)*(1+2^(n+4)*a))+1 =
      (13*3^(20*t+9)+1)+8*(2^(n+1)*(13*3^(20*t+9)*a)) := by
    rw [show n+4 = (n+1)+3 by omega, pow_add]
    norm_num
    ring
  rw [ht₁, ← ht₀] at ht
  omega

/-- The query's next binary digit flips when `2^n` is added to its exponent index. -/
theorem coefficient_jump (t n : ℕ) :
    coefficient (t+2^n) ≡ coefficient t+2^(n+1) [MOD 2^(n+2)] := by
  obtain ⟨a, hOdd, ha⟩ := jump_power n
  obtain ⟨b, hb⟩ := exponent_jump (t := t) ha
  obtain ⟨p, hp⟩ := power_period n
  have hm : 3^(2^(n+1)) ≡ 1 [MOD 2^(n+2)] := by
    rw [hp]
    simp [Nat.ModEq]
  have hPower : 3^(7*laps (t+2^n)+7) ≡ 3^(7*laps t+7) [MOD 2^(n+2)] := by
    rw [hb, pow_add (3 : ℕ), show 2^(n+4)*b = 2^(n+1)*(8*b) by rw [show n+4 = n+1+3 by omega, pow_add]; norm_num; ring,
      pow_mul]
    simpa using (hm.pow (8*b)).mul_left (3^(7*laps t+7))
  have hA : 13*3^(20*t+9)*a ≡ 1 [MOD 2] := by
    have ha : a ≡ 1 [MOD 2] := hOdd
    simpa using ((by decide : 13 ≡ 1 [MOD 2]).mul
      ((by decide : 3 ≡ 1 [MOD 2]).pow (20*t+9))).mul ha
  have hV : cofactor (t+2^n) ≡ cofactor t+2^(n+1) [MOD 2^(n+2)] := by
    rw [cofactor_jump (t := t) ha, show 2^(n+2) = 2^(n+1)*2 by ring]
    simpa using (hA.mul_left' (2^(n+1))).add_left (cofactor t)
  have hE : 3^(7*laps t+7) ≡ 1 [MOD 2] := by
    simpa using (by decide : 3 ≡ 1 [MOD 2]).pow (7*laps t+7)
  unfold coefficient
  refine (hPower.mul hV).trans ?_
  rw [mul_add, show 2^(n+2) = 2^(n+1)*2 by ring, mul_comm (3^(7*laps t+7)) (2^(n+1))]
  simpa using (hE.mul_left' (2^(n+1))).add_left (3^(7*laps t+7)*cofactor t)

private theorem coefficient_odd (t : ℕ) : coefficient t ≡ 1 [MOD 2] := by
  have hu : cofactor t ≡ 1 [MOD 2] := cofactor_odd t
  simpa [coefficient] using ((by decide : 3 ≡ 1 [MOD 2]).pow (7*laps t+7)).mul hu

/-- Every odd binary residue is realized cofinally on the canonical phase-nine ray. -/
theorem cofinal_odd_residue (n a bound : ℕ) (odd : a % 2 = 1) :
    ∃ t ≥ bound, coefficient t ≡ a [MOD 2^(n+1)] := by
  induction n generalizing bound with
  | zero => exact ⟨bound,le_rfl,(coefficient_odd bound).trans odd.symm⟩
  | succ n ih =>
    obtain ⟨t, ht, eq⟩ := ih bound
    by_cases high : coefficient t ≡ a [MOD 2^(n+1+1)]
    · exact ⟨t,ht,high⟩
    · refine ⟨t+2^n,ht.trans (Nat.le_add_right _ _),(coefficient_jump t n).trans ?_⟩
      let m := 2^(n+1)
      have hp : 0 < m := by positivity
      have hm : 2^(n+1+1) = 2*m := by dsimp [m]; ring
      change coefficient t % m = a % m at eq
      change coefficient t % (2^(n+1+1)) ≠ a % (2^(n+1+1)) at high
      change (coefficient t+m) % (2^(n+2)) = a % (2^(n+2))
      simp only [hm] at high ⊢
      let x := coefficient t % (2*m)
      let y := a % (2*m)
      have hdiv : m ∣ 2*m := ⟨2,by ring⟩
      have hx : x < 2*m := Nat.mod_lt _ (by omega)
      have hy : y < 2*m := Nat.mod_lt _ (by omega)
      have low : x % m = y % m := by
        dsimp [x,y]
        rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv, eq]
      have hshift : (coefficient t+m) % (2*m) = (x+m) % (2*m) := by
        dsimp [x]
        conv_lhs => rw [Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [hshift]
      change x ≠ y at high
      change (x+m) % (2*m) = y
      have dx := Nat.mod_add_div x m
      have dy := Nat.mod_add_div y m
      have dxlt : x/m < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using hx)
      have dylt : y/m < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using hy)
      have dx01 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp dxlt)
      have dy01 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp dylt)
      rcases dx01 with ha | ha <;> rcases dy01 with hb | hb <;>
        simp only [ha,hb,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at dx dy <;>
        first
        | omega
        | rw [Nat.mod_eq_of_lt (by omega : x+m < 2*m)]; omega
        | rw [show x+m = (x-m)+2*m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x-m < 2*m)]; omega

#print axioms phase
#print axioms coefficient_jump
#print axioms cofinal_odd_residue

end CollatzConjecture.CanonicalPhaseNinePrecision

/-!
The phase-nine exit at coefficient 13 modulo 16 has a second signed window.
Two affordable positive donors pay the towers three and four exponents
below its exit. At the original sparse rank the remaining upper comparison
is with one of these paid towers. No comparison on the top tower is assumed
in either donor identity.
-/

namespace CollatzConjecture.PhaseNineTowerRelay

open Function TriplingPhysicalBitHorizonWords

/-- The phase-nine signed exit. Shift to the −17 phase for the complete laps. -/
theorem first_exit {B k v : ℕ} (hv : 0 < v) (shape : B+6 = 2^(11*k+9)*v) :
    shortcutStep^[11*k+9] (9*B-1) = 3^(7*k+7)*v-25 := by
  let z := 2048^k*(2*v)
  have hz : 0 < z := by dsimp [z]; positivity
  have hB : B+6 = 256*z := by
    rw [shape, pow_add, pow_mul]
    dsimp [z]
    norm_num
    ring
  have front : shortcutStep^[8] (9*B-1) = 729*z-17 := by
    let letters := [true,false,true,true,true,false,false,false]
    have route : Route letters (9*B-1) (729*z-17) := by
      apply (route_iff ..).mpr
      norm_num [letters, odds, offset]
      omega
    exact (itinerary route).1
  have middle : shortcutStep^[11*k] (729*z-17) = 2*(3^(7*k+6)*v)-17 := by
    rw [show 729*z = 2048^k*(1458*v) by dsimp [z]; ring,
      shortcutIterate_minusSeventeenBlocks _ _ (by positivity), pow_add, pow_mul]
    norm_num
    ring_nf
  have hbig : 9 ≤ 3^(7*k+6)*v := by
    have hp : (3:ℕ)^6 ≤ 3^(7*k+6) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide : 9 ≤ (3:ℕ)^6).trans (hp.trans (Nat.le_mul_of_pos_right _ hv))
  have finish : shortcutStep (2*(3^(7*k+6)*v)-17) = 3^(7*k+7)*v-25 := by
    have route : Route [true] (2*(3^(7*k+6)*v)-17) (3^(7*k+7)*v-25) := by
      apply (route_iff ..).mpr
      rw [show 7*k+7 = (7*k+6)+1 by omega, pow_succ]
      norm_num [odds, offset]
      rw [show 3^(7*k+6)*3*v = 3*(3^(7*k+6)*v) by ring]
      omega
    exact (itinerary route).1
  rw [show 11*k+9 = 1+(11*k+8) by omega, iterate_add_apply, iterate_add_apply,
    front, middle]
  exact finish

private theorem odd_ride (h w : ℕ) (hw : 0 < w) :
    shortcutStep^[h] (2^h*w-1) = 3^h*w-1 := by
  have data (j : ℕ) : odds (List.replicate j true) = j ∧
      offset (List.replicate j true)+2^j = 3^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [List.replicate_succ, odds, offset, ih.1, pow_succ (2 : ℕ), pow_succ (3 : ℕ)]
      exact ⟨rfl, by omega⟩
  have hl : 0 < 2^h*w := by positivity
  have hr : 0 < 3^h*w := by positivity
  have path : Route (List.replicate h true) (2^h*w-1) (3^h*w-1) := by
    apply (route_iff ..).mpr
    rw [List.length_replicate, (data h).1, Nat.mul_sub, Nat.mul_sub,
      show 2^h*(3^h*w) = 3^h*(2^h*w) by ring, mul_one, mul_one]
    have hs := (data h).2
    have hb : 2^h ≤ 3^h*(2^h*w) := by
      calc 2^h ≤ 2^h*w := Nat.le_mul_of_pos_right _ hw
           _ ≤ 3^h*(2^h*w) := Nat.le_mul_of_pos_left _ (by positivity)
    have ha : 3^h ≤ 3^h*(2^h*w) := Nat.le_mul_of_pos_right _ hl
    omega
  simpa only [List.length_replicate] using (itinerary path).1

private theorem second_departure {C h w : ℕ} (large : 25 ≤ C) (hw : 0 < w)
    (split : 3*C = 55+2^(h+4)*w) : shortcutStep^[4] (C-25) = 2^h*w-1 := by
  let letters := [false,false,true,false]
  have front : 1 ≤ 2^h*w := (show 0 < 2^h*w by positivity)
  rw [pow_add] at split
  norm_num only [Nat.reducePow] at split
  have route : Route letters (C-25) (2^h*w-1) := by
    apply (route_iff ..).mpr
    norm_num [letters, odds, offset]
    rw [show 2^h*16*w = 16*(2^h*w) by ring] at split
    omega
  exact (itinerary route).1

/-- The upper arm after both windows. The formula works at every run length. -/
theorem second_exit {B k v h w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (shape : B+6 = 2^(11*k+9)*v)
    (split : 3*(3^(7*k+7)*v) = 55+2^(h+4)*w) :
    shortcutStep^[11*k+9+(h+4)] (9*B-1) = 3^h*w-1 := by
  have large : 25 ≤ 3^(7*k+7)*v := by
    have hp : (3:ℕ)^7 ≤ 3^(7*k+7) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide : 25 ≤ (3:ℕ)^7).trans (hp.trans (Nat.le_mul_of_pos_right _ hv))
  rw [show 11*k+9+(h+4) = h+(4+(11*k+9)) by omega, iterate_add_apply,
    iterate_add_apply, first_exit hv shape, second_departure large hw split,
    odd_ride _ _ hw]

private theorem seven_checkpoint {Z W : ℕ} (_hZ : 10 < Z) (hW : 0 < W)
    (split : 27*Z = 55+256*W) : shortcutStep^[8] (Z-7) = 3*W-1 := by
  let letters := [false,true,true,true,false,true,false,false]
  have route : Route letters (Z-7) (3*W-1) := by
    apply (route_iff ..).mpr
    norm_num [letters, odds, offset]
    omega
  exact (itinerary route).1

private theorem ten_checkpoint {Z W : ℕ} (_hZ : 10 < Z) (hW : 0 < W)
    (split : 27*Z = 55+512*W) : shortcutStep^[9] (Z-10) = 3*W-1 := by
  let letters := [true,true,false,true,false,false,true,false,false]
  have route : Route letters (Z-10) (3*W-1) := by
    apply (route_iff ..).mpr
    norm_num [letters, odds, offset]
    omega
  exact (itinerary route).1

/-- Every cofactor with the second window of length at least five has
priced receipts for both smaller towers. Neither receipt uses a purchase. -/
theorem paid_towers {B k v h w : ℕ} (hk : 37 ≤ k) (hv : 10 < v) (hh : 5 ≤ h) (hw : 0 < w)
    (shape : B+6 = 2^(11*k+9)*v)
    (split : 3*(3^(7*k+7)*v) = 55+2^(h+4)*w) :
    ∃ r y₇ y₁₀,
      r = (7*k+5)/2 ∧ 0 < y₇ ∧ 196609*y₇ ≤ B ∧ 0 < y₁₀ ∧ 196609*y₁₀ ≤ B ∧
      shortcutStep^[3*r+(h+4)] y₇ = 3^(h-3)*w-1 ∧
      shortcutStep^[3*r+(h+4)] y₁₀ = 3^(h-4)*w-1 := by
  let r := (7*k+5)/2
  let d := (7*k+5)%2
  let u := 3^d*v
  let X := 2^(3*r)*u
  let Z := 3^(7*k+5)*v
  have hd : d < 2 := by dsimp [d]; omega
  have hr : 2*r+d = 7*k+5 := by dsimp [r,d]; omega
  have clock : 3*r+20 ≤ 11*k+9 := by omega
  have hu : 10 < u := hv.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hX : 10 < X := hu.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hZ : 10 < Z := hv.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have scale : 3^(2*r)*u = Z := by dsimp only [u,Z]; rw [← mul_assoc, ← pow_add, hr]
  have quote : 196609*X ≤ B+6 := by
    have hd3 : (3:ℕ)^d ≤ 3 := calc
      _ ≤ (3:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by decide
    calc
      196609*X = (196609*3^d)*(2^(3*r)*v) := by dsimp [X,u]; ring
      _ ≤ 2^20*(2^(3*r)*v) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(3*r+20)*v := by rw [pow_add]; ring
      _ ≤ 2^(11*k+9)*v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) clock)
      _ = B+6 := shape.symm
  have fee (m : ℕ) (hm : 0 < m) : 196609*(X-m) ≤ B := by
    rw [Nat.mul_sub]
    omega
  have hform : 27*Z = 55+2^(h+4)*w := by
    rw [← split, show 7*k+7 = (7*k+5)+2 by omega, pow_add]
    dsimp [Z]
    norm_num
    ring
  have f₇ : shortcutStep^[8] (Z-7) = 2^(h-4)*(3*w)-1 := by
    have hf : 27*Z = 55+256*(2^(h-4)*w) := by
      rw [hform, show h+4 = (h-4)+8 by omega, pow_add]
      norm_num
      ring
    simpa only [show 3*(2^(h-4)*w) = 2^(h-4)*(3*w) by ring] using
      seven_checkpoint hZ (by positivity) hf
  have f₁₀ : shortcutStep^[9] (Z-10) = 2^(h-5)*(3*w)-1 := by
    have hf : 27*Z = 55+512*(2^(h-5)*w) := by
      rw [hform, show h+4 = (h-5)+9 by omega, pow_add]
      norm_num
      ring
    simpa only [show 3*(2^(h-5)*w) = 2^(h-5)*(3*w) by ring] using
      ten_checkpoint hZ (by positivity) hf
  have cycle₇ := UpperSignedExitRelay.cycleIterate (u := u) (m := 7)
      (Or.inr (Or.inl rfl)) (by omega) r
  have cycle₁₀ := UpperSignedExitRelay.cycleIterate (u := u) (m := 10)
      (Or.inr (Or.inr rfl)) hu r
  change shortcutStep^[3*r] (X-7) = _ at cycle₇
  change shortcutStep^[3*r] (X-10) = _ at cycle₁₀
  rw [scale] at cycle₇ cycle₁₀
  refine ⟨r,X-7,X-10,rfl,by omega,fee 7 (by decide),by omega,fee 10 (by decide),?_,?_⟩
  · rw [show 3*r+(h+4) = (h-4)+(8+3*r) by omega, iterate_add_apply,
      iterate_add_apply, cycle₇, f₇, odd_ride _ _ (by omega),
      show h-3 = (h-4)+1 by omega, pow_succ]
    ring_nf
  · rw [show 3*r+(h+4) = (h-5)+(9+3*r) by omega, iterate_add_apply,
      iterate_add_apply, cycle₁₀, f₁₀, odd_ride _ _ (by omega),
      show h-4 = (h-5)+1 by omega, pow_succ]
    ring_nf

#print axioms first_exit
#print axioms second_exit
#print axioms paid_towers

end CollatzConjecture.PhaseNineTowerRelay


/-!
The phase-nine exit at coefficient 13 modulo 16 has a second signed window.
Two affordable positive donors pay the towers three and four exponents
below its exit. At the original sparse rank the remaining upper comparison
is with one of these paid towers. No comparison on the top tower is assumed
in either donor identity.
-/

namespace CollatzConjecture.PhaseNineTowerRelay

open Function

/-- With a lower receipt the comparison on every phase-nine departure in
this class is the single label at its second exit. -/
theorem comparison_iff_exit {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B k v h w : ℕ} (wallet : ∀ x, 0 < x → 196609*x ≤ B → (P x ↔ P 1))
    (residue : B % 16 = 10)
    (depth : 3^196 ∣ B+8) (hv : 0 < v) (hw : 0 < w)
    (shape : B+6 = 2^(11*k+9)*v) (split : 3*(3^(7*k+7)*v) = 55+2^(h+4)*w) :
    (P B ↔ P (9*B-1)) ↔ (P (3^h*w-1) ↔ P 1) := by
  have label := MinusEightLowerArmWallet.lower_pays hp B residue depth wallet
  have upp := MinusEightLowerArmWallet.label_iter hp (11*k+9+(h+4)) (9*B-1)
  rw [second_exit hv hw shape split] at upp
  exact ⟨fun b => upp.symm.trans (b.symm.trans label),
    fun t => label.trans (t.symm.trans upp.symm)⟩

/-- The two priced donors pay this whole adjacent pair of smaller towers. -/
theorem paid_tower_comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B k v h w : ℕ} (wallet : ∀ x, 0 < x → 196609*x ≤ B → (P x ↔ P 1))
    (hk : 37 ≤ k) (hv : 10 < v) (hh : 5 ≤ h) (hw : 0 < w)
    (shape : B+6 = 2^(11*k+9)*v) (split : 3*(3^(7*k+7)*v) = 55+2^(h+4)*w) :
    P (3^(h-4)*w-1) ↔ P (3^(h-3)*w-1) := by
  obtain ⟨r,y₇,y₁₀,_,p₇,fee₇,p₁₀,fee₁₀,route₇,route₁₀⟩ := paid_towers hk hv hh hw shape split
  have low := MinusEightLowerArmWallet.label_iter hp (3*r+(h+4)) y₁₀
  have high := MinusEightLowerArmWallet.label_iter hp (3*r+(h+4)) y₇
  rw [route₁₀] at low
  rw [route₇] at high
  exact low.symm.trans ((wallet y₁₀ p₁₀ fee₁₀).trans ((wallet y₇ p₇ fee₇).symm.trans high))

/-- At deeper second windows the comparison can use the paid tower at
exponent `h-3` in place of the label at 1. -/
theorem comparison_iff_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B k v h w : ℕ} (wallet : ∀ x, 0 < x → 196609*x ≤ B → (P x ↔ P 1))
    (residue : B % 16 = 10)
    (depth : 3^196 ∣ B+8) (hk : 37 ≤ k) (hv : 10 < v) (hh : 5 ≤ h) (hw : 0 < w)
    (shape : B+6 = 2^(11*k+9)*v) (split : 3*(3^(7*k+7)*v) = 55+2^(h+4)*w) :
    (P B ↔ P (9*B-1)) ↔ (P (3^(h-3)*w-1) ↔ P (3^h*w-1)) := by
  obtain ⟨r,y₇,_,_,p₇,fee₇,_,_,route₇,_⟩ := paid_towers hk hv hh hw shape split
  have l₇ := MinusEightLowerArmWallet.label_iter hp (3*r+(h+4)) y₇
  rw [route₇] at l₇
  have label := l₇.symm.trans (wallet y₇ p₇ fee₇)
  rw [comparison_iff_exit hp wallet residue depth (Nat.lt_trans (by decide : 0 < 10) hv) hw shape split]
  exact ⟨fun h => label.trans h.symm, fun h => h.symm.trans label⟩

#print axioms comparison_iff_exit
#print axioms paid_tower_comparison
#print axioms comparison_iff_tower

end CollatzConjecture.PhaseNineTowerRelay
