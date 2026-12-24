import Collatz.Community.Ledger.ShortcutBasics

/-!
# A finite arrival certificate from one predictable signed sum

Use date b j = b·32^j on n < 2^j. Turn on a row only if the left
physical arm 8n+5 has reached {1,2} by that date. Multiply successive
parity signs on the right arm 8n+6 by a rational function of the
preceding parities. All row weights are chosen before the current bit.

certificate turns an absolute half-unit bound on the total into a
deterministic arrival time on the whole interval [1,2^K].
collatz_iff_signed gives both directions. Obtaining that bound for every
K is open. No independence, pair transport or density hypotheses occur.
-/

namespace CollatzConjecture.PredictableTilt

open Function Finset

def pot (i y s : ℕ) : ℚ :=
  ((8 : ℚ) / 7) ^ (shortcutOddCount s y) * ((15 : ℚ) / 14) ^ (15 * i - s) /
    (((8 : ℚ) / 7) ^ (8 * i))

def flux (i y : ℕ) : ℚ :=
  ∑ s ∈ range (15 * i),
    pot i y s * (2 * (((shortcutStep^[s] y) % 2 : ℕ) : ℚ) - 1) / 15

private theorem pot_step (i y s : ℕ) (hs : s < 15 * i) :
    pot i y s * (2 * (((shortcutStep^[s] y) % 2 : ℕ) : ℚ) - 1) / 15 =
    pot i y (s + 1) - pot i y s := by
  unfold pot
  rw [shortcutOddCount_succ_last, show 15 * i - s = 15 * i - (s + 1) + 1 by omega,
    pow_succ _ (15 * i - (s + 1))]
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[s] y) with h | h <;> rw [h] <;>
    push_cast <;> ring

theorem flux_eq (i y : ℕ) :
    flux i y = ((8 : ℚ) / 7) ^ (shortcutOddCount (15 * i) y) / (((8 : ℚ) / 7) ^ (8 * i)) -
      (((15 : ℚ) / 14) ^ 15 / ((8 : ℚ) / 7) ^ 8) ^ i := by
  unfold flux
  rw [sum_congr rfl (fun s hs => pot_step i y s (mem_range.mp hs)), sum_range_sub]
  rw [div_pow (((15 : ℚ) / 14) ^ 15) (((8 : ℚ) / 7) ^ 8), ← pow_mul, ← pow_mul]
  simp only [pot, Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, shortcutOddCount, one_mul]

end CollatzConjecture.PredictableTilt

namespace CollatzConjecture.PredictableTilt
open Function

private theorem odd_count_bound (k n : ℕ) : shortcutOddCount k n ≤ k := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [shortcutOddCount_succ_last]
    omega

/-- While the endpoint is outside the 1,2 cycle, every odd input is at
least three. Its shortcut numerator costs at most ten thirds times the input. -/
private theorem growth_outside {k n : ℕ} (hn : 0 < n) (high : 2 < shortcutStep^[k] n) :
    2^k * 3^(shortcutOddCount k n) * shortcutStep^[k] n ≤ 10^(shortcutOddCount k n)*n := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [iterate_succ_apply'] at high
    let y := shortcutStep^[k] n
    have hy : 2 < y := by
      change 2 < shortcutStep y at high
      have pos : 0 < y := shortcutIterate_pos hn _
      by_contra! low
      rcases (show y = 1 ∨ y = 2 by omega) with e | e <;>
        rw [e] at high <;> simp [shortcutStep_one,shortcutStep_two] at high
    have step : 2 * 3^(y%2) * shortcutStep y ≤ 10^(y%2) * y := by
      rcases Nat.mod_two_eq_zero_or_one y with e | e
      · rw [e,pow_zero,pow_zero,mul_one,one_mul,two_mul_shortcutStep_of_mod_two_eq_zero e]
      · have he := two_mul_shortcutStep_of_mod_two_eq_one e
        rw [e,pow_one,pow_one]
        omega
    rw [iterate_succ_apply',shortcutOddCount_succ_last,pow_succ,pow_add,pow_add]
    specialize ih hy
    calc
      _ = 2^k * 3^(shortcutOddCount k n) * (2 * 3^(y%2) * shortcutStep y) := by
        dsimp only [y]
        ring
      _ ≤ 2^k * 3^(shortcutOddCount k n) * (10^(y%2) * y) := Nat.mul_le_mul_left _ step
      _ = 10^(y%2) * (2^k * 3^(shortcutOddCount k n) * y) := by ring
      _ ≤ 10^(y%2) * (10^(shortcutOddCount k n)*n) := Nat.mul_le_mul_left _ ih
      _ = _ := by dsimp only [y]; ring

private theorem exponential_budget {i n : ℕ} (hi : 0 < i) (hb : n ≤ 2^(i/4)) :
    10^(9*i)*n < 2^(16*i)*3^(9*i) := by
  have small : n^4 ≤ 2^i := by
    have le := Nat.pow_le_pow_left hb 4
    rw [←pow_mul] at le
    exact le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have margin : (10^36*2 : ℕ) < 2^64*3^36 := by decide
  have lt : (10^(9*i)*n)^4 < (2^(16*i)*3^(9*i))^4 := by
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]
    rw [show 9*i*4 = 36*i by ring, show 16*i*4 = 64*i by ring]
    calc
      _ ≤ 10^(36*i)*2^i := Nat.mul_le_mul_left _ small
      _ = (10^36*2)^i := by rw [mul_pow,pow_mul]
      _ < (2^64*3^36)^i := Nat.pow_lt_pow_left margin hi.ne'
      _ = _ := by rw [mul_pow,pow_mul,pow_mul]
  exact lt_of_not_ge (fun h => lt.not_ge (Nat.pow_le_pow_left h _))

theorem low_hits {n i : ℕ} (hi : 0 < i) (hn : 0 < n) (hb : n ≤ 2^(i/4))
    (hc : shortcutOddCount (15*i) (shortcutStep^[i] n) < 8*i) :
    shortcutStep^[16*i] n ≤ 2 := by
  by_contra! high
  let c := shortcutOddCount (16*i) n
  have count : c ≤ 9*i := by
    dsimp only [c]
    rw [show 16*i = i+15*i by omega,shortcutOddCount_iterate_add]
    have := odd_count_bound i n
    omega
  have cost : 2^(16*i) * 3^c ≤ 10^c*n := by
    have bound := growth_outside hn high
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < shortcutStep^[16*i] n)).trans bound
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le count
  have bad := exponential_budget hi hb
  rw [hd,pow_add,pow_add] at bad
  apply bad.not_ge
  calc
    _ = (2^(16*i)*3^c)*3^d := by ring
    _ ≤ (10^c*n)*10^d := Nat.mul_le_mul cost (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ring

#print axioms low_hits
end CollatzConjecture.PredictableTilt

namespace CollatzConjecture.PredictableTilt
open Function
local notation "T" => shortcutStep

def Fast (B t : ℕ) : Prop := ∀ n : ℕ, 0 < n → n ≤ B → T^[t] n ≤ 2

/-- The interval [0,2] is forward invariant. -/
theorem shell_keep {x a b : ℕ} (hit : T^[a] x ≤ 2) (ab : a ≤ b) :
    T^[b] x ≤ 2 := by
  induction b,ab using Nat.le_induction with
  | base => exact hit
  | succ t _ ih =>
    rw [iterate_succ_apply']
    rcases (show T^[t] x=0 ∨ T^[t] x=1 ∨ T^[t] x=2 by omega) with e|e|e <;>
      rw [e] <;> decide

theorem shell_clock (i j : ℕ) (h : 3 ≤ i) :
    T^[i] (8*j+5) = T^[i-2] (2*j+1) := by
  have early : T^[3] (8*j+5) = T (2*j+1) := by
    rw [iterate_succ_apply,shortcutStep_of_mod_two_eq_one (by omega),
      show (3*(8*j+5)+1)/2=2^2*(3*j+2) by omega,
      shortcutIterate_two_pow_mul,shortcutStep_two_mul_add_one]
  conv => lhs; rw [show i=i-3+3 by omega,iterate_add_apply,early]
  rw [show i-2=i-3+1 by omega,iterate_succ_apply]

/-- The conditional tests pay for every residue 3 mod 4. -/
theorem shell_three {B i j : ℕ} (hi : 3 ≤ i) (prev : Fast B (i-2))
    (step : ∀ n < B, T^[i] (8*n+5) ≤ 2 → T^[16*i] (8*n+6) ≤ 2)
    (b : 4*j+3 ≤ 2*B) : T^[16*i-1] (4*j+3) ≤ 2 := by
  have u : T^[i] (8*j+5) ≤ 2 := by
    rw [shell_clock i j hi]
    exact prev _ (by omega) (by omega)
  have v := step j (by omega) u
  rw [show 16*i=16*i-1+1 by omega,iterate_succ_apply,
    show 8*j+6=2*(4*j+3) by omega,shortcutStep_two_mul] at v
  exact v

/-- Each remaining descent spends at most two steps per unit of decrease. -/
theorem shell_bound {B i : ℕ} (_hb : 0 < B) (hi : 3 ≤ i) (prev : Fast B (i-2))
    (step : ∀ n < B, T^[i] (8*n+5) ≤ 2 → T^[16*i] (8*n+6) ≤ 2) :
    Fast (2*B) (16*i+4*B) := by
  have bound (n : ℕ) (p : 0<n) (b : n ≤ 2*B) : T^[16*i+2*n] n ≤ 2 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n ≤ B
      · exact shell_keep (prev n p small) (by omega)
      by_cases even : n%2=0
      · obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero even
        apply shell_keep (a:=i-2+1) _ (by omega)
        rw [iterate_succ_apply,shortcutStep_two_mul]
        exact prev _ (by omega) (by omega)
      by_cases three : n%4=3
      · obtain ⟨j,rfl⟩ : ∃ j, n=4*j+3 := ⟨n/4,by omega⟩
        exact shell_keep (shell_three hi prev step b) (by omega)
      obtain ⟨j,rfl⟩ : ∃ j, n=4*j+1 := ⟨n/4,by omega⟩
      have drop : T^[2] (4*j+1) = 3*j+1 := by
        rw [iterate_succ_apply,shortcutStep_of_mod_two_eq_one (by omega),
          show (3*(4*j+1)+1)/2=2*(3*j+1) by omega,
          iterate_one,shortcutStep_two_mul]
      apply shell_keep (a:=16*i+2*(3*j+1)+2) _ (by omega)
      rw [iterate_add_apply,drop]
      exact ih _ (by omega) (by omega) (by omega)
  exact fun n p b => shell_keep (bound n p b) (by omega)

theorem shell {B i : ℕ} (hb : 0 < B) (hi : B+4 ≤ i) (prev : Fast B (i-2))
    (step : ∀ n < B, T^[i] (8*n+5) ≤ 2 → T^[16*i] (8*n+6) ≤ 2) :
    Fast (2*B) (32*i-2) :=
  fun n p b => shell_keep (shell_bound hb (show 3 ≤ i by omega) prev step n p b) (by omega)

#print axioms shell_bound
#print axioms shell
end CollatzConjecture.PredictableTilt

namespace CollatzConjecture.PredictableTilt

open Function

private theorem arr_count (s z : ℕ) (hz : z ≤ 2) :
    2 * shortcutOddCount s z + max z 1 ≤ s + 2 := by
  induction s generalizing z with
  | zero => simp only [shortcutOddCount]; omega
  | succ s ih =>
    rw [shortcutOddCount_succ_mod]
    have h : shortcutStep z ≤ 2 ∧ 2 * (z % 2) + max z 1 ≤ 1 + max (shortcutStep z) 1 := by
      rcases show z = 0 ∨ z = 1 ∨ z = 2 by omega with rfl | rfl | rfl <;> decide
    have := ih (shortcutStep z) h.1
    omega

private theorem arr_power {s c : ℕ} (hs : 30 ≤ s) (hc : 2 * c ≤ s + 1) :
    ((8 : ℚ) / 7) ^ c ≤ ((15 : ℚ) / 14) ^ s := by
  have hr : (8 : ℚ) / 7 ≤ (225 / 224 : ℚ) ^ s :=
    le_trans (show (8 : ℚ) / 7 ≤ (225 / 224 : ℚ) ^ 30 by norm_num)
      (pow_le_pow_right₀ (by norm_num) hs)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (((8 : ℚ) / 7) ^ c) ^ 2 = ((8 : ℚ) / 7) ^ (2 * c) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ ((8 : ℚ) / 7) ^ (s + 1) := pow_le_pow_right₀ (by norm_num) hc
    _ = ((8 : ℚ) / 7) ^ s * (8 / 7) := pow_succ _ _
    _ ≤ ((8 : ℚ) / 7) ^ s * (225 / 224) ^ s := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (((15 : ℚ) / 14) ^ s) ^ 2 := by
      rw [← mul_pow, show (8 : ℚ) / 7 * (225 / 224) = (15 / 14) ^ 2 by norm_num,
        ← pow_mul, Nat.mul_comm, pow_mul]

theorem arrived_flux {z i : ℕ} (hz : z ≤ 2) (hi : 2 ≤ i) : flux i z ≤ 0 := by
  rw [flux_eq, sub_nonpos, div_pow (((15 : ℚ) / 14) ^ 15) (((8 : ℚ) / 7) ^ 8),
    ← pow_mul, ← pow_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := arr_count (15 * i) z hz
  exact arr_power (by omega) (by omega)

theorem reached_fast {n : ℕ} (h : ReachesOne n) :
    ∃ b : ℕ, ∀ i ≥ b, shortcutStep^[i] n ≤ 2 := by
  obtain ⟨b, hb⟩ := (reachesOne_iff_shortcut n).mp h
  refine ⟨b, fun i hi => ?_⟩
  rw [← Nat.sub_add_cancel hi, iterate_add_apply, hb]
  have := shortcutIterate_one_eq_one_or_two (i - b)
  omega

end CollatzConjecture.PredictableTilt

namespace CollatzConjecture.PredictableTilt
open Function Finset

def date (b j : ℕ) : ℕ := b * 32^j

def row (i n : ℕ) : ℚ :=
  if shortcutStep^[i] (8*n+5) ≤ 2 then flux i (shortcutStep^[i] (8*n+6)) else 0

def signed (K b : ℕ) : ℚ :=
  ∑ j ∈ range K, ∑ n ∈ range (2^j), row (date b j) n

def fee (K : ℕ) : ℚ := (1/2 : ℚ)^(K+1)

private theorem fee_bound {K i : ℕ} (hi : 64*(K+1) ≤ i) :
    (((15 : ℚ)/14)^15 / ((8 : ℚ)/7)^8)^i ≤ fee K := by
  let r : ℚ := ((15 : ℚ)/14)^15 / ((8 : ℚ)/7)^8
  have hr : r ≤ 31/32 := by unfold r; norm_num
  have pos : 0 ≤ r := by unfold r; positivity
  calc
    r ^ i ≤ r ^ (64*(K+1)) :=
      pow_le_pow_of_le_one pos (hr.trans (by norm_num)) hi
    _ = (r^64)^(K+1) := pow_mul _ _ _
    _ ≤ fee K := pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ pos hr 64).trans (by norm_num)) _

private theorem date_le (b j : ℕ) : b ≤ date b j :=
  Nat.le_mul_of_pos_right b (by positivity)

private theorem date_bound {b : ℕ} (hb : 64 ≤ b) (j : ℕ) :
    64*2^j ≤ date b j :=
  Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide) _)

private theorem row_nn {K i : ℕ} (hi : 64*(K+1) ≤ i) (n : ℕ) :
    0 ≤ row i n + fee K := by
  unfold row
  split
  · rw [flux_eq]
    · have h := fee_bound hi
      have p : (0:ℚ) ≤ (8/7)^shortcutOddCount (15*i) (shortcutStep^[i] (8*n+6)) /
          ((8/7)^(8*i)) := by positivity
      linarith
  · unfold fee
    positivity

private theorem row_forces {K b j n : ℕ} (hb : 64*(K+1) ≤ b) (hn : n < 2^j)
    (small : row (date b j) n + fee K < 1)
    (left : shortcutStep^[date b j] (8*n+5) ≤ 2) :
    shortcutStep^[16*date b j] (8*n+6) ≤ 2 := by
  let i := date b j
  have hi : 64*(K+1) ≤ i := hb.trans (date_le _ _)
  have hb' : 64 * 2^j ≤ i := date_bound (by omega) _
  have sub : 8*n+6 ≤ 2^(i/4) := by
    have exp : j+3 ≤ i/4 := by have := Nat.lt_two_pow_self (n := j); omega
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) exp)
    rw [pow_add]
    omega
  apply low_hits (by omega : 0 < i) (by omega) sub
  by_contra! hot
  rw [row,ite_eq_left left,flux_eq] at small
  have bound : (1:ℚ) ≤ (8/7)^shortcutOddCount (15*i) (shortcutStep^[i] (8*n+6)) /
      ((8/7)^(8*i)) :=
    (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hot)
  change (8/7:ℚ)^shortcutOddCount (15*i) (shortcutStep^[i] (8*n+6)) /
    ((8/7)^(8*i)) - ((15/14)^15 / (8/7)^8)^i + fee K < 1 at small
  linarith only [small,bound,fee_bound hi]

private theorem fees (K : ℕ) : (∑ j ∈ range K, ∑ _n ∈ range (2^j), fee K) ≤ 1/2 := by
  have h (k : ℕ) : (∑ j ∈ range k, (2:ℚ)^j) + 1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; linarith
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← sum_mul]
  calc
    _ ≤ (2:ℚ)^K * fee K := mul_le_mul_of_nonneg_right (by linarith [h K])
      (by unfold fee; positivity)
    _ = 1/2 := by unfold fee; rw [pow_succ,← mul_assoc,← mul_pow]; norm_num

/-- An absolute half-unit bound certifies the complete interval. -/
theorem certificate {K b : ℕ} (hb : 64*(K+1) ≤ b) (hs : signed K b < 1/2) :
    Fast (2^K) (date b K-2) := by
  have nn (j n : ℕ) : 0 ≤ row (date b j) n + fee K :=
    row_nn (hb.trans (date_le _ _)) n
  have small : (∑ j ∈ range K, ∑ n ∈ range (2^j), (row (date b j) n + fee K)) < 1 := by
    simp only [sum_add_distrib]
    unfold signed at hs
    linarith only [fees K, hs]
  have step (j : ℕ) (hj : j < K) (n : ℕ) (hn : n < 2^j) :
      shortcutStep^[date b j] (8*n+5) ≤ 2 → shortcutStep^[16*date b j] (8*n+6) ≤ 2 := by
    apply row_forces hb hn
    have l := single_le_sum (f := fun n => row (date b j) n + fee K)
      (fun n _ => nn j n) (mem_range.mpr hn)
    have u := single_le_sum (f := fun k => ∑ a ∈ range (2^k), (row (date b k) a + fee K))
      (fun k _ => sum_nonneg fun a _ => nn k a) (mem_range.mpr hj)
    exact lt_of_le_of_lt (l.trans u) small
  suffices ∀ j ≤ K, Fast (2^j) (date b j-2) from this _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _ n hn hp
    rw [pow_zero] at hp
    exact shell_keep (a:=0) (by simpa only [iterate_zero_apply] using
      (show n ≤ 2 by omega)) (by omega)
  | succ j ih =>
    intro hj
    have bound := date_bound (b:=b) (by omega) j
    have two : 0 < 2^j := by positivity
    rw [show date b (j+1) = 32 * date b j by unfold date; rw [pow_succ]; ring,
      pow_succ']
    exact shell two (by omega) (ih (by omega)) (step j (by omega))

/-- Under universal arrival all sums are nonpositive for sufficiently late
initial dates, with the chosen interval held fixed. -/
theorem late (h : ∀ n : ℕ, 0 < n → ReachesOne n) (K : ℕ) :
    ∃ t : ℕ, ∀ b ≥ t, signed K b ≤ 0 := by
  choose d hd using fun n => reached_fast (h (8*n+6) (by omega))
  refine ⟨2 + (range (2^K)).sup d, fun b hb => ?_⟩
  refine sum_nonpos fun j hj => sum_nonpos fun n hn => ?_
  have hj' := mem_range.mp hj
  have nd : n ∈ range (2^K) :=
    mem_range.mpr (lt_of_lt_of_le (mem_range.mp hn)
      (Nat.pow_le_pow_right (by decide) hj'.le))
  have bd := le_sup (f:=d) nd
  have base := date_le b j
  unfold row
  split
  · exact arrived_flux (hd n _ (by omega)) (by omega)
  · exact le_rfl

theorem collatz_iff_signed :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      ∀ K : ℕ, ∃ b : ℕ, 64*(K+1) ≤ b ∧ signed K b < 1/2 := by
  constructor
  · intro h K
    obtain ⟨t,ht⟩ := late h K
    exact ⟨t+64*(K+1),by omega,lt_of_le_of_lt (ht _ (by omega)) (by norm_num)⟩
  · intro h n hn
    obtain ⟨b,hb,hs⟩ := h n
    have ht := certificate hb hs n hn (Nat.lt_two_pow_self (n:=n)).le
    have hp := shortcutIterate_pos hn (date b n-2)
    apply (reachesOne_shortcutIterate (date b n-2) n).mpr
    rcases (show shortcutStep^[date b n-2] n = 1 ∨ shortcutStep^[date b n-2] n = 2
        by omega) with a|a
    · rw [a]; exact reachesOne_one
    · rw [a,reachesOne_shortcutStep 2,shortcutStep_two]; exact reachesOne_one

#print axioms certificate
#print axioms collatz_iff_signed
end CollatzConjecture.PredictableTilt
