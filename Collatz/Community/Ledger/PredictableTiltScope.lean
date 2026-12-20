import Collatz.Community.Ledger.PredictableTilt

/-!
# Exact scope of the signed certificate at a single fixed K

The last halved right start is 2^(K+1)-1 when K is positive.
Use 2 as the base of the shell induction. The aggregate signed
test with its original range and threshold is equivalent to
arrival throughout [1,2^(K+1)].
-/
namespace CollatzConjecture.PredictableTilt.Sharp
open Function Finset
local notation "T" => shortcutStep

theorem double_three {B i j : ℕ} (hi : 3 ≤ i) (prev : Fast (2*B) (i-2))
    (step : ∀ n < B, T^[i] (8*n+5) ≤ 2 → T^[16*i] (8*n+6) ≤ 2)
    (b : 4*j+3 ≤ 4*B) : T^[16*i-1] (4*j+3) ≤ 2 := by
  have u : T^[i] (8*j+5) ≤ 2 := by
    rw [shell_clock i j hi]
    exact prev _ (by omega) (by omega)
  have v := step j (by omega) u
  rw [show 16*i=16*i-1+1 by omega,iterate_succ_apply,
    show 8*j+6=2*(4*j+3) by omega,shortcutStep_two_mul] at v
  exact v

/-- Each remaining descent spends at most two steps per unit of decrease. -/
theorem double_bound {B i : ℕ} (_hb : 0 < B) (hi : 3 ≤ i) (prev : Fast (2*B) (i-2))
    (step : ∀ n < B, T^[i] (8*n+5) ≤ 2 → T^[16*i] (8*n+6) ≤ 2) :
    Fast (4*B) (16*i+8*B) := by
  have bound (n : ℕ) (p : 0<n) (b : n ≤ 4*B) : T^[16*i+2*n] n ≤ 2 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n ≤ 2*B
      · exact shell_keep (prev n p small) (by omega)
      by_cases even : n%2=0
      · obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero even
        apply shell_keep (a:=i-2+1) _ (by omega)
        rw [iterate_succ_apply,shortcutStep_two_mul]
        exact prev _ (by omega) (by omega)
      by_cases three : n%4=3
      · obtain ⟨j,rfl⟩ : ∃ j, n=4*j+3 := ⟨n/4,by omega⟩
        exact shell_keep (double_three hi prev step b) (by omega)
      obtain ⟨j,rfl⟩ : ∃ j, n=4*j+1 := ⟨n/4,by omega⟩
      have drop : T^[2] (4*j+1) = 3*j+1 := by
        rw [iterate_succ_apply,shortcutStep_of_mod_two_eq_one (by omega),
          show (3*(4*j+1)+1)/2=2*(3*j+1) by omega,
          iterate_one,shortcutStep_two_mul]
      apply shell_keep (a:=16*i+2*(3*j+1)+2) _ (by omega)
      rw [iterate_add_apply,drop]
      exact ih _ (by omega) (by omega) (by omega)
  exact fun n p b => shell_keep (bound n p b) (by omega)

theorem double_shell {B i : ℕ} (hb : 0 < B) (hi : B+4 ≤ i) (prev : Fast (2*B) (i-2))
    (step : ∀ n < B, T^[i] (8*n+5) ≤ 2 → T^[16*i] (8*n+6) ≤ 2) :
    Fast (4*B) (32*i-2) :=
  fun n p b => shell_keep (double_bound hb (show 3 ≤ i by omega) prev step n p b) (by omega)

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
theorem doubled {K b : ℕ} (hb : 64*(K+1) ≤ b) (hs : signed K b < 1/2) :
    Fast (2*2^K) (date b K-2) := by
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
  suffices ∀ j ≤ K, Fast (2*2^j) (date b j-2) from this _ le_rfl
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
      pow_succ',show 2*(2*2^j)=4*2^j by ring]
    exact double_shell two (by omega) (ih (by omega)) (step j (by omega))


def interval (K : ℕ) : Prop := ∀ n, 0 < n → n ≤ 2^(K+1) → ReachesOne n

def cert (K : ℕ) : Prop := ∃ b, 64*(K+1) ≤ b ∧ signed K b < 1/2

theorem eventual {K : ℕ} (h : interval K) : ∃ t, ∀ b ≥ t, signed K b ≤ 0 := by
  have init (n : ℕ) : ∃ t, ∀ b ≥ t, 4*n+3 ≤ 2^(K+1) → T^[b] (8*n+6) ≤ 2 := by
    by_cases a : 4*n+3 ≤ 2^(K+1)
    · have z := h (4*n+3) (by omega) a
      have h' : ReachesOne (8*n+6) := by
        rw [reachesOne_shortcutStep (8*n+6),show 8*n+6=2*(4*n+3) by omega,
          shortcutStep_two_mul]
        exact z
      obtain ⟨t,ht⟩ := reached_fast h'
      exact ⟨t,fun b hb _ => ht b hb⟩
    · exact ⟨0,fun _ _ s => (a s).elim⟩
  choose d hd using init
  refine ⟨2 + (range (2^K)).sup d, fun b hb => ?_⟩
  refine sum_nonpos fun j hj => sum_nonpos fun n hn => ?_
  have exp := Nat.pow_le_pow_right (by decide : 0<2)
    (show j+1 ≤ K from mem_range.mp hj)
  rw [pow_succ] at exp
  have hn' := mem_range.mp hn
  have nd : n ∈ range (2^K) := mem_range.mpr (by omega)
  have bd := le_sup (f:=d) nd
  have base := date_le b j
  unfold row
  split
  · exact arrived_flux (hd n _ (by omega) (by rw [pow_succ]; omega)) (by omega)
  · exact le_rfl

theorem fixed_iff (K : ℕ) : cert K ↔ interval K := by
  constructor
  · rintro ⟨b,hb,hs⟩ n hn hl
    rw [pow_succ'] at hl
    have ht := doubled hb hs n hn hl
    have hp := shortcutIterate_pos hn (date b K-2)
    apply (reachesOne_shortcutIterate (date b K-2) n).mpr
    rcases (show T^[date b K-2] n = 1 ∨ T^[date b K-2] n = 2 by omega) with a|a
    · rw [a]; exact reachesOne_one
    · rw [a,reachesOne_shortcutStep 2,shortcutStep_two]; exact reachesOne_one
  · intro h
    obtain ⟨t,ht⟩ := eventual h
    exact ⟨t+64*(K+1),by omega,lt_of_le_of_lt (ht _ (by omega)) (by norm_num)⟩

theorem antitone {j K : ℕ} (hj : j ≤ K) (h : cert K) : cert j := by
  rw [fixed_iff] at h ⊢
  exact fun n hp hm => h n hp (hm.trans (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms doubled
#print axioms fixed_iff
#print axioms antitone
end CollatzConjecture.PredictableTilt.Sharp
