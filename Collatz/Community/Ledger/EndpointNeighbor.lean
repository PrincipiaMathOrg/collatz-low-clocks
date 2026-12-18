import Collatz.Community.Ledger.OptimalEndpoint
import Collatz.Community.Ledger.PairedWeightTest

/-!
At any positive source of sufficient size, localize every winning
arrival to the given endpoint. There is no premise about nonmerger,
the trajectory floor, or a bounded visiting clock.
-/
namespace CollatzConjecture.EndpointNeighbor
open Function Finset CommonContinuation ParityGainSum ExactArrival
open ReciprocalGainTransfer RivalReciprocal OptimalEndpoint TwoNeighborWinners
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 5000
set_option maxHeartbeats 1650000
noncomputable section

theorem trits {n h m j : ℕ} (hn : 0 < n)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j)
    (hc : 1 < ratio n h m j * (9/8)) : n%3 ≠ 2 ∧ n%9 ≠ 4 := by
  have exclude (a b : ℕ) (ha : 0 < a) (hd : 3^a ∣ 2^b*n+1)
      (hg : (9:ℝ)/8 ≤ 3^a/2^(a+b)) : False := by
    obtain ⟨v,hv,heq,hk⟩ := TernaryVisitForcing.visitor n a b hn ha hd
    have hh : shortcutStep^[j] m = shortcutStep^[a+b+h] v := by
      rw [← he,add_comm (a+b) h,iterate_add_apply,heq]
    have hu := (hw j le_rfl v _ hv hh).1
    have hp : gain (a+b+h) v = gain (a+b) v * gain h (shortcutStep^[a+b] v) := by
      rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
    rw [hp,heq,gain_formula (a+b),hk] at hu
    apply not_lt_of_ge _ hc
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (gain_pos _ _),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right hg (gain_pos _ _).le).trans hu
  constructor
  · intro h3
    exact exclude 1 0 (by omega) (by norm_num; omega) (by norm_num)
  · intro h9
    exact exclude 2 1 (by omega) (by norm_num; omega) (by norm_num)

theorem twos {x : ℕ} (h : ∀ i ≤ 2, 1 ≤ gain i x) : x%4=3 := by
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  by_cases ha : Even x
  · norm_num [gain,shortcutSlope,ha] at h1
  by_cases hb : Even (shortcutStep x)
  · norm_num [gain,shortcutSlope,ha,hb] at h2
  rw [shortcutStep,ite_eq_right ha,Nat.even_iff] at hb
  rw [Nat.even_iff] at ha
  omega

theorem budget {n h s b : ℕ} (hh : h = s+19*b) (hg : ∀ i ≤ h, 1 ≤ gain i n) :
    weight h n ≤ (5*(s:ℝ)+1)/6 + b*(1205/100:ℝ) := by
  have hs := OptimalEndpoint.scaled (n:=n) (h:=s) (a:=1) (fun i hi => hg i (by omega))
  rw [one_mul] at hs
  exact (PhaseNineteen.prefix_bound (s:=s) (b:=b)
    hh.le (fun i hi => hg i hi.le)).trans (add_le_add hs le_rfl)

def Rival (n h m j : ℕ) : Prop :=
  Neighbor n m ∧ h+1538 < j ∧ gain h n < gain j m ∧
    (∀ i ≤ h, 1 ≤ gain i n) ∧ (∀ i ≤ j, 1 ≤ gain i m) ∧
    4*(m:ℝ)+weight j m < 4*n+weight h n

theorem branches {n m : ℕ} (hn9 : n%3 ≠ 2 ∧ n%9 ≠ 4) (hm9 : m%3 ≠ 2 ∧ m%9 ≠ 4)
    (ht : m=n+4 ∨ m=n+8 ∨ m=n+12) : Neighbor n m := by
  unfold Neighbor
  rcases ht with rfl|rfl|rfl <;> omega

theorem classify {n h m j : ℕ} (hn : 2^20 ≤ n) (hh : 2 ≤ h) (hu : h ≤ 101)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    m < n ∨ (m=n ∧ j=h) ∨ Rival n h m j := by
  rcases lt_or_ge m n with hl|hl
  · exact Or.inl hl
  have hpos : 0 < n := by omega
  have hm : 0 < m := by omega
  have hs : (5*(h:ℝ)+1)*(1+1/25000) < 6*(4*n+1)*(1/25000:ℝ) := by
    linarith only [show (2:ℝ)^20 ≤ n by exact_mod_cast hn,
      show (h:ℝ) ≤ 101 by exact_mod_cast hu]
  have hp : (0:ℝ) < 1/25000 := by norm_num
  have hopt := hw j le_rfl n h hpos he.symm
  rcases eq_or_lt_of_le hopt.1 with heq|hgt
  · have hmn := le_antisymm (hopt.2 heq.ge) hl
    subst m
    exact Or.inr (Or.inl ⟨rfl,(equal_date he heq).symm⟩)
  obtain ⟨hgain,hdelay⟩ := OptimalEndpoint.necessary hpos hl he hw hp hs (short_gap n h (by omega))
  have hj := hdelay hgt
  have hg' : ∀ i ≤ j, 1 ≤ gain i m := by
    intro i hi
    have ht := (hw i hi _ 0 (positive_iter hm i) rfl).1
    simpa [gain,shortcutSlope] using ht
  have hn4 := twos (x:=n) (fun i hi => hgain i (by omega))
  have hm4 := twos (x:=m) (fun i hi => hg' i (by omega))
  have hn9 := trits hpos he hw ((OptimalEndpoint.close hpos hl he hw hp hs).trans_le
    (mul_le_mul_of_nonneg_left (by norm_num) (div_pos (gain_pos _ _) (gain_pos _ _)).le))
  have hm9 := trits hm (h:=j) rfl hw (by
    rw [ratio,div_self (gain_pos _ _).ne']
    norm_num)
  have hne := LongVisitorDetour.different (by omega) he hgt
  have hc := cheaper he hgt
  have hv := NineteenGains.unavoidable m j (by omega)
  have hcap : weight h n < 669/10 := by
    by_cases h6 : h ≤ 6
    · have hsmall := OptimalEndpoint.scaled (n:=n) (h:=h) (a:=1)
        (fun i hi => hgain i hi.le)
      linarith only [hsmall,show (h:ℝ) ≤ 6 by exact_mod_cast h6]
    have hb := PhaseNineteen.prefix_bound (x:=n) (h:=h) (s:=6) (b:=5)
      (by omega) (fun i hi => hgain i hi.le)
    have hsmall := OptimalEndpoint.scaled (n:=n) (h:=6) (a:=1)
      (fun i hi => hgain i (by omega))
    norm_num at hsmall hb
    linarith only [hsmall,hb]
  have hm16 : m < n+16 := by
    exact_mod_cast (show (m:ℝ) < n+16 by linarith only [hcap,hc,hv])
  refine Or.inr (Or.inr ⟨?_,hj,hgt,hgain,hg',hc⟩)
  have ht : m=n+4 ∨ m=n+8 ∨ m=n+12 := by omega
  exact branches hn9 hm9 ht

/-- Integer upper sum for all nonnegative-gain prefixes. The scale
parameter M may be chosen freely. The only approximation to log 2 / log 3
used here is the strict lower bound 306/485. -/
def ceilOdd (i : ℕ) := (306*i+484)/485

def upper (r M : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => upper r M i + 2^i*3^(M-max (ceilOdd i) (min r i))

theorem count_lb {i n : ℕ} (hh : 1 ≤ gain i n) :
    ceilOdd i ≤ shortcutOddCount i n := by
  have h1 : (3:ℕ)^306 ≤ 2^485 := by norm_num
  rw [gain_formula,le_div_iff₀ (by positivity),one_mul] at hh
  have h2 : (2:ℕ)^i ≤ 3^shortcutOddCount i n := by exact_mod_cast hh
  have hp : (3:ℕ)^(306*i) ≤ 3^(shortcutOddCount i n * 485) := by
    rw [pow_mul,pow_mul]
    apply le_trans (Nat.pow_le_pow_left h1 i)
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left h2 485
  have hk := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).mp hp
  unfold ceilOdd
  omega

theorem envelope {n h r : ℕ} (M : ℕ) (hd : 2^r ∣ n+1) (hg : ∀ i < h, 1 ≤ gain i n) :
    weight h n * 3^M ≤ (upper r M h:ℝ) := by
  induction h with
  | zero => simp [weight,upper]
  | succ i ih =>
    have hh := ih (fun a ha => hg a (by omega))
    have hk := count_lb (hg i (by omega))
    have hr := odd_mono (min_le_right r i) n
    rw [OddRunWinner.count_run (dvd_trans (pow_dvd_pow 2 (min_le_left r i)) hd)] at hr
    have hv : (3:ℝ)^M ≤ 3^(M-max (ceilOdd i) (min r i))*3^shortcutOddCount i n := by
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [odd_count_sum,sum_range_succ]
    rw [odd_count_sum] at hh
    rw [upper]
    push_cast
    rw [add_mul]
    apply add_le_add hh
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem cap {n h A : ℕ} (hg : ∀ i ≤ h, 1 ≤ gain i n)
    (hs : 10 * upper 0 64 h < A * 3^64) : weight h n < (A:ℝ)/10 := by
  have hh := envelope (n:=n) (h:=h) (r:=0) 64 (by simp) (fun i hi => hg i hi.le)
  have hr : 10*(upper 0 64 h:ℝ) < A * (3:ℝ)^64 := by exact_mod_cast hs
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (3:ℝ)^64)
  linarith only [hh,hr]

theorem cut {n h d : ℕ} (hn : 2^20 ≤ n) (hh : 2 ≤ h) (hu : h ≤ 101)
    (hsep : ∀ m, Neighbor n m → n+d ≤ m)
    (hs : 10 * upper 0 64 h < (40*d+29)*3^64) :
    Wins n h ↔ SmallerTest n h := by
  apply OptimalEndpoint.reduce (by omega)
  intro m j he hw
  rcases classify hn hh hu he hw with h0|h0|⟨hne,hj,_,hg,_,hc⟩
  · exact Or.inl h0
  · exact Or.inr h0
  have ht := cap hg hs
  push_cast at ht
  have hd : (n:ℝ)+d ≤ m := by exact_mod_cast hsep m hne
  have hv := NineteenGains.unavoidable m j (by omega)
  exfalso
  linarith only [ht,hd,hv,hc]

theorem all30 {n : ℕ} (hn : 2^20 ≤ n) : Wins n 30 ↔ SmallerTest n 30 :=
  cut (d:=4) hn (by omega) (by omega) (by
    intro m hm
    unfold Neighbor at hm
    omega) (by decide)

theorem branch56 {n : ℕ} (hn : 2^20 ≤ n) (hr : n%9 ≠ 3 ∧ n%9 ≠ 6) :
    Wins n 56 ↔ SmallerTest n 56 :=
  cut (d:=8) hn (by omega) (by omega) (by
    intro m hm
    unfold Neighbor at hm
    omega) (by decide)

theorem branch83 {n : ℕ} (hn : 2^20 ≤ n) (hr : n%9 = 0) :
    Wins n 83 ↔ SmallerTest n 83 :=
  cut (d:=12) hn (by omega) (by omega) (by
    intro m hm
    unfold Neighbor at hm
    omega) (by decide)

theorem both101 {n m j : ℕ} (hr : Rival n 101 m j) :
    PairedWeightTest.Both n m 101 ∧ weight 101 n < 618/10 ∧
      weight j m + 4*((m:ℝ)-n) < 618/10 := by
  obtain ⟨hne,hj,_,hg,hg',hc⟩ := hr
  have hi : weight 101 m ≤ weight j m := sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega)) (fun i _ _ => (one_div_pos.mpr (gain_pos i m)).le)
  have hu := cap (A:=618) hg (by decide)
  push_cast at hu
  have hm : n%3 ≠ 2 ∧ m%3 ≠ 2 := by
    unfold Neighbor at hne
    omega
  refine ⟨⟨hg,fun i h => hg' i (by omega),hm.1,hm.2,?_⟩,hu,?_⟩ <;> linarith only [hi,hc,hu]

/-- A list of at most two paired tests suffices to localize the
optimal endpoint to the original or to a strictly smaller start. -/
theorem paired101 {n : ℕ} (hn : 2^20 ≤ n)
    (hcut : ∀ m, Neighbor n m → ¬PairedWeightTest.Both n m 101) :
    Wins n 101 ↔ SmallerTest n 101 := by
  apply OptimalEndpoint.reduce (by omega)
  intro m j he hw
  rcases classify hn (by omega) (by omega) he hw with h0|h0|hr
  · exact Or.inl h0
  · exact Or.inr h0
  · exact False.elim (hcut m hr.1 (both101 hr).1)

/-- A long initial odd run gives an additional odd-count floor
min(r,i). The upper sum depends on r and the date alone. -/
theorem run {n h r : ℕ} (hn : 2^20 ≤ n) (hr : 7 ≤ r) (hd : 2^r ∣ n+1)
    (hu : h ≤ 1538) (hb : (5*h+1)*25001 < 6*(4*n+1))
    (hs : 10 * upper r 192 h < 1149 * 3^192) :
    Wins n h ↔ SmallerTest n h := by
  apply OptimalEndpoint.reduce (by omega)
  intro m j he hw
  rcases lt_or_ge m n with hl|hl
  · exact Or.inl hl
  have hn' : 0 < n := by omega
  have hopt := hw j le_rfl n h hn' he.symm
  rcases eq_or_lt_of_le hopt.1 with heq|hgt
  · have hmn := le_antisymm (hopt.2 heq.ge) hl
    subst m
    exact Or.inr ⟨rfl,(equal_date he heq).symm⟩
  have hb' : (5*(h:ℝ)+1)*(1+1/25000) < 6*(4*n+1)*(1/25000:ℝ) := by
    have hh : (5*(h:ℝ)+1)*25001 < 6*(4*n+1) := by exact_mod_cast hb
    linarith only [hh]
  have hg := (OptimalEndpoint.necessary hn' hl he hw (by norm_num) hb' (short_gap n h hu)).1
  have hh := envelope (n:=n) (h:=h) 192 hd (fun i hi => hg i hi.le)
  have ht : weight h n < 1149/10 := by
    have hx : 10*(upper r 192 h:ℝ) < 1149 * (3:ℝ)^192 := by exact_mod_cast hs
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (3:ℝ)^192)
    linarith only [hh,hx]
  obtain ⟨d,_,hdj,hpos,hlt,_,_⟩ := ArbitraryClockTransfer.same_value hn
    (OddRunWinner.residue hr hd) hu (by omega) ht he hgt
  obtain ⟨hp,heq,hmore⟩ := NearNeighborDescent.shorten (by omega) hdj hlt hl
  exact False.elim (not_lt_of_ge (hw j le_rfl _ _ hp heq.symm).1 hmore)

theorem run192 {n : ℕ} (hn : 2^20 ≤ n) (hr : n%128=127) :
    Wins n 192 ↔ SmallerTest n 192 :=
  run (r:=7) hn (by omega) (by norm_num; omega) (by omega) (by omega) (by decide)

theorem run237 {n : ℕ} (hd : 2^35 ∣ n+1) :
    Wins n 237 ↔ SmallerTest n 237 := by
  have hn := Nat.le_of_dvd (by omega : 0 < n+1) hd
  exact run (by omega) (by omega) hd (by omega) (by omega) (by decide)

theorem run239 {n : ℕ} (hd : 2^36 ∣ n+1) :
    Wins n 239 ↔ SmallerTest n 239 := by
  have hn := Nat.le_of_dvd (by omega : 0 < n+1) hd
  exact run (by omega) (by omega) hd (by omega) (by omega) (by decide)

theorem run241 {n : ℕ} (hd : 2^37 ∣ n+1) :
    Wins n 241 ↔ SmallerTest n 241 := by
  have hn := Nat.le_of_dvd (by omega : 0 < n+1) hd
  exact run (by omega) (by omega) hd (by omega) (by omega) (by decide)

theorem run294 {n : ℕ} (hd : 2^71 ∣ n+1) :
    Wins n 294 ↔ SmallerTest n 294 := by
  have hn := Nat.le_of_dvd (by omega : 0 < n+1) hd
  exact run (by omega) (by omega) hd (by omega) (by omega) (by decide)

#print axioms trits
#print axioms twos
#print axioms budget
#print axioms classify
#print axioms count_lb
#print axioms envelope
#print axioms cut
#print axioms all30
#print axioms branch56
#print axioms branch83
#print axioms both101
#print axioms paired101
#print axioms run
#print axioms run192
#print axioms run237
#print axioms run239
#print axioms run241
#print axioms run294
end
end CollatzConjecture.EndpointNeighbor
