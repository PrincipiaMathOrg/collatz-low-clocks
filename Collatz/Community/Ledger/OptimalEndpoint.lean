import Collatz.Community.Ledger.OddRunWinner

/-!
An unconditional endpoint comparison. Against a winning arrival to
the actual endpoint every remaining suffix of the original path is
a competitor. Normalizing by the gain ratio therefore gives a bounded
sum even when the original path makes an early dip.
-/
namespace CollatzConjecture.OptimalEndpoint
open Function Finset CommonContinuation ParityGainSum ExactArrival
open ReciprocalGainTransfer RivalReciprocal
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

def ratio (n h m j : ℕ) := gain h n / gain j m

theorem suffix_bound {n h m j : ℕ} (hn : 0 < n)
    (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hw : Wins m j) {i : ℕ} (hi : i ≤ h) : ratio n h m j ≤ gain i n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hh : shortcutStep^[j] m = shortcutStep^[r] (shortcutStep^[i] n) := by
    rw [← he,←iterate_add_apply,add_comm]
  have hu := (hw j le_rfl _ r (positive_iter hn i) hh).1
  rw [ratio,div_le_iff₀ (gain_pos _ _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (gain_pos _ _).le)
  rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]

theorem pair {a : ℝ} {i n : ℕ} (h : a ≤ gain i n) (h' : a ≤ gain (i+1) n) :
    a/gain i n + a/gain (i+1) n ≤ 5/3 := by
  have he : gain (i+1) n = gain i n * gain 1 (shortcutStep^[i] n) := by
    rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
  rw [he] at h' ⊢
  have hp := gain_pos i n
  by_cases hs : Even (shortcutStep^[i] n)
  · have ht : gain 1 (shortcutStep^[i] n) = 1/2 := by simp [gain,shortcutSlope,hs]
    rw [ht] at h' ⊢
    field_simp
    linarith only [h',hp]
  · have ht : gain 1 (shortcutStep^[i] n) = 3/2 := by norm_num [gain,shortcutSlope,hs]
    rw [ht] at h' ⊢
    field_simp
    linarith only [h]

theorem scaled {a : ℝ} {n h : ℕ} (ha : ∀ i < h, a ≤ gain i n) :
    a * weight h n ≤ (5*(h:ℝ)+1)/6 := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    rcases h with _|(_|h)
    · norm_num [weight]
    · have hn := ha 0 (by omega)
      norm_num [weight,gain,shortcutSlope] at hn ⊢
      exact hn
    · have hu := ih h (by omega) (fun i hi => ha i (by omega))
      have hp := pair (ha h (by omega)) (ha (h+1) (by omega))
      rw [weight,sum_range_succ,sum_range_succ]
      rw [weight] at hu
      push_cast
      rw [mul_add,mul_add,mul_one_div,mul_one_div]
      linarith only [hu,hp]

/-- Applies to every positive source and every horizon. No minimum,
first visit, or lower bound on the original gains is assumed. -/
theorem universal {n h m j : ℕ} (hn : 0 < n)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    4*(m:ℝ)+1+weight j m ≤ ratio n h m j * (4*n+1) + (5*(h:ℝ)+1)/6 := by
  have hs := scaled (n:=n) (h:=h) (a:=ratio n h m j)
    (fun _ hi => suffix_bound hn he hw hi.le)
  have hx : 4*(m:ℝ)+1+weight j m = ratio n h m j * (4*n+1+weight h n) := by
    rw [ratio,div_mul_eq_mul_div,eq_div_iff (gain_pos _ _).ne',← exact_sum,he,exact_sum,mul_comm]
  rw [hx,mul_add]
  exact add_le_add le_rfl hs

/-- A high winning start forces the gain ratio into a short interval. -/
theorem close {n h m j : ℕ} {e : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j)
    (hp : 0 < e) (hs : (5*(h:ℝ)+1)*(1+e) < 6*(4*n+1)*e) :
    1 < ratio n h m j * (1+e) := by
  have hu := universal hn he hw
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 4*(n:ℝ)+1 ≤ ratio n h m j * (4*n+1) + (5*(h:ℝ)+1)/6 := by
    linarith only [hu,hnm,nonnegative j m]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 4*(n:ℝ)+1)
  linarith only [hs,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1+e)]

/-- Lower gap only for a better gain at a short relative date.
The comparison at date zero is included. -/
def Separated (n h K : ℕ) (e : ℝ) : Prop :=
  ∀ i ≤ h, ∀ m j : ℕ, j ≤ i+K → gain i n < gain j m →
    gain i n * (1+e) ≤ gain j m

theorem short_gap (n h : ℕ) (hh : h ≤ 1538) : Separated n h 1538 (1/25000) :=
  fun _ hi _ _ hj hg => ArbitraryClockTransfer.short (by omega) hj hg

theorem long_gap (n h : ℕ) (hh : h < LongClockLattice.width) :
    Separated n h (LongClockLattice.width-1) LongClockLattice.eps := by
  intro i hi m j hj hg
  have h1 : i < j + LongClockLattice.width := by omega
  have h2 : j < i + LongClockLattice.width := by omega
  have h3 := (LongClockDescent.gain_order h1 h2).mp hg
  rw [LongClockLattice.gain_eq,LongClockLattice.gain_eq]
  apply le_trans _ (LongClockLattice.margin h1 h2 h3)
  apply mul_le_mul_of_nonneg_left _ (LongClockLattice.positive _ _).le
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- A winning source at least as large as the original one forces
all its original prefix gains to clear one. Any strict advantage
also forces a long delay. -/
theorem necessary {n h m j K : ℕ} {e : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j)
    (hp : 0 < e) (hs : (5*(h:ℝ)+1)*(1+e) < 6*(4*n+1)*e)
    (hg : Separated n h K e) :
    (∀ i ≤ h, 1 ≤ gain i n) ∧ (gain h n < gain j m → h+K < j) := by
  have hc := close hn hm he hw hp hs
  constructor
  · intro i hi
    by_contra! hlt
    have hh : gain i n < gain 0 n := by simpa [gain,shortcutSlope] using hlt
    have hu := hg i hi n 0 (by omega) hh
    have hb := mul_le_mul_of_nonneg_right (suffix_bound hn he hw hi) (by positivity : 0 ≤ 1+e)
    exact (not_lt_of_ge (show ratio n h m j * (1+e) ≤ 1 by
      simpa [gain,shortcutSlope] using (hb.trans hu))) hc
  · intro hlt
    by_contra! hj
    apply (not_lt_of_ge _ hc)
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (gain_pos _ _),one_mul]
    exact hg h le_rfl m j hj hlt

theorem equal_date {n h j : ℕ} (he : shortcutStep^[h] n = shortcutStep^[j] n)
    (hg : gain h n = gain j n) : h=j := by
  have hw : weight h n = weight j n := by
    have h1 := exact_sum h n
    rw [he,exact_sum,hg] at h1
    exact (add_left_cancel (mul_left_cancel₀ (gain_pos _ _).ne' h1)).symm
  have hs : StrictMono (fun i => weight i n) := by
    apply strictMono_nat_of_lt_succ
    intro i
    simp only [weight,sum_range_succ]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (gain_pos _ _))
  exact hs.injective hw

/-- Any winning arrival to the endpoint starts lower or agrees with
the original start and date. This applies even when the original
trajectory already fell or met a smaller start. -/
theorem optimal {n h m j r t K : ℕ} {e : ℝ} (hr : 7 ≤ r) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : h ≤ r+t+171)
    (hp : 0 < e) (hs : (5*(h:ℝ)+1)*(1+e) < 6*(4*n+1)*e)
    (hg : Separated n h K e) (hk : 7 ≤ K)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    m < n ∨ (m=n ∧ j=h) := by
  have hres := OddRunWinner.residue hr hd
  have hn : 0 < n := by omega
  rcases lt_or_ge m n with hl|hl
  · exact Or.inl hl
  have hopt := hw j le_rfl n h hn he.symm
  rcases eq_or_lt_of_le hopt.1 with heq|hgt
  · have hmn := le_antisymm (hopt.2 heq.ge) hl
    subst m
    exact Or.inr ⟨rfl,(equal_date he heq).symm⟩
  obtain ⟨hgain,hdelay⟩ := necessary hn hl he hw hp hs hg
  have hj := hdelay hgt
  have hne := LongVisitorDetour.different (by omega) he hgt
  have hc := OddRunWinner.cost hd ht hh (fun a ha => hgain a ha.le)
  have hup : m < n+28 := by
    exact_mod_cast (show (m:ℝ) < n+28 by linarith only [hc,cheaper he hgt,nonnegative j m])
  obtain ⟨d,hu,hlt⟩ := ArbitraryClockTransfer.interval28 hres (lt_of_le_of_ne hl hne) hup
  obtain ⟨hpos,hend,hmore⟩ := NearNeighborDescent.shorten (by omega) (by omega : d ≤ j) hlt hl
  exact False.elim (not_lt_of_ge (hw j le_rfl _ _ hpos hend.symm).1 hmore)

theorem through181 {n h m j : ℕ} (hn : 2^20 ≤ n) (hr : n%128=127) (hh : h ≤ 181)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    m < n ∨ (m=n ∧ j=h) := by
  have hs : (5*(h:ℝ)+1)*(1+1/25000) < 6*(4*n+1)*(1/25000:ℝ) := by
    linarith only [show (2:ℝ)^20 ≤ n by exact_mod_cast hn,
      show (h:ℝ) ≤ 181 by exact_mod_cast hh]
  exact optimal (r:=7) (t:=3) (by norm_num) (by norm_num; omega) (by norm_num)
    (by omega) (by norm_num) hs (short_gap n h (by omega)) (by norm_num) he hw

/-- Uniform numerical corollary. The run length is a lower bound.
The upper time limit concerns only the source. -/
theorem endpoint {n h m j r t : ℕ} (hn : 2^20 ≤ n) (hr : 7 ≤ r) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : h ≤ r+t+171) (hu : h < LongClockLattice.width)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    m < n ∨ (m=n ∧ j=h) := by
  have hl := Nat.le_of_dvd (show 0 < n+1 by omega) hd
  by_cases hr' : r ≤ 72
  · have h300 : h ≤ 300 := by
      have hb := (ht.trans (Nat.pow_le_pow_right (by norm_num : 0 < 3) hr')).trans_lt
        (by norm_num : (3:ℕ)^72 < 2^115)
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hb
      omega
    have hs : (5*(h:ℝ)+1)*(1+1/25000) < 6*(4*n+1)*(1/25000:ℝ) := by
      by_cases h20 : r ≤ 20
      · have hb := (ht.trans (Nat.pow_le_pow_right (by norm_num : 0 < 3) h20)).trans_lt
          (by norm_num : (3:ℕ)^20 < 2^32)
        have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hb
        have h201 : h ≤ 201 := by omega
        linarith only [show (2:ℝ)^20 ≤ n by exact_mod_cast hn,
          show (h:ℝ) ≤ 201 by exact_mod_cast h201]
      · have hbig := (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 21 ≤ r)).trans hl
        linarith only [show (2:ℝ)^21 ≤ n+1 by exact_mod_cast hbig,
          show (h:ℝ) ≤ 300 by exact_mod_cast h300]
    exact optimal hr hd ht hh (by norm_num) hs (short_gap n h (by omega)) (by norm_num) he hw
  · have hbig := (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 72 ≤ r)).trans hl
    have hus : h < 103768467013 := hu
    have hs : (5*(h:ℝ)+1)*(1+LongClockLattice.eps) < 6*(4*n+1)*LongClockLattice.eps := by
      unfold LongClockLattice.eps
      linarith only [show (2:ℝ)^72 ≤ n+1 by exact_mod_cast hbig,
        show (h:ℝ) < 103768467013 by exact_mod_cast hus]
    exact optimal hr hd ht hh LongClockLattice.eps_pos hs (long_gap n h hu)
      (by norm_num [LongClockLattice.width]) he hw

/-- One comparison for each smaller start which ever reaches the endpoint.
The first arrival may be arbitrarily late. -/
def SmallerTest (n h : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y < n → Visits (shortcutStep^[h] n) y →
    gain (ExactArrival.first (shortcutStep^[h] n) y) y < gain h n

theorem reduce {n h : ℕ} (hn : 0 < n)
    (hb : ∀ m j : ℕ, shortcutStep^[h] n = shortcutStep^[j] m → Wins m j →
      m < n ∨ (m=n ∧ j=h)) : Wins n h ↔ SmallerTest n h := by
  constructor
  · intro hw y hy hlt hv
    exact lt_of_not_ge fun hge => (not_le_of_gt hlt)
      ((hw h le_rfl y _ hy (first_spec hv).symm).2 hge)
  · intro hs
    obtain ⟨m,j,hm,he,hw,_⟩ := exact_path (positive_iter hn h)
    rcases hb m j he.symm hw with hmn|⟨rfl,rfl⟩
    · have hv : Visits (shortcutStep^[h] n) m := ⟨j,he⟩
      have hf : ExactArrival.first (shortcutStep^[h] n) m = j := by
        have hl := first_le he
        exact TwoNeighborWinners.simple hm hw
          (mem_range.mpr (Nat.lt_succ_of_le hl)) (mem_range.mpr (Nat.lt_succ_self _))
          ((first_spec hv).trans he.symm)
      have hx := hs m hm hmn hv
      rw [hf] at hx
      exact False.elim (not_lt_of_ge (hw j le_rfl n h hn he).1 hx)
    · exact hw

theorem first_only {n h r t : ℕ} (hn : 2^20 ≤ n) (hr : 7 ≤ r) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : h ≤ r+t+171) (hu : h < LongClockLattice.width) :
    Wins n h ↔ SmallerTest n h :=
  reduce (by omega) (fun _ _ => endpoint hn hr hd ht hh hu)

theorem first181 {n : ℕ} (hn : 2^20 ≤ n) (hr : n%128=127) :
    Wins n 181 ↔ SmallerTest n 181 :=
  reduce (by omega) (fun _ _ => through181 hn hr le_rfl)

#print axioms suffix_bound
#print axioms pair
#print axioms scaled
#print axioms universal
#print axioms close
#print axioms long_gap
#print axioms necessary
#print axioms optimal
#print axioms through181
#print axioms endpoint
#print axioms reduce
#print axioms first_only
#print axioms first181
end
end CollatzConjecture.OptimalEndpoint
