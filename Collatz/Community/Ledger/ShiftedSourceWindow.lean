import Collatz.Community.Ledger.ArbitraryPriceCutoff

/-!
For any better arrival whose start is no smaller, the shifted price
at every short relative date must fit in a strict window. No optimality
assumption on that arrival is used. This gives a direct transfer of an
actual loss to a smaller source with the very same endpoint.
-/
namespace CollatzConjecture.ShiftedSourceWindow
open Function CommonContinuation ShiftedGapPower ExactArrival
open OptimalEndpoint ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

theorem delay {n h m j K : ℕ} {e : ℝ} (hm : n ≤ m)
    (hs : Separated n h K e) (he : 0 < e) (hp : price h n < n*(1+e))
    (hv : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) : h+K < j := by
  by_contra! hj
  have h1 := hs h le_rfl m j hj hg
  have hn' : (n:ℝ) ≤ price j m := (show (n:ℝ) ≤ m by exact_mod_cast hm).trans (start_le _ _)
  have h2 : price h n * gain h n < price j m * gain j m := by
    apply (mul_lt_mul_of_pos_right hp (gain_pos _ _)).trans_le
    rw [mul_assoc,mul_comm (1+e)]
    exact mul_le_mul hn' h1 (by have := gain_pos h n; positivity)
      ((Nat.cast_nonneg n).trans hn')
  rw [price_mul,price_mul,hv] at h2
  exact lt_irrefl _ h2

theorem window {n h m j K : ℕ} {e : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (hs : Separated n h K e) (he : 0 < e) (hp : price h n < n*(1+e))
    (hk : 3*h ≤ K) (hk' : 4 ≤ K)
    (hv : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    n < m ∧ h+K < j ∧ (m:ℝ)+1 < price h n ∧
    ∀ t : ℕ, 22*t ≤ 5*j+9*h → 14*t+5*h ≤ 5*j → shifted t m < price h n := by
  have hj := delay hm hs he hp hv hg
  have hd := LongVisitorDetour.different (by omega) hv hg
  have hx (t : ℕ) (ht : 22*t ≤ 5*j+9*h) (hu : 14*t+5*h ≤ 5*j) :=
    ArbitraryPriceCutoff.region hn (by omega) (by omega) ht hu hv hg
  refine ⟨by omega,hj,?_,hx⟩
  simpa [shifted,price,gain,shortcutSlope] using hx 0 (by omega) (by omega)

/-- The cutoff here is independent of the competing date and applies
without a trajectory floor or a lower bound on the gains. -/
theorem short {n h m j : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (hh : h ≤ 512) (hp : price h n < n*(1+1/25000:ℝ))
    (hv : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    n < m ∧ h+1538 < j ∧ (m:ℝ)+1 < price h n ∧
      ∀ t ≤ 349, shifted t m < price h n := by
  obtain ⟨hl,hj,hp',ht⟩ := window hn hm (short_gap n h (by omega))
    (by norm_num) hp (by omega) (by omega) hv hg
  exact ⟨hl,hj,hp',fun t hu => ht t (by omega) (by omega)⟩

theorem long {n h m j : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (hh : h ≤ 34589489004) (hp : price h n < n*(1+LongClockLattice.eps))
    (hv : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    n < m ∧ h+103768467013 ≤ j ∧ (m:ℝ)+1 < price h n ∧
      ∀ t ≤ 23583742502, shifted t m < price h n := by
  have hs := long_gap n h (by unfold LongClockLattice.width; omega)
  obtain ⟨hl,hj,hp',ht⟩ := window hn hm hs LongClockLattice.eps_pos hp
    (by unfold LongClockLattice.width; omega) (by unfold LongClockLattice.width; omega) hv hg
  unfold LongClockLattice.width at hj
  exact ⟨hl,by omega,hp',fun t hu => ht t (by omega) (by omega)⟩

/-- The possible new clock can be shorter or longer than the given one. -/
def Replace (n m j B : ℕ) : Prop :=
  ∃ y k : ℕ, 0 < y ∧ y < n ∧ k ≤ j+B ∧ j ≤ k+B ∧
    shortcutStep^[j] m = shortcutStep^[k] y ∧ gain j m < gain k y

theorem project {n h m j B : ℕ} (hm : 0 < m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) (hr : n ≤ m → Replace n m j B) :
    ∃ y k : ℕ, 0 < y ∧ y < n ∧ k ≤ j+B ∧ j ≤ k+B ∧
      shortcutStep^[h] n = shortcutStep^[k] y ∧ gain h n < gain k y := by
  rcases lt_or_ge m n with hl|hl
  · exact ⟨m,j,hm,hl,by omega,by omega,he,hg⟩
  obtain ⟨y,k,hp,hy,hk,hj,hv,hg'⟩ := hr hl
  exact ⟨y,k,hp,hy,hk,hj,he.trans hv,hg.trans hg'⟩

theorem from_drop {n m j B d : ℕ} (hn : 0 < n) (hm : n < m) (hd : d ≤ B)
    (hj : B ≤ j) (hl : shortcutStep^[d] m < n) : Replace n m j B := by
  obtain ⟨hp,he,hg⟩ := NearNeighborDescent.shorten (hn.trans hm) (hd.trans hj) hl hm.le
  exact ⟨_,_,hp,hl,by omega,by omega,he.symm,hg⟩

theorem from_inverse {n m j B a b : ℕ} (hm : 0 < m)
    (ha : 0 < a) (hd : 3^a ∣ 2^b*m+1)
    (hl : 2^(a+b)*m < 3^a*n) (hg : 2^(a+b) < 3^a)
    (hu : a+b ≤ B) : Replace n m j B := by
  obtain ⟨y,hp,he,hk⟩ := TernaryVisitForcing.visitor m a b hm ha hd
  have h1 := shortcutSlope_mul_le_shortcutIterate (a+b) y
  rw [shortcutSlope_eq_three_pow,hk,he] at h1
  have hy := lt_of_mul_lt_mul_left (h1.trans_lt hl) (Nat.zero_le _)
  have hx : 1 < gain (a+b) y := by
    rw [gain_formula,hk,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hg
  refine ⟨y,a+b+j,hp,hy,by omega,by omega,?_,?_⟩
  · rw [add_comm (a+b) j,iterate_add_apply,he]
  · have ht : gain (a+b+j) y = gain (a+b) y * gain j (shortcutStep^[a+b] y) := by
      rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
    rw [ht,he]
    exact lt_mul_of_one_lt_left (gain_pos _ _) hx

theorem strong {n m h j : ℕ} (hn : 2^70 ≤ n) (hh : h ≤ 843)
    (hm : n < m) (hv : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    LongClockDescent.Above n h n ∧ gain h n < gain j m := by
  have hp : 0 < n := by omega
  have hc := hw j le_rfl n h hp hv.symm
  have hs : (5*(h:ℝ)+1)*(1+1/25000) < 6*(4*n+1)*(1/25000:ℝ) := by
    linarith only [show (2:ℝ)^70 ≤ n by exact_mod_cast hn,show (h:ℝ) ≤ 843 by exact_mod_cast hh]
  have hg := (necessary hp hm.le hv hw (by norm_num) hs (short_gap n h (by omega))).1
  refine ⟨⟨le_rfl,?_⟩,lt_of_not_ge (fun hge => (not_le_of_gt hm) (hc.2 hge))⟩
  intro i hi
  have hf : (n:ℝ) ≤ shortcutStep^[i] n := by
    rw [←price_mul]
    exact (start_le i n).trans
      (le_mul_of_one_le_right ((Nat.cast_nonneg n).trans (start_le i n)) (hg i hi.le))
  exact_mod_cast hf

theorem through843 {n m h j : ℕ} (hn : 2^70 ≤ n) (hh : h ≤ 843) (hm : n < m)
    (hv : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    h+14079228501968881301 ≤ j ∧
      ∀ t ≤ 3199824659538382113, shifted t m < price h n := by
  obtain ⟨ha,hg⟩ := strong hn hh hm hv hw
  have hj := LongVisitorDetour.delay843 hn ha hh hm.le hv hg
  unfold AsymmetricRivalGap.lag783 at hj
  exact ⟨hj,fun t ht => ArbitraryPriceCutoff.region (by omega) (by omega)
    (by omega) (by omega) (by omega) hv hg⟩

theorem through101 {n m h j : ℕ} (hn : 2^70 ≤ n) (hh : h ≤ 101) (hm : n < m)
    (hv : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    h+79641170620168673833 ≤ j ∧
      ∀ t ≤ 18100266050038334962, shifted t m < price h n := by
  obtain ⟨ha,hg⟩ := strong hn (by omega) hm hv hw
  have hj := LongVisitorDetour.delay101 hn ha hh hm.le hv hg
  unfold AsymmetricRivalGap.lag101 at hj
  exact ⟨hj,fun t ht => ArbitraryPriceCutoff.region (by omega) (by omega)
    (by omega) (by omega) (by omega) hv hg⟩

#print axioms through843
#print axioms through101
#print axioms delay
#print axioms window
#print axioms short
#print axioms long
#print axioms project
#print axioms from_drop
#print axioms from_inverse
end
end CollatzConjecture.ShiftedSourceWindow
