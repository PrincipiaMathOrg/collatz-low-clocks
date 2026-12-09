import Collatz.Community.Ledger.ActualLastLowTrough
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

/-!
# Table-free weak-growth consumer on actual integral cycle words

The final theorem gives at least94 heavy exponents under verified convergence
below2^71 and the stated weak high-trough estimate(rate77739/50000,
oscillation6/5). The growth estimate itself is NOT proved here.
No206/247 RiseRows, finite window table, or new prime estimate is a hypothesis.
The existing93-resource theorem supplies its least-endpoint and period data
only within the contradiction m<=93; no starting-height assumption is added.

The original Uniform169 envelope, actual-cycle APIs, three-rise certificate,
93-resource proof, and candidate prime-free growth certificate retain their
authors credit. This file parameterizes and integrates those interfaces; it
is no unconditional minimum-count record or global Collatz proof.
-/

/-!
Parameterized form of the existing Uniform169.lastLowEnvelope argument.
Original envelope/actual-run authors retain their proof credit.
This exposes the rate and oscillation guards for a weaker prime-free input.
-/
namespace CollatzConjecture.WeakGrowthBudget
open Finset
noncomputable section

theorem lastLowEnvelope (H theta mu osc : ℝ)
    (hH : 0 ≤ H) (htheta : 1 ≤ theta) (htheta2 : theta ≤ 2)
    (hmu : 1 ≤ mu) (hosc0 : 0 ≤ osc)
    (hgain : osc * theta ≤ 2) (hgain2 : osc * theta^2 ≤ 2*mu)
    {h : ℕ → ℝ} {a : ℕ → ℕ} {t j : ℕ}
    (ha : StrictMono a) (ha0 : a 0 = 0)
    (hnonneg : ∀ i, 0 ≤ h i)
    (hinterior : ∀ r i, a r < i → i ≤ a (r + 1) → h i ≤ theta * h (a r))
    (hgrowth : ∀ b r, b ≤ r →
      (∀ k, b ≤ k → k ≤ r → H ≤ h (a k)) →
      h (a r) ≤ osc * mu ^ (r - b) * h (a b))
    (ht : 0 < t) (hprefix : ∀ i, i < t → h i < H) (hj : t ≤ j) :
    h j ≤ 2 * H * mu ^ (j - t) := by
  have hm : 1 ≤ mu := hmu
  have hm0 : 0 ≤ mu := le_trans zero_le_one hm
  have htheta0 : 0 ≤ theta := le_trans zero_le_one htheta
  have hosc : 0 ≤ osc := hosc0
  have hpow : 1 ≤ mu ^ (j - t) := by
    simpa using (pow_le_pow_right₀ hm (Nat.zero_le (j - t)))
  obtain ⟨r, harj, hjnext⟩ := Uniform169.trough_cover ha ha0 j
  by_cases hlow : h (a r) < H
  · have hh : h j ≤ theta * h (a r) := by
      rcases eq_or_lt_of_le harj with he | hl
      · rw [← he]
        have := hnonneg (a r)
        nlinarith [mul_nonneg (sub_nonneg.mpr htheta) (hnonneg (a r))]
      · exact hinterior r j hl (le_of_lt hjnext)
    calc
      h j ≤ theta * h (a r) := hh
      _ ≤ theta * H := by gcongr
      _ ≤ 2 * H * mu ^ (j - t) := by
          apply (mul_le_mul_of_nonneg_right htheta2 hH).trans
          have hp := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*H by positivity)
          simpa only [mul_one] using hp
  · have hhr : H ≤ h (a r) := le_of_not_gt hlow
    let s := (range (r + 1)).filter (fun k => h (a k) < H)
    have hz : 0 ∈ s := by
      simp only [s, mem_filter, mem_range]
      exact ⟨by omega, by simpa [ha0] using hprefix 0 ht⟩
    have hs : s.Nonempty := ⟨0, hz⟩
    let c := s.max' hs
    have hc : c ∈ s := Finset.max'_mem s hs
    have hcr : c ≤ r := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hc).1)
    have hclow : h (a c) < H := (mem_filter.mp hc).2
    have hclt : c < r := by
      by_contra h
      have he : c = r := by omega
      rw [he] at hclow
      linarith
    let b := c + 1
    have hbr : b ≤ r := by dsimp [b]; omega
    have hhigh : ∀ k, b ≤ k → k ≤ r → H ≤ h (a k) := by
      intro k hbk hkr
      by_contra hn
      have hl : h (a k) < H := lt_of_not_ge hn
      have hk : k ∈ s := by
        simp only [s, mem_filter, mem_range]
        exact ⟨by omega, hl⟩
      have hkc : k ≤ c := Finset.le_max' s k hk
      dsimp [b] at hbk
      omega
    have htb : t ≤ a b := by
      by_contra hn
      have hp := hprefix (a b) (lt_of_not_ge hn)
      have hh := hhigh b le_rfl hbr
      linarith
    have hcross : h (a b) ≤ theta * H := by
      have hsuc : a c < a b := ha (by dsimp [b]; omega)
      have hcstep := hinterior c (a b) hsuc (by simp [b])
      calc
        h (a b) ≤ theta * h (a c) := hcstep
        _ ≤ theta * H := by gcongr
    let k := r - b
    have hgap : k + a b ≤ a r := by
      simpa [k, Nat.sub_add_cancel hbr] using ha.add_le_nat (r - b) b
    have hrun : h (a r) ≤ osc * mu ^ k * (theta * H) := by
      calc
        h (a r) ≤ osc * mu ^ k * h (a b) := hgrowth b r hbr hhigh
        _ ≤ osc * mu ^ k * (theta * H) := by gcongr
    rcases eq_or_lt_of_le harj with he | hl
    · have hk : k ≤ j - t := by omega
      calc
        h j = h (a r) := by rw [he]
        _ ≤ osc * mu ^ k * (theta * H) := hrun
        _ = (osc * theta) * H * mu ^ k := by ring
        _ ≤ 2 * H * mu ^ k := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgain hH) (pow_nonneg hm0 k)
        _ ≤ 2 * H * mu ^ (j - t) := by gcongr
    · have hk : k + 1 ≤ j - t := by omega
      calc
        h j ≤ theta * h (a r) := hinterior r j hl (le_of_lt hjnext)
        _ ≤ theta * (osc * mu ^ k * (theta * H)) := by gcongr
        _ = (osc * theta ^ 2) * H * mu ^ k := by ring
        _ ≤ (2 * mu) * H * mu ^ k := by
          have hcst : osc * theta ^ 2 ≤ 2 * mu := hgain2
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcst hH) (pow_nonneg hm0 k)
        _ = 2 * H * mu ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ 2 * H * mu ^ (j - t) := by gcongr

def profile (H mu : ℝ) (t j : ℕ) : ℝ :=
  if j < t then H else 2 * H * mu ^ (j - t)

theorem sum_profile (H mu : ℝ) (t n : ℕ) :
    ∑ j ∈ range (t+n), profile H mu t j =
      (t:ℝ)*H + 2*H*∑ k ∈ range n, mu^k := by
  rw [sum_range_add]
  have hp : ∑ j ∈ range t, profile H mu t j = (t:ℝ)*H := by
    calc
      _ = ∑ _j ∈ range t, H := by
        apply sum_congr rfl
        intro j hj
        simp [profile, mem_range.mp hj]
      _ = _ := by simp
  rw [hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [profile]

def primeFreeRate : ℝ := 77739/50000

theorem prime_free_budget :
    (∑ j ∈ range 93, profile Uniform169.H primeFreeRate 46 j) <
      (205632218873398596256:ℝ) := by
  rw [show 93 = 46+47 from rfl, sum_profile,
    geom_sum_eq (by norm_num [primeFreeRate] : primeFreeRate ≠ 1)]
  norm_num [Uniform169.H, primeFreeRate]

#print axioms lastLowEnvelope
#print axioms prime_free_budget
end
end CollatzConjecture.WeakGrowthBudget

namespace CollatzConjecture.WeakGrowthBudget
open Finset Fin.CommRing HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
noncomputable section

/-- A high-interval estimate on actual consecutive true troughs. It is an
explicit input, with no rise-table, prime-bound or Padé theorem assumed here. -/
def Growth (w : List ℕ) [NeZero (heavy w).card] (mu osc : ℝ) : Prop :=
  ∀ (s : Fin (heavy w).card) (a : ℕ → ℕ),
    ActualLastLowTrough.TroughIndices w s a →
    ∀ b r, b ≤ r →
      (∀ k, b ≤ k → k ≤ r → Uniform169.H ≤ height w s (a k)) →
      height w s (a r) ≤ osc * mu^(r-b) * height w s (a b)

/-- The existing kernel-checked three-rise estimate supplies the low prefix.
This applies to any starting phase below 2^80, without rise-table inputs. -/
theorem prefix46 (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (s : Fin (heavy w).card)
    (hx : endpoint w s < 2^80) :
    ∀ j < 46, height w s j < Uniform169.H := by
  let m := (heavy w).card
  have h11 : (1 : Fin m)+1 = 2 := by ring
  have h21 : (2 : Fin m)+1 = 3 := by ring
  have r1 := actual_run w ha hd hi s
  have r2 : ThreeRiseArithmetic.Run (episodeLength w (s+1)) (exponent w (s+2)-1)
      (endpoint w (s+1)) (endpoint w (s+2)) := by
    simpa only [add_assoc,h11] using actual_run w ha hd hi (s+1)
  have r3 : ThreeRiseArithmetic.Run (episodeLength w (s+2)) (exponent w (s+3)-1)
      (endpoint w (s+2)) (endpoint w (s+3)) := by
    simpa only [add_assoc,h21] using actual_run w ha hd hi (s+2)
  have h0 : actualClock w s ≤ 80 := clock_le_nat w s (H:=80) (by omega)
  have h3 : actualClock w (s+3) ≤ 189 :=
    clock_le_nat w _ (three_height r1 r2 r3 hx).le
  intro j hj
  by_cases hj3 : j < 3
  · have hpow : (1585/1000 : ℝ)^j ≤ (1585/1000 : ℝ)^2 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hh := (clock_iter w ha hd hi s j).trans
      (mul_le_mul hpow h0 (actualClock_pos w hd s).le (by positivity))
    change actualClock w (s+(j : Fin (heavy w).card)) < Uniform169.H
    exact hh.trans_lt (by norm_num [Uniform169.H])
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
    have hd42 : d ≤ 42 := by omega
    have hpow : (1585/1000 : ℝ)^d ≤ (1585/1000 : ℝ)^42 :=
      pow_le_pow_right₀ (by norm_num) hd42
    have hh := (clock_iter w ha hd hi (s+3) d).trans
      (mul_le_mul hpow h3 (actualClock_pos w hd (s+3)).le (by positivity))
    have hh' := hh.trans_lt (show (1585/1000 : ℝ)^42*189 < Uniform169.H by
      norm_num [Uniform169.H])
    change actualClock w (s+((3+d : ℕ) : Fin (heavy w).card)) < Uniform169.H
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc] using hh'

/-- Actual odd population is bounded by the generalized last-low envelope.
The rate and BOTH crossing/oscillation guards remain visible. -/
theorem period_le_profile (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (s : Fin (heavy w).card) (hs : ∀ i, endpoint w s ≤ endpoint w i)
    (mu osc : ℝ) (hmu : 1 ≤ mu) (hosc : 0 ≤ osc)
    (hgain : osc*(8/5) ≤ 2) (hgain2 : osc*(8/5)^2 ≤ 2*mu)
    (growth : Growth w mu osc) {t : ℕ} (ht : 0 < t)
    (hp : ∀ j < t, height w s j < Uniform169.H) :
    (w.length : ℝ) ≤
      ∑ j ∈ range (heavy w).card, profile Uniform169.H mu t j := by
  classical
  have hfloor (i : Fin (heavy w).card) : 2 ≤ endpoint w i := by
    have hpos : 0 < endpoint w i := BinaryAlphabet.phaseHeight_pos w hd _
    by_contra! hsmall
    have he : endpoint w i = 1 := by omega
    exact endpoint_not_reachesOne w ha hd hi hne i ⟨0,by simpa using he⟩
  obtain ⟨a,hta⟩ := ActualLastLowTrough.least_has_troughIndices w ha hd hi hne s hs
  have hbetween (r i : ℕ) (hri : a r < i) (hi' : i ≤ a (r+1)) :
      height w s i ≤ (8/5 : ℝ)*height w s (a r) := by
    have hspan := interior_span_bound w ha hd hi s hfloor hri
      (fun k hkr hki => interior_rise w s k
        (hta.2.2.2 r k hkr (hki.trans_le hi')))
    exact hspan.trans (mul_le_mul_of_nonneg_right
      (delta_crude.2.trans (by norm_num)) (actualClock_pos w hd _).le)
  have henv (j : ℕ) (hj : t ≤ j) :
      height w s j ≤ 2*Uniform169.H*mu^(j-t) :=
    lastLowEnvelope Uniform169.H (8/5) mu osc
      (by norm_num [Uniform169.H]) (by norm_num) (by norm_num)
      hmu hosc hgain hgain2 hta.1 hta.2.1
      (fun i => (actualClock_pos w hd _).le) hbetween (growth s a hta) ht hp hj
  rw [← total_rises w s]
  apply sum_le_sum
  intro j _
  apply (length_le_clock w ha hd hi (phase w s j)).trans
  change height w s j ≤ profile Uniform169.H mu t j
  by_cases hj : j < t
  · simpa [profile,hj] using (hp j hj).le
  · simpa [profile,hj] using henv j (Nat.le_of_not_gt hj)

/-- Table-free consumer with a variable growth rate. The existing 93-resource
theorem supplies the least height and period lower bound, avoiding a circular
starting-height assumption. All 206/247 RiseRows hypotheses are absent. -/
theorem at_least_94_of_budget
    (mu osc : ℝ) (hmu : 1 ≤ mu) (hosc : 0 ≤ osc)
    (hgain : osc*(8/5) ≤ 2) (hgain2 : osc*(8/5)^2 ≤ 2*mu)
    (hbudget : (∑ j ∈ range 93, profile Uniform169.H mu 46 j) <
      (205632218873398596256 : ℝ))
    (verified : ∀ n : ℕ, 0 < n → n < 2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (growth : Growth w mu osc) :
    94 ≤ w.countP (fun a => decide (2 ≤ a)) := by
  classical
  by_contra! hbad
  have hc : w.countP (fun a => decide (2 ≤ a)) ≤ 93 := by omega
  have h93 := ninety_three_at_barina verified w ha hd hi hne
  have hm : (heavy w).card = 93 := by rw [card_heavy];omega
  obtain ⟨s,hs,hx,hK,_⟩ := scalar_resources_up_to_ninety_three verified w ha hd hi hne hc
  have hp := prefix46 w ha hd hi s hx
  have hperiod := period_le_profile w ha hd hi hne s hs mu osc
    hmu hosc hgain hgain2 growth (by decide : 0 < 46) hp
  rw [hm] at hperiod
  have hK' : (205632218873398596256 : ℝ) ≤ w.length := by exact_mod_cast hK
  exact (not_lt_of_ge hK') (hperiod.trans_lt hbudget)

/-- The prime-free rate proposed in the current Growth dependency study is
already sufficient if supplied on actual high true-trough paths with this
oscillation ceiling. This proves the consumer, not that growth estimate. -/
theorem at_least_94_of_weak_growth
    (verified : ∀ n : ℕ, 0 < n → n < 2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (growth : Growth w primeFreeRate (6/5)) :
    94 ≤ w.countP (fun a => decide (2 ≤ a)) := by
  exact at_least_94_of_budget primeFreeRate (6/5)
    (by norm_num [primeFreeRate]) (by norm_num) (by norm_num)
    (by norm_num [primeFreeRate]) prime_free_budget verified w ha hd hi hne growth

#print axioms prefix46
#print axioms period_le_profile
#print axioms at_least_94_of_budget
#print axioms at_least_94_of_weak_growth
end
end CollatzConjecture.WeakGrowthBudget
