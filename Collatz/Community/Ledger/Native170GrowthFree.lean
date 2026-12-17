import Collatz.Community.Ledger.Native170SharperGrowth
import Collatz.Community.Ledger.Paper206CertifiedBudget

/-! Remove the supplied Growth hypothesis from the original fixed170
consumer. Retain the individual checked prefix ceilings, and use the sharper
actual native transport. F71 and the original rise rows remain explicit.
All original physical, lattice, row and prefix authors retain credit.
No Gu auxiliary-polynomial theorem is assumed. GPT-6.1-Sol. -/
namespace CollatzConjecture.Native170GrowthFree
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open Native170SharperGrowth
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
noncomputable section

def profile (u : ℕ→ℕ) (t anchor j : ℕ) : ℚ :=
  if j<t then (u j:ℚ)/1000000000
  else (263/200:ℚ)*(3641/2500:ℚ)^(j-anchor)*((u anchor:ℚ)/1000000000)

theorem profile_nonneg (u : ℕ→ℕ) (t anchor j : ℕ) :
    (0:ℝ)≤(profile u t anchor j:ℝ) := by
  unfold profile
  split_ifs <;> positivity

theorem floor_of_nat {n : ℕ} (h : 22000000000000≤n) :
    (22000:ℝ)≤(n:ℝ)/1000000000 := by
  have hr : (22000000000000:ℝ)≤n := by exact_mod_cast h
  linarith

theorem budget345 : (∑ j∈range 169,profile Paper206CertifiedBudget.certifiedCaps345 98 95 j)<
    (1721039188200292347893905:ℚ) := by decide +kernel
theorem budget96 : (∑ j∈range 169,profile Paper206CertifiedBudget.certifiedCaps96 111 108 j)<
    (7736332199829210068325:ℚ) := by decide +kernel
theorem budget81 : (∑ j∈range 169,profile Paper206CertifiedBudget.certifiedCaps81 114 111 j)<
    (205632218873398596256:ℚ) := by decide +kernel
theorem budget76 : (∑ j∈range 169,profile Paper206CertifiedBudget.certifiedCaps76 116 113 j)<
    (77692117359936589403:ℚ) := by decide +kernel

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
variable (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
include ha hd hi hne

theorem period_of_prefix (hm : (heavy w).card≤169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s≤endpoint w k)
    (u : ℕ→ℕ) (t anchor : ℕ) (ha₀ : anchor<t)
    (hfloor : (22000:ℝ)≤(u anchor:ℝ)/1000000000)
    (hp : ∀ j<t,height w s j≤(u j:ℝ)/1000000000) :
    (w.length:ℝ)≤((∑ j∈range 169,profile u t anchor j:ℚ):ℝ) := by
  have hY (j : ℕ) (hj : j<(heavy w).card) :
      height w s j≤(profile u t anchor j:ℝ) := by
    by_cases hlt : j<t
    · simpa [profile,hlt] using hp j hlt
    have he : anchor+(j-anchor)=j := by omega
    have htr := Native170SharperGrowth.transport w ha hd hi hne hm s hs anchor (j-anchor)
    rw [he] at htr
    have hx : max (height w s anchor) 22000≤(u anchor:ℝ)/1000000000 :=
      max_le (hp anchor ha₀) hfloor
    have h := htr.trans (mul_le_mul_of_nonneg_left hx (by dsimp only [D,mu]; positivity))
    simpa [profile,hlt,D,mu] using h
  have h := ActualCap169Envelope.period_le_profile w ha hd hi s
    (fun j => (profile u t anchor j:ℝ)) hY
  apply h.trans
  push_cast
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun j _ _ => profile_nonneg u t anchor j)

theorem period_bounds : Paper206CertifiedBudget.ClockPeriodBounds w := by
  constructor
  · intro hm s hs rows start
    have hp := Paper206CertifiedBudget.certified_prefix345 w ha hd hi s rows start
    have h := period_of_prefix w ha hd hi hne hm s hs
      Paper206CertifiedBudget.certifiedCaps345 98 95 (by decide) (floor_of_nat (by decide +kernel))
      (by simpa [Paper206Prefix.scale] using hp)
    have hb : ((∑ j∈range 169,profile Paper206CertifiedBudget.certifiedCaps345 98 95 j:ℚ):ℝ)<
        1721039188200292347893905 := by exact_mod_cast budget345
    exact_mod_cast h.trans_lt hb
  · intro hm s hs rows start
    have hp := Paper206CertifiedBudget.certified_prefix96 w ha hd hi s rows start
    have h := period_of_prefix w ha hd hi hne hm s hs
      Paper206CertifiedBudget.certifiedCaps96 111 108 (by decide) (floor_of_nat (by decide +kernel))
      (by simpa [Paper206Prefix.scale] using hp)
    have hb : ((∑ j∈range 169,profile Paper206CertifiedBudget.certifiedCaps96 111 108 j:ℚ):ℝ)<
        7736332199829210068325 := by exact_mod_cast budget96
    exact_mod_cast h.trans_lt hb
  · intro hm s hs rows start
    have hp := Paper206CertifiedBudget.certified_prefix81 w ha hd hi s rows start
    have h := period_of_prefix w ha hd hi hne hm s hs
      Paper206CertifiedBudget.certifiedCaps81 114 111 (by decide) (floor_of_nat (by decide +kernel))
      (by simpa [Paper206Prefix.scale] using hp)
    have hb : ((∑ j∈range 169,profile Paper206CertifiedBudget.certifiedCaps81 114 111 j:ℚ):ℝ)<
        205632218873398596256 := by exact_mod_cast budget81
    exact_mod_cast h.trans_lt hb
  · intro hm s hs rows start
    have hp := Paper206CertifiedBudget.certified_prefix76 w ha hd hi s rows start
    have h := period_of_prefix w ha hd hi hne hm s hs
      Paper206CertifiedBudget.certifiedCaps76 116 113 (by decide) (floor_of_nat (by decide +kernel))
      (by simpa [Paper206Prefix.scale] using hp)
    have hb : ((∑ j∈range 169,profile Paper206CertifiedBudget.certifiedCaps76 116 113 j:ℚ):ℝ)<
        77692117359936589403 := by exact_mod_cast budget76
    exact_mod_cast h.trans_lt hb

/-- The supplied Growth hypothesis is removed. Finite convergence and
the rise-table contract are still required. -/
theorem at_least_170
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (table : Paper206Prefix.RiseRows w) :
    170≤w.countP (fun a => decide (2≤a)) :=
  Paper206CertifiedBudget.at_least_170_of_clock_period_bounds verified w ha hd hi hne table
    (period_bounds w ha hd hi hne)

#print axioms budget345
#print axioms budget96
#print axioms budget81
#print axioms budget76
#print axioms period_bounds
#print axioms at_least_170
end
end CollatzConjecture.Native170GrowthFree
