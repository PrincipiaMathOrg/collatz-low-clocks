import Collatz.Community.Ledger.Ray40TwoStepReversePurchase

namespace CollatzConjecture.Ray40Depth8430Purchases
open Function

theorem contacts_4809 (t : ℕ) :
    shortcutStep^[10] (4810 + 8192 * t) = 127 + 216 * t ∧
    shortcutStep^[10] (14429 + 24576 * t) = 9 * (127 + 216 * t) - 1 := by
  constructor
  · have addr : 4810 + 8192 * t = 4810 + 2^10 * (8 * t) := by omega
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[10] 4810 = 127 by decide +kernel,
      show shortcutSlope 10 4810 = 27 by decide +kernel]
    omega
  · have addr : 14429 + 24576 * t = 14429 + 2^10 * (24 * t) := by omega
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[10] 14429 = 1142 by decide +kernel,
      show shortcutSlope 10 14429 = 81 by decide +kernel]
    omega

theorem contacts_475 (t : ℕ) :
    shortcutStep^[11] (476 + 2048 * t) = 19 + 81 * t ∧
    shortcutStep^[11] (1427 + 6144 * t) = 9 * (19 + 81 * t) - 1 := by
  constructor
  · have addr : 476 + 2048 * t = 476 + 2^11 * (1 * t) := by omega
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[11] 476 = 19 by decide +kernel,
      show shortcutSlope 11 476 = 81 by decide +kernel]
    omega
  · have addr : 1427 + 6144 * t = 1427 + 2^11 * (3 * t) := by omega
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[11] 1427 = 170 by decide +kernel,
      show shortcutSlope 11 1427 = 243 by decide +kernel]
    omega

theorem contacts_929 (t : ℕ) :
    shortcutStep^[11] (930 + 2048 * t) = 37 + 81 * t ∧
    shortcutStep^[11] (2789 + 6144 * t) = 9 * (37 + 81 * t) - 1 := by
  constructor
  · have addr : 930 + 2048 * t = 930 + 2^11 * (1 * t) := by omega
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[11] 930 = 37 by decide +kernel,
      show shortcutSlope 11 930 = 81 by decide +kernel]
    omega
  · have addr : 2789 + 6144 * t = 2789 + 2^11 * (3 * t) := by omega
    rw [addr, shortcutIterate_add_pow,
      show shortcutStep^[11] 2789 = 332 by decide +kernel,
      show shortcutSlope 11 2789 = 243 by decide +kernel]
    omega

#print axioms contacts_4809
#print axioms contacts_475
#print axioms contacts_929

open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A)
open Row314CommonRank (parent)
open Row314CostedPointed (K)
open Row314PaidCrossed (PaidCrossed)
open Row314ResidualBuyerRank (Source)
open Row314SmallerTransfers (Meets)
open TriplingNineStackedThree (Bottom Free)
open private cofinal_dyadic from Collatz.Community.Ledger.Ray40ShortReturnCandidate
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private buyer_size_lt a_le_mul buyer_chart_eq from Collatz.Community.Ledger.Ray40PricedSelectorFork

set_option exponentiation.threshold 30000
set_option maxRecDepth 2500
set_option maxHeartbeats 1000000

private theorem fits {d k v w : ℕ} (hk : 4215 ≤ k) (wp : 0 < w) (addr : terminal v = 1 + 4^k * w)
    (size : d ≤ 1 + 3^k * w) : old d < old (buyer v) := by
  have cap : 152 * A * d < 2^30 * buyer v := by
    calc
      152 * A * d ≤ 152 * A * ((3^k + 1) * w) :=
        Nat.mul_le_mul_left _ (size.trans (a_le_mul wp))
      _ = (152 * A * (3^k + 1)) * w := by ac_rfl
      _ ≤ (2^30 * 5387 * 4^k) * w :=
        Nat.mul_le_mul_right w (Ray40PricedSelectorFork.bound_ge_4215 hk)
      _ = 2^30 * (5387 * 4^k * w) := by ac_rfl
      _ < 2^30 * buyer v := Nat.mul_lt_mul_of_pos_left (buyer_size_lt addr) (by decide)
  calc
    old d ≤ K * 152 * A * d := Ray40PricedSelectorFork.old_le d
    _ = K * (152 * A * d) := by ac_rfl
    _ < K * (2^30 * buyer v) := Nat.mul_lt_mul_of_pos_left cap (Nat.succ_pos _)
    _ = old (buyer v) := (old_buyer v).symm

private theorem paid_by {v h d : ℕ} (caller : parent h = buyer v) (positive : 0 < d)
    (unit : d % 9 = 1) (fee : old d < old (buyer v))
    (lo : Meets (buyer v) d) (hi : Meets (9 * buyer v - 1) (9 * d - 1)) :
    PaidCrossed old h := by
  rw [← caller] at fee lo hi
  exact .inl (.inr (.inr (.inl ⟨d, positive, unit, fee, lo, hi⟩)))

private theorem selector_one_general {k v w e m h : ℕ} (hk : 4215 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w)
    (split : 1 + 3^k * w = 2^e * m) (mp : 0 < m)
    (sel : (3^e * m) % 4 = 1) (caller : parent h = buyer v) :
    PaidCrossed old h := by
  let a := 1 + 3^k * w
  have positive : 0 < a := by dsimp only [a]; positivity
  have h9 : 9 ∣ (3 : ℕ)^k :=
    Nat.pow_dvd_pow 3 (by omega : 2 ≤ k)
  have unit : a % 9 = 1 := by
    obtain ⟨r, hr⟩ := h9
    dsimp only [a]
    rw [hr, Nat.mul_assoc]
    clear addr split hr
    omega
  obtain ⟨lo, hi⟩ := Ray40IntervalGeometry.deep_endpoints (by omega : 0 < k) addr
  have upper : 2 + 3^(k + 1) * w = 3 * a - 1 := by
    rw [pow_succ', Nat.mul_assoc]
    change 2 + 3 * (3^k * w) = 3 * (1 + 3^k * w) - 1
    generalize (3 : ℕ)^k * w = q
    clear addr split
    omega
  obtain ⟨i, j, join⟩ := Ray40PricedSelectorFork.fork_mod_one_meets split mp sel
  exact paid_by caller positive unit (Ray40PricedSelectorFork.price_mod_one hk wp addr)
    ⟨33+2*k, 0, lo⟩
    ⟨i+(33+2*k), j, by rw [iterate_add_apply, hi, upper]; exact join⟩

private theorem forward_paid {n d k v w h : ℕ} (hk : 4215 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w) (caller : parent h = buyer v)
    (positive : 0 < d) (unit : d % 9 = 1) (size : d ≤ 1 + 3^k * w)
    (lo : shortcutStep^[n] (1 + 3^k * w) = d)
    (hi : shortcutStep^[n] (2 + 3 * (3^k * w)) = 9 * d - 1) :
    PaidCrossed old h := by
  obtain ⟨firstLo, firstHi⟩ := Ray40IntervalGeometry.deep_endpoints (by omega : 0 < k) addr
  apply paid_by caller positive unit (fits hk wp addr size)
  · refine ⟨n+(33+2*k), 0, ?_⟩
    rw [iterate_add_apply, firstLo, iterate_zero_apply, lo]
  · refine ⟨n+(33+2*k), 0, ?_⟩
    rw [iterate_add_apply, firstHi, iterate_zero_apply, pow_succ', Nat.mul_assoc, hi]

theorem selector_one {v w e m h : ℕ} (wp : 0 < w)
    (addr : terminal v = 1 + 4^4215 * w)
    (split : 1 + 3^4215 * w = 2^e * m) (mp : 0 < m)
    (sel : (3^e * m) % 4 = 1) (caller : parent h = buyer v) :
    PaidCrossed old h :=
  selector_one_general le_rfl wp addr split mp sel caller

private theorem ternary_power : Nat.ModEq 8192 ((3 : ℕ)^4215) 5835 := by
  have step1 : Nat.ModEq 8192 ((3 : ℕ)^1) 3 := by decide +kernel
  have step2 : Nat.ModEq 8192 ((3 : ℕ)^2) 9 := by
    rw [show (2 : ℕ) = 1*2 from rfl, pow_mul]
    exact (step1.pow 2).trans (by decide +kernel)
  have step4 : Nat.ModEq 8192 ((3 : ℕ)^4) 81 := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul]
    exact (step2.pow 2).trans (by decide +kernel)
  have step8 : Nat.ModEq 8192 ((3 : ℕ)^8) 6561 := by
    rw [show (8 : ℕ) = 4*2 from rfl, pow_mul]
    exact (step4.pow 2).trans (by decide +kernel)
  have step16 : Nat.ModEq 8192 ((3 : ℕ)^16) 5953 := by
    rw [show (16 : ℕ) = 8*2 from rfl, pow_mul]
    exact (step8.pow 2).trans (by decide +kernel)
  have step32 : Nat.ModEq 8192 ((3 : ℕ)^32) 7809 := by
    rw [show (32 : ℕ) = 16*2 from rfl, pow_mul]
    exact (step16.pow 2).trans (by decide +kernel)
  have step65 : Nat.ModEq 8192 ((3 : ℕ)^65) 5891 := by
    rw [show (65 : ℕ) = 32*2+1 from rfl, pow_succ, pow_mul]
    exact ((step32.pow 2).mul_right 3).trans (by decide +kernel)
  have step131 : Nat.ModEq 8192 ((3 : ℕ)^131) 7707 := by
    rw [show (131 : ℕ) = 65*2+1 from rfl, pow_succ, pow_mul]
    exact ((step65.pow 2).mul_right 3).trans (by decide +kernel)
  have step263 : Nat.ModEq 8192 ((3 : ℕ)^263) 1163 := by
    rw [show (263 : ℕ) = 131*2+1 from rfl, pow_succ, pow_mul]
    exact ((step131.pow 2).mul_right 3).trans (by decide +kernel)
  have step526 : Nat.ModEq 8192 ((3 : ℕ)^526) 889 := by
    rw [show (526 : ℕ) = 263*2 from rfl, pow_mul]
    exact (step263.pow 2).trans (by decide +kernel)
  have step1053 : Nat.ModEq 8192 ((3 : ℕ)^1053) 3475 := by
    rw [show (1053 : ℕ) = 526*2+1 from rfl, pow_succ, pow_mul]
    exact ((step526.pow 2).mul_right 3).trans (by decide +kernel)
  have step2107 : Nat.ModEq 8192 ((3 : ℕ)^2107) 1851 := by
    rw [show (2107 : ℕ) = 1053*2+1 from rfl, pow_succ, pow_mul]
    exact ((step1053.pow 2).mul_right 3).trans (by decide +kernel)
  have step4215 : Nat.ModEq 8192 ((3 : ℕ)^4215) 5835 := by
    rw [show (4215 : ℕ) = 2107*2+1 from rfl, pow_succ, pow_mul]
    exact ((step2107.pow 2).mul_right 3).trans (by decide +kernel)
  exact step4215

private theorem dyadic_power : Nat.ModEq 31381059609 ((4 : ℕ)^4215) 19998821332 := by
  have step1 : Nat.ModEq 31381059609 ((4 : ℕ)^1) 4 := by decide +kernel
  have step2 : Nat.ModEq 31381059609 ((4 : ℕ)^2) 16 := by
    rw [show (2 : ℕ) = 1*2 from rfl, pow_mul]
    exact (step1.pow 2).trans (by decide +kernel)
  have step4 : Nat.ModEq 31381059609 ((4 : ℕ)^4) 256 := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul]
    exact (step2.pow 2).trans (by decide +kernel)
  have step8 : Nat.ModEq 31381059609 ((4 : ℕ)^8) 65536 := by
    rw [show (8 : ℕ) = 4*2 from rfl, pow_mul]
    exact (step4.pow 2).trans (by decide +kernel)
  have step16 : Nat.ModEq 31381059609 ((4 : ℕ)^16) 4294967296 := by
    rw [show (16 : ℕ) = 8*2 from rfl, pow_mul]
    exact (step8.pow 2).trans (by decide +kernel)
  have step32 : Nat.ModEq 31381059609 ((4 : ℕ)^32) 19078098289 := by
    rw [show (32 : ℕ) = 16*2 from rfl, pow_mul]
    exact (step16.pow 2).trans (by decide +kernel)
  have step65 : Nat.ModEq 31381059609 ((4 : ℕ)^65) 3063273595 := by
    rw [show (65 : ℕ) = 32*2+1 from rfl, pow_succ, pow_mul]
    exact ((step32.pow 2).mul_right 4).trans (by decide +kernel)
  have step131 : Nat.ModEq 31381059609 ((4 : ℕ)^131) 2728216753 := by
    rw [show (131 : ℕ) = 65*2+1 from rfl, pow_succ, pow_mul]
    exact ((step65.pow 2).mul_right 4).trans (by decide +kernel)
  have step263 : Nat.ModEq 31381059609 ((4 : ℕ)^263) 26320725052 := by
    rw [show (263 : ℕ) = 131*2+1 from rfl, pow_succ, pow_mul]
    exact ((step131.pow 2).mul_right 4).trans (by decide +kernel)
  have step526 : Nat.ModEq 31381059609 ((4 : ℕ)^526) 15874179241 := by
    rw [show (526 : ℕ) = 263*2 from rfl, pow_mul]
    exact (step263.pow 2).trans (by decide +kernel)
  have step1053 : Nat.ModEq 31381059609 ((4 : ℕ)^1053) 224535160 := by
    rw [show (1053 : ℕ) = 526*2+1 from rfl, pow_succ, pow_mul]
    exact ((step526.pow 2).mul_right 4).trans (by decide +kernel)
  have step2107 : Nat.ModEq 31381059609 ((4 : ℕ)^2107) 17558526091 := by
    rw [show (2107 : ℕ) = 1053*2+1 from rfl, pow_succ, pow_mul]
    exact ((step1053.pow 2).mul_right 4).trans (by decide +kernel)
  have step4215 : Nat.ModEq 31381059609 ((4 : ℕ)^4215) 19998821332 := by
    rw [show (4215 : ℕ) = 2107*2+1 from rfl, pow_succ, pow_mul]
    exact ((step2107.pow 2).mul_right 4).trans (by decide +kernel)
  exact step4215

private theorem selector_one_form {q : ℕ} (phase : q % 8 = 5) :
    1 + q = 2^1 * ((1 + q) / 2) ∧ 0 < (1 + q) / 2 ∧
      (3^1 * ((1 + q) / 2)) % 4 = 1 := by
  omega

theorem selector_one_w7 {v w h : ℕ} (wp : 0 < w)
    (addr : terminal v = 1 + 4^4215 * w)
    (res : w % 8 = 7) (caller : parent h = buyer v) :
    PaidCrossed old h := by
  have power : (3 : ℕ)^4215 % 8 = 3 := by
    have mod8 : Nat.ModEq 8 ((3 : ℕ)^4215) 5835 := Nat.ModEq.of_mul_left 1024 ternary_power
    exact (show (3 : ℕ)^4215 % 8 = 5835 % 8 from mod8).trans (by decide)
  have phase : (3^4215 * w) % 8 = 5 := by rw [Nat.mul_mod, power, res]
  obtain ⟨split, pos, sel⟩ := selector_one_form phase
  exact selector_one wp addr split pos sel caller

theorem charged_4809 (t : ℕ) : old (127 + 216*t) = K * 152 * A * (127 + 216*t) := by
  apply Ray40OffRowTariff.charged_formula
  · rintro (h | h | h) <;> omega
  · intro free
    have miss := free.1 (72,55) (by decide : (72,55) ∈ TriplingClockTwoNine.marks)
    change (127 + 216*t) % 72 ≠ 55 at miss
    exact miss (by omega)


private theorem margin_4809 : 38676*152*A*(27*3^4215+205) <
    1000*2^30*5387*4^4215*1024 := by decide +kernel

theorem exact_margin_4809 {v w t : ℕ} (wp : 0 < w)
    (addr : terminal v = 1 + 4^4215*w) (q : 3^4215*w = 4809+8192*t) :
    38676 * old (127+216*t) < 1000 * old (buyer v) := by
  have affine : 1024*(127+216*t) = 27*(4809+8192*t)+205 := by
    clear addr q
    omega
  have scale : 27*(3^4215*w)+205 ≤ (27*3^4215+205)*w := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have carry : 205 ≤ 205*w := by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left 205 (show 1 ≤ w from wp))
    exact Nat.add_le_add_left carry _
  have scaled : 1024 * (38676 * old (127+216*t)) < 1024 * (1000 * old (buyer v)) := by
    calc
      1024*(38676 * old (127+216*t))
          = K*(38676*152*A*(1024*(127+216*t))) := by rw [charged_4809]; ac_rfl
      _ = K*(38676*152*A*(27*(3^4215*w)+205)) := by rw [affine, q]
      _ ≤ K*((38676*152*A*(27*3^4215+205))*w) := by
        rw [Nat.mul_assoc (38676*152*A)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ scale)
      _ < K*((1000*2^30*5387*4^4215*1024)*w) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right margin_4809 wp) (Nat.succ_pos _)
      _ = (K*(1000*2^30*1024))*(5387*4^4215*w) := by ac_rfl
      _ < (K*(1000*2^30*1024))*buyer v :=
        Nat.mul_lt_mul_of_pos_left (buyer_size_lt addr) (by positivity)
      _ = 1024*(1000 * old (buyer v)) := by rw [old_buyer]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left scaled

theorem paid_4809 {v w h t : ℕ} (wp : 0 < w)
    (addr : terminal v = 1 + 4^4215 * w) (caller : parent h = buyer v)
    (q : 3^4215 * w = 4809 + 8192*t) : PaidCrossed old h := by
  obtain ⟨lo, hi⟩ := contacts_4809 t
  have dp : 0 < 127 + 216*t := by clear addr q; omega
  have unit : (127 + 216*t) % 9 = 1 := by clear addr q; omega
  apply forward_paid (n := 10) (d := 127 + 216*t) le_rfl wp addr caller dp unit
  · rw [q]
    clear addr q
    omega
  · rw [q, show 1 + (4809 + 8192*t) = 4810 + 8192*t by ring]; exact lo
  · rw [q, show 2 + 3 * (4809 + 8192*t) = 14429 + 24576*t by ring]; exact hi

theorem paid_475 {v w h t : ℕ} (wp : 0 < w)
    (addr : terminal v = 1 + 4^4215 * w) (caller : parent h = buyer v)
    (q : 3^4215 * w = 475 + 2048*t) : PaidCrossed old h := by
  obtain ⟨lo, hi⟩ := contacts_475 t
  have dp : 0 < 19 + 81*t := by clear addr q; omega
  have unit : (19 + 81*t) % 9 = 1 := by clear addr q; omega
  apply forward_paid (n := 11) (d := 19 + 81*t) le_rfl wp addr caller dp unit
  · rw [q]
    clear addr q
    omega
  · rw [q, show 1 + (475 + 2048*t) = 476 + 2048*t by ring]; exact lo
  · rw [q, show 2 + 3 * (475 + 2048*t) = 1427 + 6144*t by ring]; exact hi

theorem paid_929 {v w h t : ℕ} (wp : 0 < w)
    (addr : terminal v = 1 + 4^4215 * w) (caller : parent h = buyer v)
    (q : 3^4215 * w = 929 + 2048*t) : PaidCrossed old h := by
  obtain ⟨lo, hi⟩ := contacts_929 t
  have dp : 0 < 37 + 81*t := by clear addr q; omega
  have unit : (37 + 81*t) % 9 = 1 := by clear addr q; omega
  apply forward_paid (n := 11) (d := 37 + 81*t) le_rfl wp addr caller dp unit
  · rw [q]
    clear addr q
    omega
  · rw [q, show 1 + (929 + 2048*t) = 930 + 2048*t by ring]; exact lo
  · rw [q, show 2 + 3 * (929 + 2048*t) = 2789 + 6144*t by ring]; exact hi

private theorem unscale {m a b i w : ℕ} (h : Nat.ModEq m (a*w) b)
    (inverse : Nat.ModEq m (i*a) 1) : Nat.ModEq m w (i*b) := by
  have raw := h.mul_left i
  rw [← Nat.mul_assoc] at raw
  simpa only [Nat.one_mul] using ((inverse.mul_right w).symm.trans raw)

theorem w_address_4809 {v w : ℕ} (addr : terminal v = 1 + 4^4215*w)
    (hit : Nat.ModEq 8192 ((3 : ℕ)^4215*w) 4809) :
    w % 257073640316928 = 241896706111035 := by
  have exactAddress : 4^4215*w = 8938342107 + 31381059609*v := by
    apply Nat.add_left_cancel (n := 1)
    rw [← addr, ← Nat.add_assoc]
  have phys : Nat.ModEq 31381059609 (4^4215*w) 8938342107 := by
    rw [exactAddress]
    exact Nat.add_mul_mod_self_left 8938342107 31381059609 v
  have tern := unscale ((dyadic_power.mul_right w).symm.trans phys)
    (show Nat.ModEq 31381059609 (12059393581 * 19998821332) 1 by decide +kernel)
  have dyad := unscale ((ternary_power.mul_right w).symm.trans hit)
    (show Nat.ModEq 8192 (7907 * 5835) 1 by decide +kernel)
  have t' : Nat.ModEq 31381059609 w 241896706111035 :=
    tern.trans (by decide +kernel)
  have d' : Nat.ModEq 8192 w 241896706111035 :=
    dyad.trans (by decide +kernel)
  have joined : Nat.ModEq 257073640316928 w 241896706111035 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8192 31381059609)).mp ⟨d', t'⟩
  exact (show w % 257073640316928 = 241896706111035 % 257073640316928 from joined).trans (by decide +kernel)

theorem cofinal_4809 (N : ℕ) :
    ∃ v w h t : ℕ, N ≤ v ∧ 0<w ∧ terminal v = 1+4^4215*w ∧
      w % 257073640316928 = 241896706111035 ∧ 3^4215*w = 4809+8192*t ∧
      parent h = buyer v ∧ PaidCrossed old h := by
  obtain ⟨v,w,big,wp,addr,_,hit⟩ := cofinal_dyadic (k := 4215) (m := 13) (r := 4809)
    (by decide) (by decide) N
  have hit' : Nat.ModEq 8192 ((3 : ℕ)^4215*w) 4809 := hit
  have res := w_address_4809 addr hit'
  let t := 3^4215*w / 8192
  have q : 3^4215*w = 4809 + 8192*t := by
    have rem : (3^4215*w) % 8192 = 4809 := hit'
    dsimp only [t]
    rw [← rem]
    exact (Nat.mod_add_div _ _).symm
  let h := buyer v / 288
  have phase : buyer v % 576 = 82 := by rw [buyer_chart_eq]; exact Ray40IntervalCorePrice.buyer_phase _
  have caller : parent h = buyer v := by
    clear addr hit hit' res q wp big t
    dsimp only [parent,h]
    omega
  exact ⟨v,w,h,t,big,wp,addr,res,q,caller,paid_4809 wp addr caller q⟩

#print axioms selector_one
#print axioms paid_4809
#print axioms paid_475
#print axioms paid_929
#print axioms selector_one_w7
#print axioms charged_4809
#print axioms exact_margin_4809
#print axioms w_address_4809
#print axioms cofinal_4809

end CollatzConjecture.Ray40Depth8430Purchases
