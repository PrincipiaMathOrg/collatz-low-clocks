import Collatz.Community.Ledger.FinitePeriodBootstrap

/-! The exact 129-bit period cap consumed by the written 181 argument.
Reuses the canonical no-Rhin least-clock bootstrap and the elementary clock
iteration of initial_resources_179, with their original authors' credit.
The generic geometric estimate has arbitrary horizon and root bound; only
the final arithmetic specialization uses 180. No convergence input, growth
certificate, rise table, incoming-rise bound or new analytic result is used.
This formalizes the existing written bootstrap; it is not a new count record.
GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181
open Finset HeavyCyclic HercherFloor Fin.CommRing
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
noncomputable section

/-- Every actual cycle's period is bounded by the elementary clock sum
at any chosen minimum, for every finite horizon majorizing its heavy count. -/
theorem period_le_geometric (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (s : Fin (heavy w).card)
    (M : ℕ) (hm : (heavy w).card ≤ M) (R : ℝ)
    (hclock : actualClock w s ≤ R) :
    (w.length:ℝ) ≤ R*(geom M:ℝ) := by
  have hcard : 0 < (heavy w).card := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
  have hR : 0 ≤ R := (actualClock_pos w hd s).le.trans hclock
  have hiter (j : ℕ) : actualClock w (s+(j:Fin (heavy w).card)) ≤
      (1585/1000:ℝ)^j*actualClock w s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h0 := actualClock_step w ha hd hi (s+(j:Fin (heavy w).card))
      have hstep : actualClock w (s+((j+1:ℕ):Fin (heavy w).card)) ≤
          delta*actualClock w (s+(j:Fin (heavy w).card)) := by
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using h0
      calc
        _ ≤ delta*actualClock w (s+(j:Fin (heavy w).card)) := hstep
        _ ≤ (1585/1000:ℝ)*actualClock w (s+(j:Fin (heavy w).card)) :=
          mul_le_mul_of_nonneg_right delta_crude.2 (actualClock_pos w hd _).le
        _ ≤ (1585/1000:ℝ)*((1585/1000:ℝ)^j*actualClock w s) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1585/1000:ℝ)^(j+1)*actualClock w s := by rw [pow_succ];ring
  have hperiod := actual_period_le_clock w ha hd hi (Finset.card_pos.mp hcard)
  have hsplit := cyclic_sum_split (actualClock w) s (H:=0) (Nat.zero_le _)
  simp only [sum_range_zero,Nat.cast_zero,add_zero,zero_add,Nat.sub_zero] at hsplit
  rw [hsplit] at hperiod
  have hgeomQ : geom (heavy w).card ≤ geom M := by
    unfold geom
    exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun j _ _ => by positivity)
  have hgeom : (geom (heavy w).card:ℝ) ≤ (geom M:ℝ) := by exact_mod_cast hgeomQ
  calc
    _ ≤ ∑ j∈range (heavy w).card,actualClock w (s+(j:Fin (heavy w).card)) := hperiod
    _ ≤ ∑ j∈range (heavy w).card,(1585/1000:ℝ)^j*R :=
      sum_le_sum fun j _ => (hiter j).trans (mul_le_mul_of_nonneg_left hclock (by positivity))
    _ = R*(geom (heavy w).card:ℝ) := by rw [←sum_mul,geom_real];ring
    _ ≤ R*(geom M:ℝ) := mul_le_mul_of_nonneg_left hgeom hR

/-- Pure exact arithmetic; this is the cutoff used by the incoming-rise
budget of the frozen 181 certificate. -/
theorem clock_sum_180_lt_129 : (345:ℚ)*geom 180 < (2:ℚ)^129 := by
  norm_num [geom,sum_range_succ]

/-- The required initial period and least-clock bounds follow solely
from actual nontrivial cycle structure and m≤180. F71 is not an input. -/
theorem initial_resources_181 (w : List ℕ)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card ≤ 180) :
    w.length < 2^129 ∧
      ∃ s : Fin (heavy w).card,
        (∀ i,endpoint w s ≤ endpoint w i) ∧ actualClock w s ≤ 345 := by
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hcard : 0 < (heavy w).card := by rw [card_heavy];omega
  let : NeZero (heavy w).card := ⟨Nat.ne_of_gt hcard⟩
  obtain ⟨s,hs,_,hclock⟩ := CycleBootstrapWithoutRhin.least_endpoint_and_clock
    w ha hd hi hne (by omega)
  have hperiod := period_le_geometric w ha hd hi s 180 hm 345 hclock
  have hcap : (345:ℝ)*(geom 180:ℝ) < (2:ℝ)^129 := by exact_mod_cast clock_sum_180_lt_129
  have hk : w.length < 2^129 := by exact_mod_cast hperiod.trans_lt hcap
  exact ⟨hk,s,hs,hclock⟩

#print axioms period_le_geometric
#print axioms clock_sum_180_lt_129
#print axioms initial_resources_181
end
end CollatzConjecture.Minima181
