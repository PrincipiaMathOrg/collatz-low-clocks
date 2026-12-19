import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Ledger.BasinDensityBridge

namespace CollatzConjecture.Row314GuardedSeedReachability

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

open Function
open Row314CommonRank (parent)
open Row314PositiveSeedNeighborhoods (Family OnCycle Ready)
open Row314BatchSeedCriterion (Covered)
open Row314ResidualBuyerRank (Source)

private theorem cycle_of_one (j : ℕ) : OnCycle (shortcutStep^[j] 1) := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · rw [h]
      exact .inr (by decide +kernel)
    · rw [h]
      exact .inl (by decide +kernel)

private theorem on_cycle_after {x i j : ℕ} (reach : shortcutStep^[i] x=1)
    (later : i≤j) : OnCycle (shortcutStep^[j] x) := by
  rw [show j=j-i+i by omega,iterate_add_apply,reach]
  exact cycle_of_one _

private theorem seed_size (a j : ℕ) (clock : a≤j) : parent a≤288*2^j := by
  have size : a+1≤2^a := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  have larger := size.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) clock)
  unfold parent
  omega

private theorem reaches_of_on_cycle {x j : ℕ}
    (cycle : OnCycle (shortcutStep^[j] x)) : ReachesOne x := by
  apply (reachesOne_iff_shortcut x).mpr
  rcases cycle with one | two
  · exact ⟨j,one⟩
  · refine ⟨j+1,?_⟩
    rw [iterate_succ_apply',two]
    decide +kernel

/-- A centre has a suitable common clock at every prescribed depth
    exactly when both of its arms reach one. -/
theorem exists_ready_clock_iff {a J : ℕ} :
    (∃ j, J≤j ∧ parent a≤288*2^j ∧ Ready a j) ↔
      (ReachesOne (parent a) ∧ ReachesOne (9*parent a-1)) := by
  constructor
  · rintro ⟨j,_,_,ready⟩
    exact ⟨reaches_of_on_cycle ready.1,reaches_of_on_cycle ready.2⟩
  · rintro ⟨lower,upper⟩
    obtain ⟨lo,hitLo⟩ := (reachesOne_iff_shortcut _).mp lower
    obtain ⟨hi,hitHi⟩ := (reachesOne_iff_shortcut _).mp upper
    let j := a+lo+hi+J
    refine ⟨j,by omega,seed_size a j (by omega),⟨?_,?_⟩⟩
    · exact on_cycle_after hitLo (by omega)
    · exact on_cycle_after hitHi (by omega)

/-- A family index with two convergent arms is covered by the canonical
    seed criterion at displacement zero. -/
theorem covered_of_both_arms_reach_one {a : ℕ} (family : Family a)
    (lower : ReachesOne (parent a)) (upper : ReachesOne (9*parent a-1)) :
    Covered a := by
  obtain ⟨j,later,small,ready⟩ := (exists_ready_clock_iff (a:=a) (J:=3)).mpr ⟨lower,upper⟩
  exact ⟨a,j,0,family,later,small,ready,by simp⟩

/-- The exact Source.seed field forbids two convergent arms in this family. -/
theorem not_both_reach_of_source {a : ℕ} (family : Family a) (source : Source a) :
    ¬(ReachesOne (parent a) ∧ ReachesOne (9*parent a-1)) :=
  fun both => source.seed (covered_of_both_arms_reach_one family both.1 both.2)

theorem source_bridge_not_both_reach_one {t : ℕ} (source : Source (2^24*t)) :
    ¬(ReachesOne (82+576*2^23*t) ∧ ReachesOne (9*(82+576*2^23*t)-1)) := by
  have family : Family (2^24*t) := .inl (by omega)
  have address : parent (2^24*t)=82+576*2^23*t := by unfold parent; ring
  simpa only [address] using not_both_reach_of_source family source

/-- A verified family seed cylinder transfers to the bridge parameter
after cancelling the 24 fixed binary digits of its physical index. -/
theorem covered_bridge_of_seed {s j : ℕ} (later : 3≤j)
    (small : parent (2^24*s)≤288*2^j) (seed : Ready (2^24*s) j) (w : ℕ) :
    Covered (2^24*(s+2^(j+5456)*w)) := by
  refine ⟨2^24*s,j,w,.inl (by omega),later,small,seed,?_⟩
  have powEq : (2:ℕ)^24*2^(j+5456)=2^(j+5480) := by
    rw [←pow_add,show 24+(j+5456)=j+5480 by omega]
  rw [Nat.mul_add,←Nat.mul_assoc,powEq]

/-- The published small-seed table already gives the requested exclusion. -/
theorem source_bridge_not_dvd_5692 {t : ℕ} (source : Source (2^24*t)) :
    ¬(2:ℕ)^5692 ∣ t := by
  rintro ⟨w,hw⟩
  apply source.seed
  rw [hw,←Nat.mul_assoc,←pow_add]
  simpa only [zero_add] using
    (Row314BatchSeedCriterion.covered_small (a:=0) (by decide) (.inl rfl) w)

theorem seed_zero_ready_88 : Ready 0 88 := by decide +kernel

theorem seed_zero_first_ready (j : ℕ) (ready : Ready 0 j) : 88≤j := by
  by_contra short
  have noEarlier : ∀ i : Fin 88, ¬OnCycle (shortcutStep^[i.val] (9*parent 0-1)) := by
    unfold OnCycle
    decide +kernel
  exact noEarlier ⟨j,Nat.lt_of_not_ge short⟩ ready.2

theorem covered_from_zero_seed_iff (t : ℕ) :
    (∃ j w, 3≤j ∧ parent 0≤288*2^j ∧ Ready 0 j ∧ 2^24*t=2^(j+5480)*w) ↔
      (2:ℕ)^5544 ∣ t := by
  constructor
  · rintro ⟨j,w,_,_,ready,eq⟩
    have later := seed_zero_first_ready j ready
    have factor : (2:ℕ)^(j+5480)=(2^24*2^5544)*2^(j-88) := by
      rw [←pow_add,←pow_add]
      congr 1
      omega
    refine ⟨2^(j-88)*w,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:ℕ)^24)
    simpa only [factor,Nat.mul_assoc] using eq
  · rintro ⟨w,hw⟩
    refine ⟨88,w,by decide,by decide +kernel,seed_zero_ready_88,?_⟩
    rw [hw,←Nat.mul_assoc,←pow_add]

theorem source_bridge_not_dvd_5544 {t : ℕ} (source : Source (2^24*t)) :
    ¬(2:ℕ)^5544 ∣ t := by
  intro div
  obtain ⟨j,w,later,small,ready,address⟩ := (covered_from_zero_seed_iff t).mpr div
  exact source.seed ⟨0,j,w,.inl rfl,later,small,ready,by simpa only [zero_add] using address⟩

theorem source_bridge_excludes_one_seed {w : ℕ} :
    ¬Source (2^24*(1+2^5657*w)) := by
  intro source
  apply source.seed
  exact covered_bridge_of_seed (s:=1) (j:=201) (by decide) (by decide +kernel) (by decide +kernel) w

#print axioms exists_ready_clock_iff
#print axioms covered_of_both_arms_reach_one
#print axioms not_both_reach_of_source
#print axioms source_bridge_not_both_reach_one
#print axioms covered_bridge_of_seed
#print axioms source_bridge_not_dvd_5692
#print axioms seed_zero_first_ready
#print axioms covered_from_zero_seed_iff
#print axioms source_bridge_not_dvd_5544
#print axioms source_bridge_excludes_one_seed
end CollatzConjecture.Row314GuardedSeedReachability
