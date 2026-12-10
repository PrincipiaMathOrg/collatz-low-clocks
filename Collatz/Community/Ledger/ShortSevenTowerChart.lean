import Collatz.Community.Ledger.ShortCanonicalTowerChart

/-!
# The seven-step entrance to the two canonical tower comparisons

At crest 109 modulo 128 the three ordinary prefixes end on proportional
odd towers. Their endpoints exchange the roles of the upper and lower
arms. One terminal phase then yields the exact first meeting.
-/
namespace CollatzConjecture.ShortSevenTowerChart

open Function
open TriplingProfile214ThickOriginalS (T odd_run_endpoint)
open TowerClockChart (Both FirstPair)

theorem entrance (a : ℕ) : let c := 109+128*a
    T^[7] (c-1)=9*(8+9*a)-1 ∧ T^[7] (3*c-1)=3*(8+9*a)-1 ∧
    T^[7] (9*c-1)=3*(8+9*a)-1 := by
  dsimp only
  have low := shortcutIterate_add_pow 7 108 a
  have adj := shortcutIterate_add_pow 7 326 (3*a)
  have gap := shortcutIterate_add_pow 7 980 (9*a)
  have x : T^[7] 108=71 ∧ shortcutSlope 7 108=81 := by decide +kernel
  have y : T^[7] 326=23 ∧ shortcutSlope 7 326=9 := by decide +kernel
  have z : T^[7] 980=23 ∧ shortcutSlope 7 980=3 := by decide +kernel
  change T^[7] (108+128*a)=T^[7] 108+shortcutSlope 7 108*a at low
  change T^[7] (326+128*(3*a))=T^[7] 326+shortcutSlope 7 326*(3*a) at adj
  change T^[7] (980+128*(9*a))=T^[7] 980+shortcutSlope 7 980*(9*a) at gap
  rw [x.1,x.2] at low
  rw [y.1,y.2] at adj
  rw [z.1,z.2] at gap
  rw [show 109+128*a-1=108+128*a by omega,
    show 3*(109+128*a)-1=326+128*(3*a) by omega,
    show 9*(109+128*a)-1=980+128*(9*a) by omega,low,adj,gap]
  omega

private theorem starts {c n v : ℕ} (eqn : 9*c+43=2^(n+7)*v) :
    T^[7] (c-1)=2^n*(9*v)-1 ∧ T^[7] (3*c-1)=2^n*(3*v)-1 ∧
    T^[7] (9*c-1)=2^n*(3*v)-1 := by
  have scaled : 9*c+43=128*(2^n*v) := by
    rw [eqn,pow_add]; ring
  have mod128 : 9*c+43 ≡ 9*109+43 [MOD 128] := by
    rw [scaled]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 128 _)).trans (by decide)
  have addr : c%128=109 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 128 9)
    (Nat.ModEq.add_right_cancel' 43 mod128)
  let a := c/128
  have form : 109+128*a=c := by dsimp only [a]; omega
  have eq : 8+9*a=2^n*v := by omega
  have h := entrance a
  dsimp only at h
  rw [form,eq,show 9*(2^n*v)=2^n*(9*v) by ring,
    show 3*(2^n*v)=2^n*(3*v) by ring] at h
  exact h

/-- The exact endpoints before the terminal phase test. -/
theorem relay_values {c n v : ℕ} (vp : 0<v) (eqn : 9*c+43=2^(n+7)*v) :
    T^[n+7] (c-1)=3^(n+2)*v-1 ∧ T^[n+7] (3*c-1)=3^(n+1)*v-1 ∧
    T^[n+7] (9*c-1)=3^(n+1)*v-1 := by
  obtain ⟨low,adj,gap⟩ := starts eqn
  simp only [iterate_add_apply,low,adj,gap,odd_run_endpoint n (9*v) (by positivity),
    odd_run_endpoint n (3*v) (by positivity)]
  constructor
  · exact congrArg (·-1) (by ring)
  · constructor <;> exact congrArg (·-1) (by ring)

theorem direct {c n v : ℕ} (vp : 0<v) (eqn : 9*c+43=2^(n+7)*v)
    (phase : 3*3^n*v%4=3) : Both c (n+9) ((9*3^n*v-1)/4) := by
  obtain ⟨low,adj,gap⟩ := starts eqn
  have done {y : ℕ} (up : T^[7] y=2^n*(3*v)-1) :
      FirstPair (c-1) y (n+9) ((9*3^n*v-1)/4) := by
    have h := ShortCanonicalTowerChart.finish (x:=c-1) (a:=3*v) (by positivity)
      (by rw [show 3*(3*v)=9*v by ring]; exact low) up
      (by rwa [show 3^n*(3*v)=3*3^n*v by ring])
    simpa only [show 3*(3^n*(3*v))=9*3^n*v by ring] using h
  exact ⟨done adj,done gap⟩

theorem total_clock {c n v : ℕ} (vp : 0<v) (eqn : 9*c+43=2^(n+7)*v)
    (phase : 3*3^n*v%4=3) (large : 3^(2*(n+9))≤c) :
    CanonicalTowerMeetings.SumOptimal c 3 (n+9) ∧ CanonicalTowerMeetings.SumOptimal c 9 (n+9) := by
  have hit := direct vp eqn phase
  constructor
  · intro i j lim
    exact OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (hit.adjacent.lower.trans hit.adjacent.upper.symm) hit.adjacent.earlier lim
  · intro i j lim
    exact OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (hit.gap.lower.trans hit.gap.upper.symm) hit.gap.earlier lim

#print axioms relay_values
#print axioms direct
#print axioms total_clock

end CollatzConjecture.ShortSevenTowerChart
