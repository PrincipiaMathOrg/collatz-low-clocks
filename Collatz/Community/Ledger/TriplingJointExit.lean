import Collatz.Community.Ledger.ThreeRowDenseMergers
import Collatz.Community.Ledger.TriplingMersenneIndexPrecision

/-! Simultaneous post-center mergers. No purchased edges. -/
namespace CollatzConjecture.TriplingJointExit
open Function TriplingMersenneIndexPrecision
open private unit_iterate from Collatz.Community.Ledger.ThreeRowDenseMergers
open private ordered_merger from Collatz.Community.Ledger.ThreeRowDenseMergers

set_option maxHeartbeats 1500000

def Hit (t y m : ℕ) : Prop :=
  shortcutStep^[t] (y*m-1) = shortcutStep^[t] (27*(y*m)-1)

theorem later {t y m : ℕ} (h : Hit t y m) (s : ℕ) : Hit (s+t) y m := by
  unfold Hit at *
  rw [iterate_add_apply, iterate_add_apply, h]

/-- Refine the current parameter without changing the earlier successes. -/
theorem refine_one (d A b : ℕ) (hA : Odd A) (hb : 0 < b) (hu : 3 ∣ b) :
    ∃ e r t : ℕ, ∀ n : ℕ,
      Hit t (2^d*A*(2^e*n+r)+b) 1 := by
  let i := shortcutOddCount d (b-1)
  let j := shortcutOddCount d (27*b-1)
  let a := shortcutStep^[d] (b-1)
  let c := shortcutStep^[d] (27*b-1)
  have ha : ¬3 ∣ a := unit_iterate (by omega) d
  have hc : ¬3 ∣ c := unit_iterate (by omega) d
  have lower (m : ℕ) : shortcutStep^[d] (2^d*A*m+b-1) = 3^i*A*m+a := by
    rw [show 2^d*A*m+b-1 = b-1+2^d*(A*m) by rw [mul_assoc]; omega,
      shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
    dsimp [i,a]
    ring
  have upper (m : ℕ) : shortcutStep^[d] (27*(2^d*A*m+b)-1) = 3^(j+3)*A*m+c := by
    have eqn : 27*(2^d*A*m+b)-1 = 27*b-1+2^d*(27*A*m) := by
      rw [show 27*(2^d*A*m+b) = 2^d*(27*A*m)+27*b by ring]
      omega
    rw [eqn, shortcutIterate_add_pow, shortcutSlope_eq_three_pow, pow_add]
    dsimp [j,c]
    ring
  have pair : ∃ e r t : ℕ, ∀ n : ℕ,
      shortcutStep^[t] (3^i*A*(2^e*n+r)+a) =
        shortcutStep^[t] (3^(j+3)*A*(2^e*n+r)+c) := by
    by_cases h : i ≤ j+3
    · exact ordered_merger A a c i (j+3) hA h hc
    · obtain ⟨e,r,t,hr⟩ := ordered_merger A c a (j+3) i hA (by omega) ha
      exact ⟨e,r,t,fun n => (hr n).symm⟩
  obtain ⟨e,r,t,h⟩ := pair
  refine ⟨e,r,t+d,fun n => ?_⟩
  unfold Hit
  rw [mul_one, iterate_add_apply, iterate_add_apply, lower, upper]
  exact h n

theorem simultaneous (ms : List ℕ) (pos : ∀ m ∈ ms, 0 < m) (d r : ℕ) :
    ∃ D R t : ℕ, ∀ n : ℕ, ∀ m ∈ ms,
      Hit t (24*(2^d*(2^D*n+R)+r)+9) m := by
  induction ms with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons a ms ih =>
    have pa := pos a (by simp)
    obtain ⟨k,v,ov,hv⟩ := Nat.exists_eq_two_pow_mul_odd pa.ne'
    obtain ⟨D,R,t,h⟩ := ih (fun m hm => pos m (by simp [hm]))
    let b := 24*(2^d*R+r)+9
    obtain ⟨e,s,u,g⟩ := refine_one (d+D+3+k) (3*v) (b*a)
      ((by decide : Odd (3:ℕ)).mul ov) (by dsimp [b]; positivity)
      (dvd_mul_of_dvd_left (by dsimp [b]; omega) a)
    refine ⟨D+e,2^D*s+R,u+t,?_⟩
    intro n m hm
    have eq : 2^(D+e)*n+(2^D*s+R) = 2^D*(2^e*n+s)+R := by rw [pow_add]; ring
    rw [eq]
    rcases List.mem_cons.mp hm with rfl|hm
    · have f := g n
      rw [show 2^(d+D+3+k)*(3*v)*(2^e*n+s)+b*m =
          (24*(2^d*(2^D*(2^e*n+s)+R)+r)+9)*m by
            dsimp [b]; rw [hv,pow_add,pow_add,pow_add]; ring] at f
      rw [Nat.add_comm u t]
      apply later
      simpa only [Hit,mul_one] using f
    · exact later (h _ m hm) u

private theorem center_three (j : ℕ) : 3 ∣ centerPower j :=
  dvd_pow_self _ (by omega : 250+4374*j ≠ 0)

/-- The successful indices include an entire subprogression of each prescribed
progression, with a single post-exit clock and any prescribed lower bound. -/
theorem indices (ms : List ℕ) (pos : ∀ m ∈ ms, 0 < m)
    (a M N : ℕ) (pM : 0 < M) :
    ∃ b S t : ℕ, 0 < S ∧ ∀ z : ℕ,
      let j := b+S*z
      N ≤ j ∧ j ≡ a [MOD M] ∧ ∀ m ∈ ms, Hit t (centerPower j) m := by
  obtain ⟨d,q,oq,eq⟩ := Nat.exists_eq_two_pow_mul_odd pM.ne'
  have pq : 0 < q := by obtain ⟨w,hw⟩ := oq; omega
  obtain ⟨r,hr⟩ : ∃ r, centerPower a = 24*r+9 := by
    have := center_mod_eight a
    have := center_three a
    exact ⟨centerPower a / 24, by omega⟩
  obtain ⟨D,R,t,h⟩ := simultaneous ms pos d r
  let k := d+D
  let Y := 24*(2^d*R+r)+9
  obtain ⟨i,hi,_⟩ := full_image k Y (by dsimp [Y]; omega)
  have back : Y ≡ centerPower a [MOD 2^(d+3)] := by
    rw [hr]
    symm
    apply (Nat.modEq_iff_exists_eq_add (by dsimp [Y]; omega : 24*r+9 ≤ Y)).mpr
    exact ⟨3*R, by dsimp [Y]; rw [pow_add]; ring⟩
  have ia : i.val ≡ a [MOD 2^d] := by
    apply (precision d _ _).mp
    exact (hi.of_dvd (pow_dvd_pow 2 (by dsimp [k]; omega))).trans back
  have cp : (2^k).Coprime q := oq.coprime_two_left.pow_left k
  let w := Nat.chineseRemainder cp i.val a
  let S := 2^k*q
  let b := w.val+S*(Y+N)
  have ps : 0 < S := by dsimp [S]; positivity
  refine ⟨b,S,t,ps,fun z => ?_⟩
  let j := b+S*z
  have lower : Y+N ≤ j := by
    have := Nat.le_mul_of_pos_left (Y+N) ps
    dsimp [j,b]; omega
  have jw : j ≡ w.val [MOD 2^k*q] := by
    have e : j = w.val + (2^k*q)*(Y+N+z) := by dsimp [j,b,S]; ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨ji,ja⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cp).mpr jw
  have ji' := ji.trans w.property.1
  have modM : j ≡ a [MOD M] := by
    rw [eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (oq.coprime_two_left.pow_left d)).mp
      ⟨(ji'.of_dvd (pow_dvd_pow 2 (by dsimp [k]; omega))).trans ia,ja.trans w.property.2⟩
  refine ⟨show N ≤ j by omega, modM,?_⟩
  have ge : Y ≤ centerPower j := by
    have := Nat.lt_pow_self (n:=250+4374*j) (by decide : 1 < 3)
    unfold centerPower; omega
  have congr : centerPower j ≡ Y [MOD 2^(k+3)*3] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_left _)).mp
    exact ⟨((precision k _ _).mpr ji').trans hi, (center_three j).modEq_zero_nat.trans
      (show 3 ∣ Y by dsimp [Y]; omega).modEq_zero_nat.symm⟩
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_exists_eq_add ge).mp congr.symm
  have form : centerPower j = 24*(2^d*(2^D*n+R)+r)+9 := by
    rw [hn]
    dsimp [Y,k]
    rw [pow_add,pow_add]
    ring
  change ∀ m ∈ ms, Hit t (centerPower j) m
  rw [form]
  exact h n

#print axioms indices
end CollatzConjecture.TriplingJointExit
