import Collatz.Community.Ledger.SuffixSafeDyadicBranch
import Collatz.Community.Ledger.SuffixSafeBandDefectWitness

namespace CollatzConjecture.SuffixSafeWallet.DyadicFrequency

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
private def table : Array ℕ := #[0,15,16,59,17,74,3,13,18,0,75,10,0,5,14,0,1,12,0,9,19,0,11,8,0,7,6,2,15,16,0,0,2,0,13,0,0,3,10,0,5,17,0,1,12,0,9,4,0,11,8,59,7,6,3,15,16,0,17,2,0,13,0,0,3,10,0,5,14,0,1,12,0,9,4,2,11,74,0,7,6,0,18,16,0,0,2,0,13,0,0,3,10,0,5,14,0,1,12,59,9,4,3,11,8,0,7,6,0,15,16,0,17,17,0,13,18,0,3,10,0,5,14,2,1,12,0,9,4,0,11,8,0,7,6,0,15,16,0,0,2,0,13,0,0,3,10,59,5,74,3,1,12,0,75,4,0,11,8,0,7,6,0,15,19,0,17,2,0,13,0,2,3,10,0,5,14,0,1,12,0,9,4,0,11,17,0,7,6,0,15,16,0,0,2,59,13,0,3,3,10,0,5,14,0,4,12,0,9,4,0,11,8,0,7,6,0,15,16,2,17,74,0,13,18,0,18,10,0,5,14,0,1,12,0,9,4,0,11,8,0,7,6,59,15,16,3,0,2,0,13,0,0,4,10,0,5,17,0,1,12,0,9,4,0,11,8,2,7,6,0,15,16,0,17,2,0,13,0,0,3,10,0,5,14,0,1,12,0,9,4,59,11,74,3,7,6,0,75,16,0,4,2,0,13,0,0,3,19,0,5,14,0,1,12,2,9,4,0,11,8,0,7,6,0,15,16,0,17,17,0,13,18,0,3,10,0,5,14,59,1,12,3,9,4,0,11,8,0,7,6,0,15,16,0,0,2,0,13,0,0,3,10,2,5,74,0,1,12,0,18,4,0,11,8,0,7,6,0,15,16,0,17,2,0,13,0,59,3,10,3,5,14,0,1,12,0,9,4,0,11,17,0,7,6,0,15,16,0,0,2,2,13,0,0,3,10,0,5,14,0,1,12,0,9,4,0,11,8,0,7,6]
private def v (n : ℕ) := table[n%432]!
private def H (n : ℕ) := (n+1)^35*2^(v n)
private abbrev Pays (x y a b : ℕ) := a^35*2^(v y) ≤ 2^36*b^35*2^(v x)

private theorem ordinaryChecks : ∀ i : Fin 864,
    (if i.val%2=0 then Pays i (i.val/2) 2 3 ∧ Pays (i.val/2) i 2 1
    else Pays i ((3*i.val+1)/2) 3 2 ∧ Pays ((3*i.val+1)/2) i 2 3) := by decide +kernel

private theorem gateChecks : ∀ i : Fin 432, i.val%144=10 →
    Pays i (9*i.val-1) 9 1 ∧ Pays (9*i.val-1) i 1 8 := by decide +kernel

private theorem liftPay {x y x' y' a b : ℕ} (hx : x%432=x'%432) (hy : y%432=y'%432)
    (paid : Pays x' y' a b) : Pays x y a b := by
  simpa only [Pays,v,hx,hy] using paid

private theorem numeric_bound {X Y fx fy a b : ℕ} (pos : 0 < b) (rate : b*Y ≤ a*X)
    (paid : a^35*fy ≤ 2^36*b^35*fx) : Y^35*fy ≤ 2^36*(X^35*fx) := by
  have h : b^35*(Y^35*fy) ≤ b^35*(2^36*(X^35*fx)) := calc
    b^35*(Y^35*fy) = (b*Y)^35*fy := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ (a*X)^35*fy := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rate 35)
    _ = (a^35*fy)*X^35 := by rw [mul_pow,Nat.mul_right_comm]
    _ ≤ (2^36*b^35*fx)*X^35 := Nat.mul_le_mul_right _ paid
    _ = b^35*(2^36*(X^35*fx)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h (by positivity)

private theorem bound {x y a b : ℕ} (pos : 0<b) (rate : b*(y+1)≤a*(x+1)) (paid : Pays x y a b) :
    H y≤2^36*H x := numeric_bound (X:=x+1) (Y:=y+1) (fx:=2^(v x)) (fy:=2^(v y)) pos rate paid

private theorem ordinary_rates (n : ℕ) (pos : 0<n) :
    H (shortcutStep n)≤2^36*H n ∧ H n≤2^36*H (shortcutStep n) := by
  have tab := ordinaryChecks ⟨n%864,Nat.mod_lt _ (by decide)⟩
  dsimp only at tab
  by_cases he : Even n
  · have ev := Nat.even_iff.mp he
    have e : (n%864)%2=0 := by omega
    rw [if_pos e] at tab
    rw [shortcutStep,if_pos he]
    have x : n%432=n%864%432 := by omega
    have y : (n/2)%432=(n%864/2)%432 := by omega
    exact ⟨bound (by decide : 0<3) (by omega) (liftPay x y tab.1),
      bound (by decide : 0<1) (by omega) (liftPay y x tab.2)⟩
  · have odd : n%2≠0 := fun h => he (Nat.even_iff.mpr h)
    have e : (n%864)%2≠0 := by omega
    rw [if_neg e] at tab
    rw [shortcutStep,if_neg he]
    have x : n%432=n%864%432 := by omega
    have y : ((3*n+1)/2)%432=((3*(n%864)+1)/2)%432 := by omega
    exact ⟨bound (by decide : 0<2) (by omega) (liftPay x y tab.1),
      bound (by decide : 0<3) (by omega) (liftPay y x tab.2)⟩

private theorem gate_rates (B : ℕ) (profile : B%144=10) :
    H (9*B-1)≤2^36*H B ∧ H B≤2^36*H (9*B-1) := by
  have e : (B%432)%144=10 := by omega
  have tab := gateChecks ⟨B%432,Nat.mod_lt _ (by decide)⟩ e
  have x : B%432=B%432%432 := by omega
  have y : (9*B-1)%432=(9*(B%432)-1)%432 := by omega
  exact ⟨bound (by decide : 0<1) (by omega) (liftPay x y tab.1),
    bound (by decide : 0<8) (by omega) (liftPay y x tab.2)⟩

private theorem dart_rate {x y : ℕ} (d : Dart x y) : H x≤2^36*H y := by
  cases d with
  | forward c =>
    cases c with
    | ordinary n pos => exact (ordinary_rates n pos).2
    | gate B _ s => exact (gate_rates B (TriplingOneFamilySparseRequests.sparse_profile s)).2
  | backward c =>
    cases c with
    | ordinary n pos => exact (ordinary_rates n pos).1
    | gate B _ s => exact (gate_rates B (TriplingOneFamilySparseRequests.sparse_profile s)).1

private theorem walk_rate {x y : ℕ} (p : Walk x y) : H x≤2^(36*p.length)*H y := by
  induction p with
  | nil => simp [Walk.length]
  | cons d tail ih =>
    have b := (dart_rate d).trans (Nat.mul_le_mul_left (2^36) ih)
    simpa only [Walk.length,Nat.mul_add,Nat.mul_one,pow_add,←Nat.mul_assoc,
      Nat.mul_comm (2^36) (2^(36*tail.length))] using b

/-- For any starting value and any number of doublings the original distance
must grow at least at slope 35/36, up to the explicit absolute constant. -/
theorem length_floor {m : ℕ} (hm : 0 < m) (k : ℕ) (p : Walk (2^k*m) 1) :
    35*k ≤ 36*p.length+50 := by
  have floor : (2^k)^35 ≤ (2^k*m+1)^35 :=
    Nat.pow_le_pow_left (by have := Nat.le_mul_of_pos_right (2^k) hm; omega) _
  have extra : 0<2^(v (2^k*m)) := by positivity
  have g := floor.trans (Nat.le_mul_of_pos_right _ extra)
  have w := g.trans (walk_rate p)
  have atOne : H 1=2^50 := by decide +kernel
  rw [atOne,←pow_add,←pow_mul,Nat.mul_comm k 35] at w
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp w

noncomputable def badCount (R : Reachability) (m D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => badCount R m D k + if distance R (2^(k+1)*m)+D ≤ distance R (2^k*m) then 1 else 0

private theorem telescopes (R : Reachability) (m D k : ℕ) (hm : 0 < m) :
    (D+1)*badCount R m D k + distance R (2^k*m) ≤ k+distance R m := by
  induction k with
  | zero => simp [badCount]
  | succ k ih =>
    have u := even_lift_distance R (m:=2^k*m) (by positivity)
    have e : 2*(2^k*m)=2^(k+1)*m := by rw [pow_succ]; ring
    rw [e] at u
    rw [badCount]
    split <;> rename_i test
    · rw [Nat.mul_add,Nat.mul_one];omega
    · simp only [Nat.add_zero];omega

/-- A finite count at every root, including finite prefixes of any length.
For fixed m the upper density of size-D losses is at most 1/(36(D+1)). -/
theorem loss_frequency (R : Reachability) (m D k : ℕ) (hm : 0 < m) :
    36*((D+1)*badCount R m D k) ≤ k+36*distance R m+50 := by
  obtain ⟨p,_,len⟩ := minimizing_walk R (n:=2^k*m) (by positivity)
  have lo := length_floor hm k p
  rw [len] at lo
  have hi := telescopes R m D k hm
  omega

end CollatzConjecture.SuffixSafeWallet.DyadicFrequency
