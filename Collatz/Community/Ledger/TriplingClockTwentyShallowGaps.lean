import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn

/-! Three shallow clock-twenty profiles outside the existing lower-donor thresholds. -/
namespace CollatzConjecture.TriplingClockTwentyShallowGaps
open TriplingAffineRoute
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private def exponent (i : Fin 3) : ℕ := if i.val=2 then 5 else 3
private def modulus (i : Fin 3) : ℕ := 2^(i.val+21)
private def stride (i : Fin 3) : ℕ := 9*modulus i
private def target (i : Fin 3) : ℕ := 2^i.val*1048577
private def seed (i : Fin 3) : ℕ := match i.val with
  | 0 => 18602515
  | 1 => 20427814
  | _ => 59531500

private def word (i : Fin 3) : List ℕ :=
  let s := match i.val with
    | 0 => "OOHHOOHOHOHOHOHOHOHOOIIDIDIDIDDDIDDIDROOHHHOHOHOHOHOHHI"
    | 1 => "HOOHHOOHOHOHOHOHOHOHOOIIDIDIDIDDDIDDIDROOHHHOHOHOHOHOHH"
    | _ => "HHOOHOOHHHOOHOHOHOHOHOOIIDIDIDIDDDIRH"
  s.toList.map fun c => match c with
    | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def Good (i : Fin 3) : Prop :=
  0 < seed i ∧ seed i < stride i ∧ seed i%9=1 ∧
  (3^exponent i*seed i)%modulus i=target i ∧ target i < modulus i ∧
  Nat.gcd (modulus i) (3^exponent i)=1 ∧ Nat.Coprime 9 (modulus i) ∧
  (exponent i=i.val+2 ∨ exponent i=i.val+3) ∧
  38*3^exponent i≤2^(i.val+20) ∧
  checkIntervalRoute (seed i) (stride i) 1 38 (word i)=true
private instance (i : Fin 3) : Decidable (Good i) := by unfold Good;infer_instance
private theorem checked : ∀ i : Fin 3, Good i := by decide +kernel

private theorem row {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i : Fin 3) {B u v : ℕ} (base : B=2^i.val*u)
    (physical : 3^exponent i*u=1+2^20*v) (odd : Odd v) (admitted : B%9=1)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  obtain ⟨pos,small,r9,r2,targetSmall,gcd,coprime,phase,cap,valid⟩ := checked i
  have oddCong : 3^exponent i*u ≡ 1048577 [MOD 2097152] := by
    change (3^exponent i*u)%2097152=1048577
    rw [physical]
    obtain ⟨t,ht⟩ := odd
    clear * - ht;omega
  have modEq : modulus i=2^i.val*2097152 := by unfold modulus;rw [pow_add];rfl
  have scale : 3^exponent i*B=2^i.val*(3^exponent i*u) := by rw [base];ring
  have scaleCong : 3^exponent i*B ≡ target i [MOD modulus i] := by
    rw [modEq,scale]
    exact oddCong.mul_left' (2^i.val)
  have seedCong : 3^exponent i*seed i ≡ target i [MOD modulus i] := by
    change (3^exponent i*seed i)%modulus i=target i%modulus i
    rw [r2,Nat.mod_eq_of_lt targetSmall]
  have cancel := Nat.ModEq.cancel_left_div_gcd (by unfold modulus;positivity : 0 < modulus i)
    (scaleCong.trans seedCong.symm)
  rw [gcd,Nat.div_one] at cancel
  have ternary : B ≡ seed i [MOD 9] := admitted.trans r9.symm
  have combined := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨ternary,cancel⟩
  change B%stride i=seed i%stride i at combined
  rw [Nat.mod_eq_of_lt small] at combined
  let j:=B/stride i
  have coord : seed i+stride i*j=B := by
    dsimp only [j]
    rw [←combined,Nat.mod_add_div]
  have rank : B≤W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  obtain ⟨y,yp,fee,labels⟩ := interval_route_sound hp hw valid j
    (by simpa only [one_mul,coord] using below)
  rw [coord] at labels
  have low := labels.trans (TriplingInitialInterval38.initial_interval hp hw below yp
    (fee.trans_le (by simpa only [one_mul,coord] using rank)))
  have smallV : 38*v < B := by
    have h1 : 2^20*(38*v) < 38*(3^exponent i*u) := by rw [physical];omega
    have h2 := Nat.mul_le_mul_right u cap
    have h3 : 38*(3^exponent i*u)≤2^20*B := by
      simpa only [base,pow_add,Nat.mul_assoc,Nat.mul_left_comm] using h2
    exact Nat.lt_of_mul_lt_mul_left (h1.trans_le h3)
  have upper := TriplingInitialInterval38.initial_interval hp hw below odd.pos (smallV.trans_le rank)
  have up : 0 < u := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at physical;omega
  have moved := triplingUpperHalving_upperLabel hp up (by decide : 2≤20) phase physical
  rw [←base] at moved
  exact low.trans (upper.symm.trans moved.symm)

/-- All admitted parents in the three stated physical profiles, with no
further cofactor conditions and with the original induction budget. -/
theorem threeShallowProfiles {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D B u v : ℕ} (profile : (d=0 ∧ D=3) ∨ (d=1 ∧ D=3) ∨ (d=2 ∧ D=5))
    (base : B=2^d*u) (physical : 3^D*u=1+2^20*v) (odd : Odd v) (admitted : B%9=1)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  rcases profile with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact row hp hw 0 base physical odd admitted below
  · exact row hp hw 1 base physical odd admitted below
  · exact row hp hw 2 base physical odd admitted below

#print axioms threeShallowProfiles
end CollatzConjecture.TriplingClockTwentyShallowGaps
