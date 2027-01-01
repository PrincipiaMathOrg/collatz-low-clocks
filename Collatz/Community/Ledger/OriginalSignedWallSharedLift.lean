import Collatz.Community.Ledger.TowerDescentPlacement

/-! # Cofinal intersections at every fixed binary grade

Keep any prescribed ternary cofactor class. A further binary address
puts the two paper sources near -8 and -45928. Their three- and
36-step ordinary prefixes both feed the negative fixed point, giving
the shared second odd run required for full sparse survival.
-/
namespace CollatzConjecture.OriginalSignedWallSharedLift

open Function
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

/-- The terminal cofactor q stays bounded independently of the desired
size of the original cofactor w. Arbitrary ternary precision s is retained. -/
theorem lift (d s a N : ℕ) : ∃ w>N, Odd w ∧ w≡a [MOD 3^s] ∧
    ∃ H q r : ℕ, 0<q ∧ q≤2^r ∧ 3^(d-11)*w+7=2^H*q ∧ 2*(d+r)+108≤H := by
  let F:=3^(d-11)
  let M:=3^s
  let R:=F*(a+2*M)+7
  let r:=Nat.size R
  let H:=2*(d+r)+109+N
  let P:=2^H
  have ppos : 0<P := by dsimp only [P];positivity
  have cop : P.Coprime (F*M) := by
    dsimp only [P,F,M];rw [←pow_add]
    exact (by decide : Nat.Coprime 2 3).pow _ _
  obtain ⟨t,small,addr⟩:=linear_class (p:=P) (a:=F*M) (b:=F*a+7) (t:=0) ppos cop
  let w:=a+M*(t+P)
  have tm : t+P≡t [MOD P] := by simp [Nat.ModEq]
  have z:=Nat.modEq_zero_iff_dvd.mp ((addr (t+P)).mpr tm)
  obtain ⟨q,eq⟩:=z
  have near : F*w+7=P*q := by
    calc _ = F*a+7+(F*M)*(t+P) := by dsimp only [w];ring
         _ = _ := eq
  have qp : 0<q := by
    by_contra! bad
    have zero : q=0 := by omega
    rw [zero,Nat.mul_zero] at near
    omega
  have mpos : 0<M := by dsimp only [M];positivity
  have wlarge : N<w := by
    have hn : N≤H := by dsimp only [H];omega
    have bound := hn.trans_lt (Nat.lt_two_pow_self (n:=H))
    have core := Nat.le_mul_of_pos_left (t+P) mpos
    dsimp only [w];change N<P at bound;omega
  have ph : w≡a [MOD 3^s] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
  have wle : w≤(a+2*M)*P := by
    have small' : t+P≤2*P := by omega
    have left:=Nat.mul_le_mul_left M small'
    have av:=Nat.le_mul_of_pos_right a ppos
    dsimp only [w]
    calc _ ≤ a*P+M*(2*P) := Nat.add_le_add av left
         _ = _ := by ring
  have qle : q≤R := by
    apply Nat.le_of_mul_le_mul_left _ ppos
    calc P*q = F*w+7 := near.symm
         _ ≤ F*((a+2*M)*P)+7*P := Nat.add_le_add (Nat.mul_le_mul_left _ wle) (Nat.le_mul_of_pos_right 7 ppos)
         _ = P*R := by dsimp only [R];ring
  have evenP : 2∣P := by
    dsimp only [P];exact dvd_pow_self _ (by dsimp only [H];omega)
  have even := evenP.trans (dvd_mul_right P q)
  rw [←near] at even
  have odd : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra bad
    have ev : 2∣w := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨i,wi⟩:=ev
    rw [wi,show F*(2*i)=2*(F*i) by ring] at even
    omega
  refine ⟨w,wlarge,odd,ph,H,q,r,qp,qle.trans ?_,near,?_⟩
  · exact (Nat.size_le.mp (le_refl (Nat.size R))).le
  · dsimp only [H];omega

#print axioms lift
end CollatzConjecture.OriginalSignedWallSharedLift
