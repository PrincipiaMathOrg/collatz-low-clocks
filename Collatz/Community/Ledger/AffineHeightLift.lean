import Collatz.Community.Ledger.ThreeOriginalPrices
import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

namespace CollatzConjecture.AffineHeightLift

open Function

set_option maxHeartbeats 500000

private theorem affine_prefix (x y slope q : ℕ)
    (base : shortcutStep^[22] x = y) (factor : shortcutSlope 22 x = slope) :
    shortcutStep^[22] (x+4194304*q)=y+slope*q := by
  rw [show 4194304=2^22 by decide, shortcutIterate_add_pow, base, factor]

private theorem cycle (q : ℕ) :
    shortcutStep^[2] (1+4*q)=1+3*q := by
  rw [show 4=2^2 by decide, shortcutIterate_add_pow]
  have base : shortcutStep^[2] 1=1 := by decide +kernel
  have factor : shortcutSlope 2 1=3 := by decide +kernel
  rw [base,factor]

private theorem cycles (s a m : ℕ) :
    shortcutStep^[2*s] (1+2^(a+2*s)*m)=1+2^a*(3^s*m) := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1)=2*s+2 by omega, iterate_add_apply,
      show a+(2*s+2)=a+2*s+2 by omega, pow_add]
    rw [show 1+2^(a+2*s)*2^2*m=1+4*(2^(a+2*s)*m) by ring, cycle]
    rw [show 1+3*(2^(a+2*s)*m)=1+2^(a+2*s)*(3*m) by ring, ih, pow_succ]
    ring

private theorem final (m : ℕ) (phase : m%8=1) :
    shortcutStep^[4] (1+2*m)=shortcutStep^[5] (1+4*m) := by
  let q := m/8
  have form : m=1+8*q := by
    have split := Nat.mod_add_div m 8
    omega
  rw [form,
    show 1+2*(1+8*q)=3+2^4*q by ring,
    show 1+4*(1+8*q)=5+2^5*q by ring,
    shortcutIterate_add_pow, shortcutIterate_add_pow]
  have base : shortcutStep^[4] 3=shortcutStep^[5] 5 := by decide +kernel
  have factor : shortcutSlope 4 3=shortcutSlope 5 5 := by decide +kernel
  rw [base,factor]

private theorem donor_prefixes (X C : ℕ) (mass : 9*C = 2+4194304*X) :
    shortcutStep^[22] C=1+19683*X ∧ shortcutStep^[22] (9*C-1)=1+177147*X := by
  have inv : C+4194304*(5*C)=4660338+4194304*(2330169*X) := by
    calc
      _ = 2330169*(9*C) := by ring
      _ = _ := by rw [mass]; ring
  have rem := congrArg (fun x : ℕ => x%4194304) inv
  change (C+4194304*(5*C))%4194304=(4660338+4194304*(2330169*X))%4194304 at rem
  simp only [Nat.add_mul_mod_self_left] at rem
  change C%4194304=466034 at rem
  let q := C/4194304
  have form : C=466034+4194304*q := by
    simpa only [rem,q] using (Nat.mod_add_div C 4194304).symm
  have related : X=1+9*q := by
    have eq : 2+4194304*X=2+4194304*(1+9*q) := by
      calc
        _ = 9*C := mass.symm
        _ = _ := by rw [form]; ring
    exact Nat.mul_left_cancel (by decide : 0<4194304) (Nat.add_left_cancel eq)
  have upper : 9*C-1=1+4194304*X := by
    rw [mass]
    generalize 4194304*X = Z
    omega
  constructor
  · rw [form, affine_prefix 466034 19684 177147 q (by decide +kernel) (by decide +kernel), related]
    ring
  · rw [upper, affine_prefix 1 1 177147 X (by decide +kernel) (by decide +kernel)]

theorem contacts (s n B C : ℕ) (physical : B=20+2^(23+2*s)*n)
    (mass : 9*C+38=2*B) (phase : (3^s*n)%8=3) :
    shortcutStep^[26+2*s] B=shortcutStep^[27+2*s] C ∧
      shortcutStep^[26+2*s] (9*B-1)=shortcutStep^[27+2*s] (9*C-1) := by
  let Y := 2^(1+2*s)*n
  let X := 2^(2+2*s)*n
  have b : B=20+4194304*Y := by
    rw [physical, show 23+2*s=22+(1+2*s) by omega, pow_add]
    dsimp [Y]
    ring
  have upperB : 9*B-1=179+4194304*(9*Y) := by
    rw [b, show 4194304*(9*Y)=9*(4194304*Y) by ring]
    generalize 4194304*Y = Z
    omega
  have mx : X=2*Y := by
    dsimp [X,Y]
    rw [show 2+2*s=(1+2*s)+1 by omega,pow_succ]
    ring
  have mc : 9*C=2+4194304*X := by
    rw [b, show 2*(20+4194304*Y)=40+4194304*(2*Y) by ring, ←mx] at mass
    generalize 4194304*X = Z at mass ⊢
    omega
  obtain ⟨c, upperC⟩ := donor_prefixes X C mc
  have lowerB : shortcutStep^[22] B=1+19683*Y := by
    rw [b,affine_prefix 20 1 19683 Y (by decide +kernel) (by decide +kernel)]
  have upperB' : shortcutStep^[22] (9*B-1)=1+177147*Y := by
    rw [upperB,affine_prefix 179 1 19683 (9*Y) (by decide +kernel) (by decide +kernel)]
    ring
  have pair (b c k : ℕ) (hb : shortcutStep^[22] b=1+k*Y)
      (hc : shortcutStep^[22] c=1+k*X) (hk : (3^s*(k*n))%8=1) :
      shortcutStep^[26+2*s] b=shortcutStep^[27+2*s] c := by
    rw [show 26+2*s=4+(2*s+22) by omega, show 27+2*s=5+(2*s+22) by omega]
    simp only [iterate_add_apply, hb, hc]
    have y : 1+k*Y=1+2^(1+2*s)*(k*n) := by dsimp [Y]; ring
    have x : 1+k*X=1+2^(2+2*s)*(k*n) := by dsimp [X]; ring
    rw [y,x,cycles,cycles]
    exact final (3^s*(k*n)) hk
  have phase_mul (k : ℕ) (hk : k%8=3) : (3^s*(k*n))%8=1 := by
    rw [show 3^s*(k*n)=k*(3^s*n) by ring, Nat.mul_mod, hk,phase]
  exact ⟨pair B C 19683 lowerB c (phase_mul 19683 (by decide)),
    pair (9*B-1) (9*C-1) 177147 upperB' upperC (phase_mul 177147 (by decide))⟩

#print axioms contacts

end CollatzConjecture.AffineHeightLift

namespace CollatzConjecture.AffineHeightLift

open Function TriplingNineStackedThree

def modulus : ℕ := 648

/-- A representative of the simultaneous dyadic and ternary cofactor conditions. -/
def cofactorResidue (s : ℕ) : ℕ :=
  let i := s%54
  (81 * 3^(i+1) + 568*23*41^(19+2*i)) % modulus

private theorem bounded_phases :
    (List.range 54).all (fun i => decide (0 < cofactorResidue i ∧
      cofactorResidue i%2=1 ∧ 3^i*cofactorResidue i%8=3 ∧
      2^(19+2*i)*cofactorResidue i%81=23)) = true := by decide +kernel

theorem phases (s n : ℕ) (addr : n%modulus=cofactorResidue s) :
    n%2=1 ∧ (3^s*n)%8=3 ∧ (2^(19+2*s)*n)%81=23 := by
  let i := s%54
  have small : i<54 := Nat.mod_lt _ (by decide)
  obtain ⟨_,odd,dy,ter⟩ := of_decide_eq_true
    (List.all_eq_true.mp bounded_phases i (List.mem_range.mpr small))
  have eqr : cofactorResidue i=cofactorResidue s := by simp [cofactorResidue,i]
  rw [eqr] at odd dy ter
  have nr : n ≡ cofactorResidue s [MOD 648] := by
    change n%648=cofactorResidue s%648
    simpa [cofactorResidue,modulus] using addr
  have er : s=i+54*(s/54) := (Nat.mod_add_div s 54).symm
  have mod3 : 3^s ≡ 3^i [MOD 8] := by
    conv_lhs => rw [er,pow_add,pow_mul]
    have one := (show 3^54 ≡ 1 [MOD 8] by decide).pow (s/54)
    simpa using one.mul_left (3^i)
  have mod2 : 2^(19+2*s) ≡ 2^(19+2*i) [MOD 81] := by
    have exp : 19+2*s=(19+2*i)+108*(s/54) := by omega
    rw [exp,pow_add,pow_mul]
    have one := (show 2^108 ≡ 1 [MOD 81] by decide).pow (s/54)
    simpa using one.mul_left (2^(19+2*i))
  exact ⟨Eq.trans (nr.of_dvd (by decide : 2 ∣ 648)) odd,
    Eq.trans (mod3.mul (nr.of_dvd (by decide : 8 ∣ 648))) dy,
    Eq.trans (mod2.mul (nr.of_dvd (by decide : 81 ∣ 648))) ter⟩

theorem callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (s n : ℕ) (dy : (3^s*n)%8=3) (ter : (2^(19+2*s)*n)%81=23)
    (B : ℕ) (physical : B=20+2^(23+2*s)*n)
    (below : TriplingAgreementBelowWith rank P B) : P B ↔ P (9*B-1) := by
  let w := 2^(19+2*s)*n
  let C := 82+288*(w/81)
  have rep : w=23+81*(w/81) := by
    simpa only [w,ter] using (Nat.mod_add_div w 81).symm
  have bp : B=20+16*w := by rw [physical]; dsimp [w]; ring
  have even : 2 ∣ w := by
    dsimp [w]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have botB : Bottom B := Or.inl (by omega)
  have botC : Bottom C := Or.inr (Or.inr (by dsimp [C]; omega))
  have mass : 9*C+38=2*B := by dsimp [C]; omega
  obtain ⟨lower,upper⟩ := contacts s n B C physical mass dy
  have cost : rank C<rank B := by
    rw [ThreeOriginalPrices.rank_bottom _ botC,ThreeOriginalPrices.rank_bottom _ botB]
    dsimp [C]
    omega
  have link := below C (by dsimp [C]; omega) (by dsimp [C]; omega) cost
  have along (j x : ℕ) : P x ↔ P (shortcutStep^[j] x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  exact (along _ B).trans (lower ▸ (along _ C).symm.trans
    (link.trans ((along _ (9*C-1)).trans (upper ▸ (along _ (9*B-1)).symm))))

/-- At every odd height from 21 up, one complete cofactor class pays at the original rank. -/
theorem every_odd_height {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (s q : ℕ) :
    let n := cofactorResidue s+modulus*q
    let B := 20+2^(23+2*s)*n
    ∃ k, B=244+288*k ∧ 56+72*k=2^(21+2*s)*n ∧ n%2=1 ∧
      (TriplingAgreementBelowWith rank P B → (P B ↔ P (9*B-1))) := by
  let n := cofactorResidue s+modulus*q
  have addr : n%modulus=cofactorResidue s := by simp [n,cofactorResidue]
  obtain ⟨odd,dy,ter⟩ := phases s n addr
  let w := 2^(19+2*s)*n
  have rep := Nat.mod_add_div w 81
  change w%81=23 at ter
  rw [ter] at rep
  have even : 2 ∣ w := by
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have scale : 2^(23+2*s)*n=16*w := by dsimp [w]; ring
  have scale' : 2^(21+2*s)*n=4*w := by dsimp [w]; ring
  refine ⟨(20+16*w)/288,?_,?_,odd,callback hp s n dy ter _ rfl⟩
  · change 20+2^(23+2*s)*n=_
    rw [scale]
    omega
  · change _=2^(21+2*s)*n
    rw [scale']
    omega

#print axioms every_odd_height
end CollatzConjecture.AffineHeightLift
