import Collatz.Ledger.MixedResiduesMore

/-! # Four signed-grid transfers and the physical clock 35

Each grid pair uses one scaling law on positive odd ternary units and holds
for every positive cofactor. The physical comparison uses the laws at 10
and 17 at its actual inputs. All other transports use ordinary shortcut steps.
-/

namespace CollatzConjecture.TriplingSignedPairsClock35

def Scale (P : ℕ → Prop) (j : ℕ) : Prop :=
  ∀ u : ℕ, 0 < u → Odd u → ¬ 3 ∣ u → (P (3^j*u) ↔ P u)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

include hp

private theorem iterate_label (m x : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

private abbrev Clock (m o b d : ℕ) : Prop :=
  shortcutStep^[m] b = d ∧ shortcutSlope m b = 3^o

private theorem affine (m o b d t : ℕ) (clock : Clock m o b d) :
    P (b+2^m*t) ↔ P (d+3^o*t) := by
  have h := iterate_label hp m (b+2^m*t)
  rwa [shortcutIterate_add_pow, clock.1, clock.2] at h

/-- Move the ray to its first positive intercept, then use ordinary affine transport. -/
private theorem signed (m o c d b t : ℕ) (ht : b ≤ t)
    (hc : c ≤ 2^m*b) (hd : d ≤ 3^o*b)
    (clock : Clock m o (2^m*b-c) (3^o*b-d)) :
    P (2^m*t-c) ↔ P (3^o*t-d) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
  have h := affine hp m o (2^m*b-c) (3^o*b-d) v clock
  have lhs : 2^m*(b+v)-c = (2^m*b-c)+2^m*v := by rw [Nat.mul_add]; omega
  have rhs : 3^o*(b+v)-d = (3^o*b-d)+3^o*v := by rw [Nat.mul_add]; omega
  rwa [lhs,rhs]

omit hp in
private theorem scale_sub {j : ℕ} (law : Scale P j) (a c t : ℕ) (ht : 0<t)
    (ha : 6 ∣ a) (hc : c<a) (odd : c%2=1) (unit : ¬ 3 ∣ c) :
    P (a*t-c) ↔ P ((3^j*a)*t-3^j*c) := by
  have le : a ≤ a*t := by simpa using Nat.mul_le_mul_left a (show 1 ≤ t from ht)
  obtain ⟨k,hk⟩ := ha
  have mult : a*t = 6*(k*t) := by rw [hk]; ring
  have pos : 0 < a*t-c := by omega
  have odd' : Odd (a*t-c) := by rw [Nat.odd_iff]; omega
  have unit' : ¬ 3 ∣ a*t-c := by omega
  have eq : 3^j*(a*t-c) = (3^j*a)*t-3^j*c := by rw [Nat.mul_sub, Nat.mul_assoc]
  simpa only [eq] using (law _ pos odd' unit').symm

private theorem halve (v : ℕ) : P (2*v) ↔ P v := by
  simpa using affine hp 1 0 0 0 v (by decide +kernel)

/-- Seven ordinary letters before S12 and 41 after it. -/
private theorem via91 (s12 : Scale P 12) (t : ℕ) (ht : 0<t) :
    P (2^48*t-17) ↔ P (3^31*t-34) := by
  have pre := signed hp 7 6 17 91 1 (2^41*t) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  have gate := scale_sub s12 (2^41*3^6) 91 t ht (by decide) (by decide) (by decide) (by decide)
  have post := signed hp 41 13 (3^12*91) 34 1 (3^18*t) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  norm_num1 at pre gate post ⊢
  simp only [← Nat.mul_assoc] at pre post
  exact pre.trans (gate.trans post)

/-- The two arms trade a -5 intercept for -17 at the same positive parameter. -/
private theorem via487 (s10 : Scale P 10) (t : ℕ) (ht : 0<t) :
    P (2^33*3^9*t-5) ↔ P (2^49*t-17) := by
  have gateL := scale_sub s10 (2^33*3^9) 5 t ht (by decide) (by decide) (by decide) (by decide)
  have postL := signed hp 33 15 (3^10*5) 487 1 (3^19*t) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  have preR := signed hp 2 2 17 37 5 (2^47*t) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  have gateR := scale_sub s10 (2^47*3^2) 37 t ht (by decide) (by decide) (by decide) (by decide)
  have postR := signed hp 47 22 (3^10*37) 487 1 (3^12*t) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  norm_num1 at gateL postL preR gateR postR ⊢
  simp only [← Nat.mul_assoc] at postL preR postR
  exact (gateL.trans postL).trans (preR.trans (gateR.trans postR)).symm

/-- The grade-347 input meets the grade-345 input at 3^32*w-34. -/
theorem pair347 (s12 : Scale P 12) (w : ℕ) (hw : 0<w) :
    P (2^48*3*w-17) ↔ P (2^10*3^25*w-17) := by
  have lhs := via91 hp s12 (3*w) (by omega)
  have rhs := signed hp 10 7 17 34 1 (3^25*w) (by norm_num1; omega)
    (by decide) (by decide) (by decide +kernel)
  norm_num1 at lhs rhs ⊢
  simp only [← Nat.mul_assoc] at lhs rhs
  exact lhs.trans rhs.symm

/-- One further halving gives the grade-348 input. -/
theorem pair348 (s12 : Scale P 12) (w : ℕ) (hw : 0<w) :
    P (2*3^31*w-17) ↔ P (2^50*w-17) := by
  have arm := via91 hp s12 (4*w) (by omega)
  have last := halve hp (2*3^31*w-17)
  have eq : 3^31*(4*w)-34 = 2*(2*3^31*w-17) := by norm_num1; omega
  rw [eq] at arm
  norm_num1 at arm last ⊢
  simp only [← Nat.mul_assoc] at arm
  exact (arm.trans last).symm

/-- The grade-95 input meets the old grade-350 input. -/
theorem pair95 (s10 : Scale P 10) (w : ℕ) (hw : 0<w) :
    P (2^34*3^9*w-5) ↔ P (2^50*w-17) := by
  have h := via487 hp s10 (2*w) (by omega)
  norm_num1 at h ⊢
  simpa only [← Nat.mul_assoc] using h

/-- The grade-96 input meets the grade-354 input. -/
theorem pair96 (s10 : Scale P 10) (w : ℕ) (hw : 0<w) :
    P (2^33*3^10*w-5) ↔ P (2^49*3*w-17) := by
  have h := via487 hp s10 (3*w) (by omega)
  norm_num1 at h ⊢
  simpa only [← Nat.mul_assoc] using h

private theorem odd_upper (x : ℕ) (ho : Odd x) : P (3*x+1) ↔ P x := by
  obtain ⟨v,hv⟩ := ho
  have o := affine hp 1 1 1 2 v (by decide +kernel)
  have h := halve hp (2+3*v)
  have hx : x=1+2*v := by omega
  have ha : 3*x+1=2*(2+3*v) := by omega
  rw [ha,hx]
  exact h.trans (by simpa using o.symm)

/-- The complete exact clock-35 ray, including the literal physical parent. -/
theorem physical35 (s10 : Scale P 10) (s17 : Scale P 17) (k r : ℕ)
    (hr : 0<r) (odd : Odd r) (clock : 243*(5+144*k)+1=2^35*r) :
    (P (5+144*k) ↔ P r) ∧ (P (10+288*k) ↔ P (9*(10+288*k)-1)) := by
  let z := 1+27*k
  have hz : 81*z = 2^31*r+5 := by dsimp [z]; norm_num1 at clock ⊢; omega
  have hzpos : 0<z := by dsimp [z]; omega
  have hzodd : Odd z := by rw [Nat.odd_iff]; norm_num1 at hz; omega
  have hzunit : ¬ 3 ∣ z := by dsimp [z]; omega
  have hrunit : ¬ 3 ∣ r := by norm_num1 at clock; omega
  have pre := affine hp 4 1 5 1 (9*k) (by decide +kernel)
  have enter : P (5+144*k) ↔ P z := by
    dsimp only [z]
    norm_num [← Nat.mul_assoc] at pre
    exact pre
  have start : 3^10*z = 3645+2^31*(3^6*r) := by norm_num1 at hz ⊢; omega
  have run := affine hp 31 12 3645 1 (3^6*r) (by decide +kernel)
  have endrun : P (3^10*z) ↔ P (1+3^18*r) := by
    rw [start]
    norm_num [← Nat.mul_assoc] at run ⊢
    exact run
  have oddscaled : Odd (3^17*r) := ((by decide : Odd (3:ℕ)).pow).mul odd
  have bridge : P (1+3^18*r) ↔ P (3^17*r) := by
    rw [show 1+3^18*r=3*(3^17*r)+1 by ring]
    exact odd_upper hp _ oddscaled
  have pair := enter.trans ((s10 z hzpos hzodd hzunit).symm.trans
    (endrun.trans (bridge.trans (s17 r hr odd hrunit))))
  have lo : P (10+288*k) ↔ P (5+144*k) := by
    rw [show 10+288*k=2*(5+144*k) by ring]
    exact halve hp _
  have upper := affine hp 5 3 89 76 (81*k) (by decide +kernel)
  have upper_start : 9*(10+288*k)-1=89+2^5*(81*k) := by norm_num1; omega
  have upper_end : 76+3^3*(81*k)=2^31*r := by norm_num1 at clock ⊢; omega
  have hi : P (9*(10+288*k)-1) ↔ P r := by
    rw [upper_start]
    rw [upper_end] at upper
    exact upper.trans (by simpa using affine hp 31 0 0 0 r (by decide +kernel))
  exact ⟨pair,lo.trans (pair.trans hi.symm)⟩

#print axioms pair347
#print axioms pair348
#print axioms pair95
#print axioms pair96
#print axioms physical35

end CollatzConjecture.TriplingSignedPairsClock35
