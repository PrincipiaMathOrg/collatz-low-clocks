import Mathlib

/-! Simultaneous physical congruences and size bounds for finite funded spectra. -/
namespace CollatzConjecture.TriplingSpectrumAudit

private theorem solve_shifted {e N : ℕ} (p : 0 < N) (co : Nat.Coprime e N) (c : ℕ) :
    ∃ x : ℕ, e*x+c ≡ 0 [MOD N] := by
  let y := Nat.chineseRemainder co 0 (N-c%N)
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp y.prop.1
  have sol : e*x ≡ N-c%N [MOD N] := hx ▸ y.prop.2
  have eq := sol.add (Nat.mod_modEq c N).symm
  have lt := Nat.mod_lt c p
  exact ⟨x,eq.trans (by rw [Nat.sub_add_cancel lt.le]; exact (dvd_refl N).modEq_zero_nat)⟩

/-- The same representative simultaneously enforces the binary condition for
the original request ray and the ternary condition on its actual upper operand. -/
theorem physical_crt (s c : ℕ) (compatible : 27 ∣ 59+2^c) :
    ∃ k, 2^(4*s+128)*3^s ≤ k ∧ k < 2*(2^(4*s+128)*3^s) ∧
      2^(4*s+128) ∣ 17+243*k ∧ 3^(s+3) ∣ (6*(10+144*k)-1)+2^c := by
  obtain ⟨q,hq⟩ := compatible
  let A := 2^(4*s+128)
  let T := 3^s
  have pA : 0 < A := by dsimp [A]; positivity
  have pT : 0 < T := by dsimp [T]; positivity
  have co : Nat.Coprime A T := (by decide : Nat.Coprime 2 3).pow _ _
  obtain ⟨x,hx⟩ := solve_shifted pA ((by decide : Nat.Coprime 243 2).pow_right _) 17
  obtain ⟨y,hy⟩ := solve_shifted pT ((by decide : Nat.Coprime 32 3).pow_right _) q
  let z := Nat.chineseRemainder co x y
  let k := A*T+(z:ℕ)
  have modA : k ≡ (z:ℕ) [MOD A] := Nat.ModEq.modulus_mul_add
  have modT : k ≡ (z:ℕ) [MOD T] := by dsimp [k]; rw [mul_comm A T]; exact Nat.ModEq.modulus_mul_add
  have binary := (((modA.trans z.prop.1).mul_left 243).add_right 17).trans hx
  have ternary := (((modT.trans z.prop.2).mul_left 32).add_right q).trans hy
  have cap : (z:ℕ)<A*T := Nat.chineseRemainder_lt_mul co x y pA.ne' pT.ne'
  refine ⟨k,by dsimp [k,A,T]; omega,by change A*T+(z:ℕ) < 2*(A*T); omega,?_,?_⟩
  · rw [Nat.add_comm 17 (243*k)]
    exact Nat.modEq_zero_iff_dvd.mp binary
  · obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp ternary
    refine ⟨v,?_⟩
    have eq : (6*(10+144*k)-1)+2^c = 27*(32*k+q) := by omega
    rw [eq,hv,pow_add]
    change 27*((3^s)*v)=(3^s*27)*v
    ring

/-- Lower and upper size estimates on that representative supply both the
original wallet cutoff and the cap above the last funded exponent. -/
theorem physical_size {s d k : ℕ} (hd : 40 ≤ d) (eq : s=2*d+43)
    (low : 2^(4*s+128)*3^s ≤ k) (high : k < 2*(2^(4*s+128)*3^s)) :
    196609*(3^(2*d+34)+2^(d+(2*d+34))) < 10+144*k ∧
      (10+144*k+1).log2 ≤ d+2*3^d ∧ (6*(10+144*k)).log2 < 6*s+140 := by
  have three : 3^s ≤ 2^(2*s) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have shellBase : 2^(4*s+128) ≤ k :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0<3^s)).trans low
  have lower3 := (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2*d+34 ≤ s)).trans three
  have lower2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d+(2*d+34)≤2*s)
  have factor := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*s+20 ≤ 4*s+128)
  rw [pow_add] at factor
  change 2^(2*s)*1048576 ≤ 2^(4*s+128) at factor
  have positive : 0 < 2^(2*s) := by positivity
  have price : 196609*(3^(2*d+34)+2^(d+(2*d+34))) < 10+144*k := by omega
  have scale := Nat.mul_le_mul_left (2^(4*s+128)) three
  rw [←pow_add,show 4*s+128+2*s=6*s+128 by omega] at scale
  have pos : 0 < (2:ℕ)^(6*s+128) := by positivity
  have bits : (6*(10+144*k)).log2 < 6*s+140 := by
    apply (Nat.log2_lt (by omega : 6*(10+144*k)≠0)).mpr
    rw [show 6*s+140=(6*s+128)+12 by omega,pow_add]
    change 6*(10+144*k) < 2^(6*s+128)*4096
    omega
  have room (j : ℕ) (hj : 40 ≤ j) : 12*j+398 ≤ j+2*3^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j h ih =>
      have big : 3^40 ≤ 3^j := Nat.pow_le_pow_right (by decide) h
      rw [pow_succ]; omega
  have leBits : (10+144*k+1).log2 ≤ (6*(10+144*k)).log2 :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega : 10+144*k+1 ≠ 0)).trans (by omega))
  have enough := room d hd
  exact ⟨price,by omega,bits⟩

#print axioms physical_crt
#print axioms physical_size
end CollatzConjecture.TriplingSpectrumAudit
