import Collatz.Community.Ledger.TowerDescentPlacement

/-!
# A single valuation for the complete descending chain

The affine six-step recurrence preserves the ratio between the shifted
coordinates 55y−7 and 55z−7. At the prescribed terminal residue this
reduces every intermediate equation to one computable dyadic address.
-/
namespace CollatzConjecture.TowerDescentPlacement

theorem Chain.balance {r y z : ℕ} (ch : Chain r y z) (zp : 0<z) :
    9^r*(55*y-7)=64^r*(55*z-7) := by
  induction ch with
  | nil => simp
  | @cons r y u z eq rest ih =>
    have step : 9*(55*y-7)=64*(55*u-7) := by omega
    calc 9^(r+1)*(55*y-7)=9^r*(9*(55*y-7)) := by rw [pow_succ];ring
         _ = 9^r*(64*(55*u-7)) := congrArg (9^r*·) step
         _ = 64*(9^r*(55*u-7)) := by ring
         _ = 64*(64^r*(55*z-7)) := congrArg (64*·) (ih zp)
         _ = 64^(r+1)*(55*z-7) := by rw [pow_succ];ring

/-- Odd coefficient of the cofactor before division by its exact power of two. -/
def numerator (k w : ℕ) : ℕ := 1485*(3^(4*k)*w)+191

theorem Witness.balance {k w y z : ℕ} (h : Witness k w y z) :
    (3*9^(k+9))*numerator k w=256*64^(k+9)*(55*z-7) := by
  have eq:=h.head
  have chip : 256*(55*y-7)=3*numerator k w := by unfold numerator;omega
  have path:=h.chain.balance h.quotients.2.2.1
  calc (3*9^(k+9))*numerator k w=9^(k+9)*(3*numerator k w) := by ring
       _ = 9^(k+9)*(256*(55*y-7)) := congrArg (9^(k+9)*·) chip.symm
       _ = 256*(9^(k+9)*(55*y-7)) := by ring
       _ = 256*(64^(k+9)*(55*z-7)) := congrArg (256*·) path
       _ = _ := by ring

private theorem address_of {k w y z : ℕ} (h : Witness k w y z) :
    numerator k w ≡ 2^(6*k+65) [MOD 2^(6*k+66)] := by
  let r:=k+9
  let p:=256*64^r
  have power : p=2^(8+6*r) := by dsimp only [p];rw [pow_add (2:ℕ) 8 (6*r),pow_mul (2:ℕ) 6 r];rfl
  have mid : p*8=2^(6*k+65) := by
    rw [power,show 6*k+65=(8+6*r)+3 by dsimp only [r];omega,pow_add (2:ℕ) (8+6*r) 3];rfl
  have full : p*16=2^(6*k+66) := by
    rw [power,show 6*k+66=(8+6*r)+4 by dsimp only [r];omega,pow_add (2:ℕ) (8+6*r) 4];rfl
  have t:=h.terminal
  have last : 55*z-7 ≡ 8 [MOD 16] := by change (55*z-7)%16=8;omega
  have raw : (3*9^r)*numerator k w ≡ p*8 [MOD p*16] := by
    rw [h.balance]
    exact last.mul_left' p
  have odd : 9^r%2=1 := by simp [Nat.pow_mod]
  have keep : (3*9^r)*8 ≡ 8 [MOD 16] := by change ((3*9^r)*8)%16=8;omega
  have keep' : (3*9^r)*(p*8) ≡ p*8 [MOD p*16] := by
    simpa only [show (3*9^r)*(p*8)=p*((3*9^r)*8) by ring] using keep.mul_left' p
  have cp : (p*16).Coprime (3*9^r) := by
    rw [full]
    exact ((by decide : Nat.Coprime 2 3).mul_right ((by decide : Nat.Coprime 2 9).pow_right _)).pow_left _
  rw [←mid,←full]
  exact Nat.ModEq.cancel_left_of_coprime cp (raw.trans keep'.symm)

/-- The single raw congruence is necessary and sufficient for all the
positive ordinary quotient equations and the terminal residue. -/
theorem address_iff (k w : ℕ) :
    (∃ y z, Witness k w y z) ↔ numerator k w ≡ 2^(6*k+65) [MOD 2^(6*k+66)] := by
  constructor
  · rintro ⟨y,z,h⟩;exact address_of h
  · intro test
    obtain ⟨r,_,cl⟩:=cofactor_class k
    obtain ⟨y,z,hw⟩:=(cl r).mpr (Nat.ModEq.refl _)
    have same:=test.trans (address_of hw).symm
    have raw : (1485*3^(4*k))*w ≡ (1485*3^(4*k))*r [MOD 2^(6*k+66)] := by
      simpa only [Nat.mul_assoc] using Nat.ModEq.add_right_cancel' 191 same
    have cp : (2^(6*k+66)).Coprime (1485*3^(4*k)) :=
      ((by decide : Nat.Coprime 2 1485).mul_right ((by decide : Nat.Coprime 2 3).pow_right _)).pow_left _
    apply (cl w).mpr
    rw [show bits k=6*k+66 by dsimp [bits];omega]
    exact Nat.ModEq.cancel_left_of_coprime cp raw

private theorem midpoint_iff {q x : ℕ} (qp : 0<q) :
    x ≡ q [MOD q*2] ↔ q ∣ x ∧ ¬ q*2 ∣ x := by
  constructor
  · intro h
    have div:=Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (dvd_mul_right q 2)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
    refine ⟨div,?_⟩
    intro full
    have small:=Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr full))
    have le:=Nat.le_of_dvd qp small
    omega
  · rintro ⟨⟨u,e⟩,no⟩
    have odd : u%2=1 := by
      by_contra! bad
      have ue : u=2*(u/2) := by omega
      exact no ⟨u/2,e.trans ((congrArg (q*·) ue).trans (by ring))⟩
    rw [e]
    simpa only [Nat.mul_one] using (show u ≡ 1 [MOD 2] from odd).mul_left' q

/-- The input address is one exact 2-adic valuation. -/
theorem valuation_iff (k w : ℕ) :
    (∃ y z, Witness k w y z) ↔ (numerator k w).factorization 2=6*k+65 := by
  rw [address_iff,show 2^(6*k+66)=2^(6*k+65)*2 by rw [show 6*k+66=(6*k+65)+1 by omega,pow_succ],
    midpoint_iff (by positivity),←pow_succ]
  have pos : numerator k w ≠ 0 := by unfold numerator;omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization pos,Nat.prime_two.pow_dvd_iff_le_factorization pos]
  omega

private def oddCoefficient (k : ℕ) : ℕ := 1485*3^(4*k)
private def modulus (k : ℕ) : ℕ := 2^(6*k+66)
private def target (k : ℕ) : ℕ := 2^(6*k+65)-191
private theorem coefficient_coprime (k : ℕ) : (oddCoefficient k).Coprime (modulus k) :=
  ((by decide : Nat.Coprime 2 1485).mul_right ((by decide : Nat.Coprime 2 3).pow_right _)).symm.pow_right _

/-- Computable least nonnegative cofactor address for the complete chain. -/
def residue (k : ℕ) : ℕ :=
  ((Nat.chineseRemainder (coefficient_coprime k) 0 (target k)).val / oddCoefficient k) % modulus k

theorem residue_spec (k : ℕ) : residue k < 2^(6*k+66) ∧
    ∀ w, (∃ y z, Witness k w y z) ↔ w ≡ residue k [MOD 2^(6*k+66)] := by
  let u:=Nat.chineseRemainder (coefficient_coprime k) 0 (target k)
  obtain ⟨t,e⟩:=Nat.modEq_zero_iff_dvd.mp u.prop.1
  change u.val=oddCoefficient k*t at e
  have form : residue k=t%modulus k := by
    change (u.val/oddCoefficient k)%modulus k=_
    rw [e,Nat.mul_div_cancel_left _ (show 0<oddCoefficient k by dsimp [oddCoefficient];positivity)]
  have cr : oddCoefficient k*residue k ≡ target k [MOD modulus k] := by
    rw [form]
    exact ((Nat.mod_modEq t (modulus k)).mul_left _).trans (e ▸ u.prop.2)
  have half : 191 ≤ 2^(6*k+65) :=
    (by decide : 191 ≤ (2:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have eq : target k+191=2^(6*k+65) := Nat.sub_add_cancel half
  have check : numerator k (residue k) ≡ 2^(6*k+65) [MOD modulus k] := by
    have c:=cr.add_right 191
    rw [eq] at c
    simpa only [numerator,oddCoefficient,Nat.mul_assoc] using c
  have bound : residue k < modulus k := form ▸ Nat.mod_lt _ (by dsimp [modulus];positivity)
  refine ⟨bound,fun w => ?_⟩
  rw [address_iff]
  constructor
  · intro h
    have s:=Nat.ModEq.add_right_cancel' 191 (h.trans check.symm)
    apply Nat.ModEq.cancel_left_of_coprime (coefficient_coprime k).symm
    simpa only [oddCoefficient,modulus,Nat.mul_assoc] using s
  · intro h
    apply Nat.ModEq.trans _ check
    exact (((h.mul_left (3^(4*k))).mul_left 1485).add_right 191)

end CollatzConjecture.TowerDescentPlacement
