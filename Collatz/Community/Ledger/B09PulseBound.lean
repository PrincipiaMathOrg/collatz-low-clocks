import Collatz.Community.Ledger.B09OddReturn

/-! After any expanding return in the short signed family,
the next argument cannot even enter the long signed prefix.
The bound uses the original scale only. The new argument may be larger. -/
namespace CollatzConjecture.B09PulseBound
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private theorem residue {D C A t U r : ℕ}
    (ca : A ≡ 1 [MOD D]) (cb : 9*A ≡ 8 [MOD 2^36])
    (cc : 2^38*C ≡ 209 [MOD D]) (cd : 9^12*C+155 ≡ 0 [MOD 2^36])
    (cop : Nat.Coprime D 2)
    (left : 2^38*U ≡ 209 [MOD D]) (val : U=8^r*t)
    (right : 9^(12+r)*t+155 ≡ 0 [MOD 2^36]) :
    U ≡ C*A^r [MOD D*2^36] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right 36)).mp
  constructor
  · apply Nat.ModEq.cancel_left_of_coprime (cop.pow_right 38)
    have h := (ca.pow r).mul_left (2^38*C)
    rw [one_pow,mul_one,mul_assoc] at h
    exact left.trans (h.trans cc).symm
  · apply Nat.ModEq.cancel_left_of_coprime (((show Nat.Coprime (2^36) 9 by decide).pow_right (12+r)))
    have e := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 155) (right.trans cd.symm)
    rw [val,show 9^(12+r)*(8^r*t)=9^(12+r)*t*8^r by ring,
        show 9^(12+r)*(C*A^r)=9^12*C*(9*A)^r by rw [pow_add,mul_pow];ring]
    exact (e.mul_right _).trans ((cb.pow r).mul_left _).symm

private theorem lower {D C A L : ℕ}
    (init : ∀ k : Fin 13, L ≤ (C*A^(k.val))%(D*2^36))
    (fixed : C*A^13 ≡ C*A^12 [MOD D*2^36]) (r : ℕ) :
    L ≤ (C*A^r)%(D*2^36) := by
  by_cases h : r<13
  · exact init ⟨r,h⟩
  obtain ⟨s,hs⟩ : ∃ s, r=12+s := ⟨r-12,by omega⟩
  have stable (i : ℕ) : C*A^(12+i) ≡ C*A^12 [MOD D*2^36] := by
    induction i with
    | zero => exact Nat.ModEq.refl _
    | succ i ih =>
      rw [←Nat.add_assoc,pow_succ A (12+i),←mul_assoc C]
      have f := ih.mul_right A
      rw [mul_assoc C (A^12),←pow_succ] at f
      exact f.trans fixed
  rw [hs,show (C*A^(12+s))%(D*2^36)=(C*A^12)%(D*2^36) from stable s]
  exact init ⟨12,by decide⟩

private theorem band {b r q t U : ℕ} (a z D A C L : ℕ)
    (eqD : D=3^(a+3))
    (ca : A ≡ 1 [MOD D]) (cb : 9*A ≡ 8 [MOD 2^36])
    (cc : 2^38*C ≡ 209 [MOD D]) (cd : 9^12*C+155 ≡ 0 [MOD 2^36])
    (cop : Nat.Coprime D 2)
    (init : ∀ k : Fin 13, L ≤ (C*A^k.val)%(D*2^36))
    (fixed : C*A^13 ≡ C*A^12 [MOD D*2^36])
    (bound : 27*3^z*2^69+209*2^z<L*2^38*2^z)
    (lo : a≤b) (hi : b≤z) (size : 2^b*q<2^69)
    (first : 2^38*U=3^(b+3)*q+209) (val : U=8^r*t)
    (right : 9^(12+r)*t+155 ≡ 0 [MOD 2^36]) : False := by
  have start : 2^38*U ≡ 209 [MOD D] := by
    rw [first]
    have h : D ∣ 3^(b+3)*q := dvd_mul_of_dvd_left
      (by rw [eqD];exact pow_dvd_pow 3 (by omega)) _
    simpa using (Nat.modEq_zero_iff_dvd.mpr h).add (Nat.ModEq.refl 209)
  have congr := residue ca cb cc cd cop start val right
  have ge := lower init fixed r
  rw [← show U%(D*2^36)=(C*A^r)%(D*2^36) from congr] at ge
  have lu := ge.trans (Nat.mod_le U (D*2^36))
  have le : 2^z*(3^(b+3)*q) ≤ 27*3^z*2^69 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
    calc
      _ = 27*3^b*2^s*(2^b*q) := by rw [pow_add,pow_add];ring
      _ ≤ 27*3^b*3^s*2^69 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) size.le
      _ = _ := by rw [pow_add]; ring
  apply (not_le_of_gt bound)
  calc
    _ ≤ U*2^38*2^z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lu)
    _ = 2^z*(3^(b+3)*q)+209*2^z := by rw [mul_comm U,first];ring
    _ ≤ _ := Nat.add_le_add_right le _

theorem exclusion {b r q t : ℕ} (positive : 0<q) (depth : 1≤b)
    (size : 2^b*q<2^69)
    (first : 2^38*(8^r*t)=3^(b+3)*q+209)
    (right : 9^(12+r)*t+155 ≡ 0 [MOD 2^36]) : False := by
  have h : b≤68 := by
    by_contra! ge
    have hv : 2^69 ≤ 2^b*q := by
      simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ge) positive
    omega
  rcases show b≤8 ∨ (9≤b ∧ b≤23) ∨ 24≤b by omega with l|l|l
  · exact band 1 8 81 4543120961992 4712237482757 1706175758336
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) size first rfl right
  · exact band 9 23 531441 35289176926351816 33407944208794373 861093741174080
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) size first rfl right
  · exact band 24 68 7625597484987 188332143665304007635400 123011592717508445848325 63612801742558950588416
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) size first rfl right

theorem no_next_prefix {b r q t g w : ℕ} (positive : 0<q) (depth : 1≤b)
    (size : 2^b*q<2^69) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^(9+r)*t)) (out : 8*w+5=81*(9^(9+r)*t)) :
    ¬ 2^33 ∣ 9*w+25 := by
  intro next
  apply exclusion (r:=r) (t:=t) positive depth size
  · calc
      _ = 8*(256*(8^(9+r)*t)) := by rw [pow_add];ring
      _ = 8*(9*g+25) := by rw [entry]
      _ = 3^(b+3)*q+209 := by
        rw [show 3^(b+3)*q=9*(3^(b+1)*q) by ring]
        omega
  · apply Nat.modEq_zero_iff_dvd.mpr
    rw [show 9^(12+r)*t+155=8*(9*w+25) by
          rw [show 9^(12+r)*t=9*(81*(9^(9+r)*t)) by
            rw [pow_add,pow_add 9 9];ring,←out];ring]
    exact Nat.mul_dvd_mul_left 8 next

theorem at_boundary {b r q t g w j : ℕ} (depth : 1≤b)
    (size : b9 j<2^71) (scale : 48341+59049*j=2^b*q)
    (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^(9+r)*t)) (out : 8*w+5=81*(9^(9+r)*t)) :
    ¬ 2^33 ∣ 9*w+25 := by
  have pos : 0<q := by by_contra! h; rw [show q=0 by omega,mul_zero] at scale;omega
  apply no_next_prefix pos depth _ run entry out
  unfold b9 at size
  omega

#print axioms at_boundary
end CollatzConjecture.B09PulseBound
