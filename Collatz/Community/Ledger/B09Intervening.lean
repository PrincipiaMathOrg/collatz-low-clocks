import Collatz.Community.Ledger.B09OddReturn

/-! Signed expansions separated by positive runs of three-step returns. -/
namespace CollatzConjecture.B09Intervening
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private theorem residue {D M C A K U n r : ℕ}
    (ca : A ≡ 1 [MOD D]) (ck : K ≡ 0 [MOD D])
    (cc : 2^38*C ≡ 209 [MOD D])
    (cb : 9*A ≡ 8 [MOD M]) (cd : 5*9^12*C ≡ 297 [MOD M])
    (ce : 5*9^12*K+1072 ≡ 0 [MOD M])
    (cop : Nat.Coprime D 2) (cop' : Nat.Coprime D M)
    (cm : Nat.Coprime M 3) (cm' : Nat.Coprime M 5)
    (left : 2^38*U ≡ 209 [MOD D])
    (right : 5*9^(12+r)*3^n*U+1072*8^(n+r) ≡ 297*3^n*8^r [MOD M]) :
    U ≡ (C+K*(3*A)^n)*A^r [MOD D*M] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop').mp
  constructor
  · apply Nat.ModEq.cancel_left_of_coprime (cop.pow_right 38)
    have h := (((Nat.ModEq.refl C).add (ck.mul_right ((3*A)^n))).mul
      (ca.pow r)).mul_left (2^38)
    rw [zero_mul,add_zero,one_pow,mul_one] at h
    exact left.trans (h.trans cc).symm
  · have cp : Nat.Coprime M (5*9^(12+r)*3^n) :=
      (cm'.mul_right ((cm.pow_right 2).pow_right (12+r))).mul_right (cm.pow_right n)
    apply Nat.ModEq.cancel_left_of_coprime cp
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (1072*8^(n+r)))
    apply right.trans
    symm
    have e1 := ((cd.mul_right (3^n)).mul (cb.pow r))
    have e2 := ((Nat.ModEq.refl (5*9^12*K)).mul (cb.pow (n+r))).add
      (Nat.ModEq.refl (1072*8^(n+r)))
    have e3 := ce.mul_right (8^(n+r))
    rw [add_mul,zero_mul] at e3
    have ee := e1.add (e2.trans e3)
    rw [add_zero] at ee
    convert ee using 1
    simp only [pow_add,mul_pow]
    rw [show 9^n=3^n*3^n by rw [←mul_pow];rfl]
    ring

private theorem truncate {m k x y : ℕ} (h : x*y^16 ≡ x*y^15 [MOD m]) :
    ∃ i : Fin 16, x*y^k ≡ x*y^i.val [MOD m] := by
  by_cases small : k<16
  · exact ⟨⟨k,small⟩,Nat.ModEq.refl _⟩
  have stable (s : ℕ) : x*y^(15+s) ≡ x*y^15 [MOD m] := by
    induction s with
    | zero => exact Nat.ModEq.refl _
    | succ s ih =>
      rw [←Nat.add_assoc,pow_succ y (15+s),←mul_assoc x]
      have f := ih.mul_right y
      rw [mul_assoc x (y^15),←pow_succ] at f
      exact f.trans h
  refine ⟨⟨15,by decide⟩,?_⟩
  rw [show k=15+(k-15) by omega]
  exact stable _

private theorem minimum {D A C K L n r : ℕ}
    (h : A^16 ≡ A^15 [MOD D*2^44])
    (h' : K*(3*A)^16 ≡ K*(3*A)^15 [MOD D*2^44])
    (low : ∀ i j : Fin 16, L ≤ ((C+K*(3*A)^(i.val+1))*A^j.val)%(D*2^44))
    (np : 1≤n) : L ≤ ((C+K*(3*A)^n)*A^r)%(D*2^44) := by
  obtain ⟨i,hi⟩ := truncate (k:=n-1) h'
  obtain ⟨j,hj⟩ := truncate (x:=1) (y:=A) (k:=r) (m:=D*2^44) (by simpa using h)
  rw [one_mul,one_mul] at hj
  have z := hi.mul_right (3*A)
  rw [mul_assoc K,←pow_succ,show n-1+1=n by omega,mul_assoc K,←pow_succ] at z
  have e := ((Nat.ModEq.refl C).add z).mul hj
  exact (low i j).trans_eq (Eq.symm e)

private theorem band {b r q U n : ℕ} (a z D A C K L : ℕ)
    (eqD : D=3^(a+3))
    (ca : A ≡ 1 [MOD D]) (ck : K ≡ 0 [MOD D]) (cc : 2^38*C ≡ 209 [MOD D])
    (cb : 9*A ≡ 8 [MOD 2^44]) (cd : 5*9^12*C ≡ 297 [MOD 2^44])
    (ce : 5*9^12*K+1072 ≡ 0 [MOD 2^44]) (cop : Nat.Coprime D 2)
    (h : A^16 ≡ A^15 [MOD D*2^44])
    (h' : K*(3*A)^16 ≡ K*(3*A)^15 [MOD D*2^44])
    (low : ∀ i j : Fin 16, L ≤ ((C+K*(3*A)^(i.val+1))*A^j.val)%(D*2^44))
    (base : L ≤ (C+K*(3*A))%(D*2^41))
    (bound : 27*3^z*2^71+209*2^z<L*2^38*2^z)
    (lo : a≤b) (hi : b≤z) (size : 2^b*q<2^71)
    (first : 2^38*U=3^(b+3)*q+209) (np : 1≤n)
    (right : 5*9^(12+r)*3^n*U+1072*8^(n+r) ≡ 297*3^n*8^r [MOD 2^(38+3*(n+r))]) :
    False := by
  have start : 2^38*U ≡ 209 [MOD D] := by
    rw [first]
    have h : D ∣ 3^(b+3)*q := dvd_mul_of_dvd_left
      (by rw [eqD];exact pow_dvd_pow 3 (by omega)) _
    simpa using (Nat.modEq_zero_iff_dvd.mpr h).add (Nat.ModEq.refl 209)
  have lu : L≤U := by
    by_cases long : 2≤n+r
    · have e := residue ca ck cc cb cd ce cop (cop.pow_right 44) (by decide) (by decide)
        start (right.of_dvd (pow_dvd_pow 2 (by omega)))
      have ge := minimum (r:=r) h h' low np
      rw [← show U%(D*2^44)=_ from e] at ge
      exact ge.trans (Nat.mod_le U _)
    · have sm : 2^41 ∣ (2^44:ℕ) := by decide
      have e := residue ca ck cc (cb.of_dvd sm) (cd.of_dvd sm) (ce.of_dvd sm)
        cop (cop.pow_right 41) (by decide) (by decide) start (right.of_dvd (pow_dvd_pow 2 (by omega)))
      rw [show n=1 by omega,show r=0 by omega,pow_one,pow_zero,mul_one] at e
      rw [← show U%(D*2^41)=_ from e] at base
      exact base.trans (Nat.mod_le U _)
  have le : 2^z*(3^(b+3)*q) ≤ 27*3^z*2^71 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
    calc
      _ = 27*3^b*2^s*(2^b*q) := by rw [pow_add,pow_add];ring
      _ ≤ 27*3^b*3^s*2^71 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) size.le
      _ = _ := by rw [pow_add]; ring
  apply (not_le_of_gt bound)
  calc
    _ ≤ U*2^38*2^z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lu)
    _ = 2^z*(3^(b+3)*q)+209*2^z := by rw [mul_comm U,first];ring
    _ ≤ _ := Nat.add_le_add_right le _

theorem exclusion {b r q U n : ℕ} (positive : 0<q) (depth : 1≤b)
    (size : 2^b*q<2^71)
    (first : 2^38*U=3^(b+3)*q+209) (np : 1≤n)
    (right : 5*9^(12+r)*3^n*U+1072*8^(n+r) ≡ 297*3^n*8^r [MOD 2^(38+3*(n+r))]) :
    False := by
  have h : b≤70 := by
    by_contra! ge
    have hv : 2^71 ≤ 2^b*q := by
      simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ge) positive
    omega
  rcases show b≤8 ∨ (9≤b ∧ b≤24) ∨ 25≤b by omega with l|l|l
  · exact band 1 8 81 1368281136787912 596061488249717 271423779653520 8908258351208
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (by omega) (by omega) size first np right
  · exact band 9 24 531441 8873213256452043208 140242834308823925 8438926409937209232 5536205999439872
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (by omega) (by omega) size first np right
  · exact band 25 70 22876792454961 75124203006041292581663176 286811451365913395296828277 310702418849941364718192528 2479050072765386379493376
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (by omega) (by omega) size first np right
#print axioms exclusion

theorem no_repeat {b r q t g w n v : ℕ} (positive : 0<q) (depth : 1≤b)
    (size : 2^b*q<2^71) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^(9+r)*t)) (out : 8*w+5=81*(9^(9+r)*t))
    (wp : 0<w) (vp : 0<v) (np : 1≤n)
    (between : 8^n*(5*v-1)=3^n*(5*w-1)) :
    ¬ 2^35 ∣ 9*v+25 := by
  rintro ⟨s,hs⟩
  refine exclusion (r:=r) (U:=8^r*t) positive depth size ?_ np ?_
  · calc
      _ = 8*(256*(8^(9+r)*t)) := by rw [pow_add];ring
      _ = 8*(9*g+25) := by rw [entry]
      _ = 3^(b+3)*q+209 := by
        rw [show 3^(b+3)*q=9*(3^(b+1)*q) by ring];clear * - run;omega
  · have e : 5*9^(12+r)*t=72*(5*w-1)+297 := by
      rw [show 5*9^(12+r)*t=45*(81*(9^(9+r)*t)) by rw [pow_add,pow_add 9 9];ring,←out]
      clear * - wp;omega
    have f : 72*(5*v-1)+1072=40*(2^35*s) := by rw [←hs];clear * - vp;omega
    have id : 5*9^(12+r)*3^n*(8^r*t)+1072*8^(n+r) =
        297*3^n*8^r+2^(38+3*(n+r))*(5*s) := by
      calc
        _ = 297*3^n*8^r + 8^r*(72*(3^n*(5*w-1))+1072*8^n) := by
          rw [pow_add 8,show 5*9^(12+r)*3^n*(8^r*t)=(5*9^(12+r)*t)*3^n*8^r by ring,e]
          ring
        _ = 297*3^n*8^r + 8^(n+r)*(72*(5*v-1)+1072) := by rw [←between,pow_add 8];ring
        _ = _ := by rw [f,pow_add 2,pow_mul];ring
    rw [id]
    simpa using (Nat.ModEq.refl (297*3^n*8^r)).add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^(38+3*(n+r))) (5*s)))

#print axioms no_repeat
end CollatzConjecture.B09Intervening
