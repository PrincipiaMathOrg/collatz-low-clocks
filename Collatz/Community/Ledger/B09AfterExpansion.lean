import Collatz.Community.Ledger.B09SignedExit
import Collatz.Community.Ledger.B09ReturnMultiplier

/-! A signed return of the short family, followed by an arbitrary
positive-length return of nonnegative rank, contracts in the B09
window. The restriction on W is imposed only at the initial input. -/
namespace CollatzConjecture.B09AfterExpansion
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 12000

private def least (b : ℕ) : ℕ :=
  ((2^(56+b) - (3^(b+3)*48341+209*2^b)%2^(56+b)) *
    787061080478274202283^(b+13)) % 2^(56+b)

private theorem small : ∀ i : Fin 15, let b := i.val+1
    3^(b+13)*least b + (3^(b+3)*48341+209*2^b) ≡ 0 [MOD 2^(56+b)] ∧
    2^71 ≤ 48341+59049*least b ∧ least b < 2^(56+b) := by
  decide +kernel

private theorem shallow {b j t : ℕ} (lo : 1≤b) (hi : b≤15)
    (size : 48341+59049*j<2^71)
    (eq : 2^(56+b)*t=3^(b+13)*j+(3^(b+3)*48341+209*2^b)) : False := by
  have h := small ⟨b-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel lo] at h
  have hv := Nat.modEq_zero_iff_dvd.mpr (show 2^(56+b) ∣
      3^(b+13)*j+(3^(b+3)*48341+209*2^b) from ⟨t,eq.symm⟩)
  have cop := ((show Nat.Coprime 2 3 by decide).pow_left (56+b)).pow_right (b+13)
  have hi := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hv.trans h.1.symm))
  unfold Nat.ModEq at hi
  rw [Nat.mod_eq_of_lt h.2.2] at hi
  have := Nat.mod_le j (2^(56+b))
  omega

private theorem band {b q t : ℕ} (a z L : ℕ)
    (res : 2^56*L ≡ 209 [MOD 3^(a+3)]) (low : L<3^(a+3))
    (bound : 27*3^z*2^71+209*2^z<L*2^56*2^z)
    (lo : a≤b) (hi : b≤z)
    (size : 2^b*q<2^71) (eq : 2^56*t=3^(b+3)*q+209) : False := by
  have start : 2^56*t ≡ 209 [MOD 3^(a+3)] := by
    rw [eq]
    have h : 3^(a+3) ∣ 3^(b+3)*q := dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    simpa using (Nat.modEq_zero_iff_dvd.mpr h).add (Nat.ModEq.refl 209)
  have cop := ((show Nat.Coprime 3 2 by decide).pow_left (a+3)).pow_right 56
  have ht := Nat.ModEq.cancel_left_of_coprime cop (start.trans res.symm)
  unfold Nat.ModEq at ht
  rw [Nat.mod_eq_of_lt low] at ht
  have lt := Nat.mod_le t (3^(a+3))
  rw [ht] at lt
  have le : 2^z*(3^(b+3)*q) ≤ 27*3^z*2^71 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
    calc
      _ = 27*3^b*2^s*(2^b*q) := by rw [pow_add,pow_add];ring
      _ ≤ 27*3^b*3^s*2^71 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) size.le
      _ = _ := by rw [pow_add]; ring
  apply (not_le_of_gt bound)
  calc
    _ ≤ t*2^56*2^z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lt)
    _ = 2^z*(3^(b+3)*q)+209*2^z := by rw [mul_comm t,eq];ring
    _ ≤ _ := Nat.add_le_add_right le _

theorem limit {j b q g : ℕ} (lo : 1≤b) (size : 48341+59049*j<2^71)
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g) :
    ¬ 2^53 ∣ 9*g+25 := by
  rintro ⟨t,ht⟩
  have eq : 2^56*t=3^(b+3)*q+209 := by
    calc
      _ = 8*(2^53*t) := by ring
      _ = 9*(8*g)+200 := by rw [←ht];ring
      _ = _ := by rw [←run];ring
  clear ht run
  by_cases hb : b≤15
  · apply shallow (t:=t) lo hb size
    calc
      _ = 2^b*(2^56*t) := by rw [pow_add]; ring
      _ = 3^(b+3)*(2^b*q)+209*2^b := by rw [eq];ring
      _ = _ := by rw [←scale,show 3^(b+13)=3^(b+3)*59049 by ring]; ring
  rw [scale] at size
  have pos : 0<q := by by_contra! h; rw [show q=0 by omega,mul_zero] at scale;omega
  have h : b≤70 := by
    by_contra! ge
    have hv : 2^71 ≤ 2^b*q := by
      simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ge) pos
    omega
  rcases show b≤17 ∨ (18≤b ∧ b≤22) ∨ (23≤b ∧ b≤35) ∨ 36≤b by omega with l|l|l|l
  · exact band 16 17 1084155629 (by decide) (by decide) (by decide) (by omega) l size eq
  · exact band 18 22 8057724431 (by decide) (by decide) (by decide) l.1 l.2 size eq
  · exact band 23 35 1817698828550 (by decide) (by decide) (by decide) l.1 l.2 size eq
  · exact band 36 70 4026721446438668861 (by decide) (by decide) (by decide) l h size eq

private theorem mono (h : ℕ) (cap : h≤14) : 8^14*9^h ≤ 9^14*8^h := by
  have lt := Nat.mul_le_mul_right (8^h*9^h) (Nat.pow_le_pow_left (show 8≤9 by decide) (14-h))
  calc
    _ = 8^(14-h)*(8^h*9^h) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel cap]
    _ ≤ 9^(14-h)*(8^h*9^h) := lt
    _ = _ := by rw [mul_comm (8^h),←mul_assoc,←pow_add,Nat.sub_add_cancel cap]

theorem after {j b q g t w h : ℕ} (lo : 1≤b) (size : 48341+59049*j<2^71)
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (large : 9≤h) (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t)) :
    h≤14 ∧ 1000000≤g ∧ 250*w<463*g := by
  have cap : h≤14 := by
    by_contra! hh
    apply limit lo size scale run
    rw [entry]
    obtain ⟨k,hk⟩ := pow_dvd_pow 8 (show 15≤h by omega)
    exact ⟨k*t,by rw [hk]; ring⟩
  have pos : 0<t := by by_contra! h; rw [show t=0 by omega,mul_zero] at entry;omega
  have ge : 1000000≤g := by
    have hv : 8^9 ≤ 8^h*t := by simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<8) large) pos
    omega
  have le : 2^50*(8*w+5) ≤ 3^32*(9*g+25) := by
    calc
      _ = 256*81*t*(8^14*9^h) := by rw [out]; ring
      _ ≤ 256*81*t*(9^14*8^h) := Nat.mul_le_mul_left _ (mono h cap)
      _ = _ := by rw [entry];ring
  exact ⟨cap,ge,by clear * - le ge;omega⟩

theorem contract {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {j b q g t w h v n i l : ℕ} (paid : Paid P (b9 j))
    (lo : 1≤b) (size : 48341+59049*j<2^71)
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (large : 9≤h) (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (pn : 0<n) (path : B09ReturnMultiplier.Run w n v (9*v-1) 9 i l) :
    0<v ∧ 200*v<139*g ∧ (Q P (b9 j) ↔ Q P v) := by
  obtain ⟨_,ge,le⟩ := after lo size scale run large entry out
  have wp : 0<w := by omega
  obtain ⟨vp,small,_,eq⟩ := B09ReturnMultiplier.reduce inv wp pn path
  exact ⟨vp,by clear * - ge le small;omega,(B09OddReturn.at_depth inv paid scale run).trans
       ((B09SignedExit.pulse inv entry out).trans eq)⟩

#print axioms limit
#print axioms after
#print axioms contract
end CollatzConjecture.B09AfterExpansion
