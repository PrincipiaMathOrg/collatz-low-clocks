import Collatz.Community.Ledger.B09SignedExit

/-! Deep B09 starts. A short signed expansion has at most eleven loops.
Every output admits a predecessor strictly below the original g. -/
namespace CollatzConjecture.B09DeepBound
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 12000

private def least (b : ℕ) : ℕ :=
  ((2^(47+b) - (3^(b+3)*48341+209*2^b)%2^(47+b)) *
    50371909150609548946091^(b+13)) % 2^(47+b)

private theorem small : ∀ i : Fin 20, let b := i.val+10
    3^(b+13)*least b + (3^(b+3)*48341+209*2^b) ≡ 0 [MOD 2^(47+b)] ∧
    2^71 ≤ 48341+59049*least b ∧ least b < 2^(47+b) := by
  decide +kernel

private theorem shallow {b j t : ℕ} (lo : 10≤b) (hi : b≤29)
    (size : 48341+59049*j<2^71)
    (eq : 2^(47+b)*t=3^(b+13)*j+(3^(b+3)*48341+209*2^b)) : False := by
  have h := small ⟨b-10,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel lo] at h
  have hv := Nat.modEq_zero_iff_dvd.mpr (show 2^(47+b) ∣
      3^(b+13)*j+(3^(b+3)*48341+209*2^b) from ⟨t,eq.symm⟩)
  have cop := ((show Nat.Coprime 2 3 by decide).pow_left (47+b)).pow_right (b+13)
  have hi := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hv.trans h.1.symm))
  unfold Nat.ModEq at hi
  rw [Nat.mod_eq_of_lt h.2.2] at hi
  have := Nat.mod_le j (2^(47+b))
  omega

private theorem band {b q t : ℕ} (a z L : ℕ)
    (res : 2^47*L ≡ 209 [MOD 3^(a+3)]) (low : L<3^(a+3))
    (bound : 27*3^z*2^71+209*2^z<L*2^47*2^z)
    (lo : a≤b) (hi : b≤z)
    (size : 2^b*q<2^71) (eq : 2^47*t=3^(b+3)*q+209) : False := by
  have start : 2^47*t ≡ 209 [MOD 3^(a+3)] := by
    rw [eq]
    have h : 3^(a+3) ∣ 3^(b+3)*q := dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    simpa using (Nat.modEq_zero_iff_dvd.mpr h).add (Nat.ModEq.refl 209)
  have cop := ((show Nat.Coprime 3 2 by decide).pow_left (a+3)).pow_right 47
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
    _ ≤ t*2^47*2^z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lt)
    _ = 2^z*(3^(b+3)*q)+209*2^z := by rw [mul_comm t,eq];ring
    _ ≤ _ := Nat.add_le_add_right le _

theorem limit {j b q g : ℕ} (lo : 10≤b) (size : 48341+59049*j<2^71)
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g) :
    ¬ 2^44 ∣ 9*g+25 := by
  rintro ⟨t,ht⟩
  have eq : 2^47*t=3^(b+3)*q+209 := by
    calc
      _ = 8*(2^44*t) := by ring
      _ = 9*(8*g)+200 := by rw [←ht];ring
      _ = _ := by rw [←run];ring
  clear ht run
  by_cases hb : b≤29
  · apply shallow (t:=t) lo hb size
    calc
      _ = 2^b*(2^47*t) := by rw [pow_add]; ring
      _ = 3^(b+3)*(2^b*q)+209*2^b := by rw [eq];ring
      _ = _ := by rw [←scale,show 3^(b+13)=3^(b+3)*59049 by ring]; ring
  rw [scale] at size
  have pos : 0<q := by by_contra! h; rw [show q=0 by omega,mul_zero] at scale;omega
  have h : b≤70 := by
    by_contra! ge
    have hv : 2^71 ≤ 2^b*q := by
      simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ge) pos
    omega
  rcases show b≤39 ∨ (40≤b ∧ b≤66) ∨ 67≤b by omega with l|l|l
  · exact band 30 39 3706379284752868 (by decide) (by decide) (by decide) (by omega) l size eq
  · exact band 40 66 246136672024097089216 (by decide) (by decide) (by decide) l.1 l.2 size eq
  · exact band 67 70 369576070414291069206841223680684 (by decide) (by decide) (by decide) l h size eq

private theorem mono (h : ℕ) (cap : h≤11) : 8^11*9^h ≤ 9^11*8^h := by
  have lt := Nat.mul_le_mul_right (8^h*9^h) (Nat.pow_le_pow_left (show 8≤9 by decide) (11-h))
  calc
    _ = 8^(11-h)*(8^h*9^h) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel cap]
    _ ≤ 9^(11-h)*(8^h*9^h) := lt
    _ = _ := by rw [mul_comm (8^h),←mul_assoc,←pow_add,Nat.sub_add_cancel cap]

theorem after {j b q g t w h : ℕ} (lo : 10≤b) (size : 48341+59049*j<2^71)
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (large : 9≤h) (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t)) :
    h≤11 ∧ 1000000≤g ∧ 1000*w<1301*g := by
  have cap : h≤11 := by
    by_contra! hh
    apply limit lo size scale run
    rw [entry]
    obtain ⟨k,hk⟩ := pow_dvd_pow 8 (show 12≤h by omega)
    exact ⟨k*t,by rw [hk]; ring⟩
  have pos : 0<t := by by_contra! h; rw [show t=0 by omega,mul_zero] at entry;omega
  have ge : 1000000≤g := by
    have hv : 8^9 ≤ 8^h*t := by simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<8) large) pos
    omega
  have le : 2^41*(8*w+5) ≤ 3^26*(9*g+25) := by
    calc
      _ = 256*81*t*(8^11*9^h) := by rw [out]; ring
      _ ≤ 256*81*t*(9^11*8^h) := Nat.mul_le_mul_left _ (mono h cap)
      _ = _ := by rw [entry];ring
  exact ⟨cap,ge,by clear * - le ge;omega⟩


theorem predecessor {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {j b q g t w h : ℕ} (lo : 10≤b) (size : 48341+59049*j<2^71)
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (large : 9≤h) (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t)) :
    ∃ z, 0<z ∧ 3*z+1=2*w ∧ 1000*z<868*g ∧ (P z ↔ P w) := by
  obtain ⟨_,ge,le⟩ := after lo size scale run large entry out
  obtain ⟨z,pos,odd,eq⟩ : ∃ z, 0<z ∧ z%2=1 ∧ 3*z+1=2*w := by
    clear * - out
    exact ⟨(2*w-1)/3,by omega,by omega,by omega⟩
  have left : P z ↔ P w := odd_label inv odd eq.symm
  exact ⟨z,pos,eq,by clear * - ge le eq;omega,left⟩
#print axioms limit
#print axioms after
#print axioms predecessor
end CollatzConjecture.B09DeepBound
