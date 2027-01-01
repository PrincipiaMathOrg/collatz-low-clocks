import Collatz.Community.Ledger.PairedSuffixCertificates
import Collatz.Community.Ledger.PairedThreeOrbit
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matching a 20-step suffix using each of three signed cycles.
These are pointwise proofs. They make no claim on the number of matches. -/

namespace CollatzConjecture.SuffixLong
open Function PairedSuffix

/-- The orbit of the signed offset −17 returns to −41 in five steps,
four of them odd. The representative 15 is congruent to −17 modulo 32. -/
private theorem returnFive {y z : ℕ} (h : y+17 = 2^5*z) :
    shortcutStep^[5] y + 41 = 81*z := by
  rw [show y = 2^5*(z-1)+15 by norm_num at h ⊢; omega, affine,
    show oddFactor 5 15 = 81 by rfl, show shortcutStep^[5] 15 = 40 by rfl]
  norm_num at h
  omega

theorem from17 {L b U : ℕ} (big : 2 ≤ L) (hb : b<11) (pos : 0 < U) :
    ∃ y : ℕ, 0 < y ∧ y+17=2^(11*L+b-6)*U ∧
      shortcutStep^[11*L+b-6] y + d b = 3^(7*L+k b-3)*U := by
  let z := 2^(11*(L-1)+b)*U
  let y := 2^5*z-17
  have hz : 0 < z := by unfold z; positivity
  have hy : y+17 = 2^5*z := by unfold y; norm_num; omega
  refine ⟨y, by norm_num at hy; omega, ?_, ?_⟩
  · rw [hy, show 11*L+b-6 = 5+(11*(L-1)+b) by omega, pow_add, mul_assoc]
  · have start : shortcutStep^[5] y + 41 = 3*2^(11*(L-1)+b)*(27*U) := by
      rw [returnFive hy]
      unfold z
      ring
    rw [show 11*L+b-6 = 11*(L-1)+b+5 by omega, iterate_add_apply,
      show 7*L+k b-3 = 7*(L-1)+k b+1+3 by omega, pow_add, mul_assoc]
    exact phase hb (show 0 < 27*U by positivity) start

end CollatzConjecture.SuffixLong

namespace CollatzConjecture.SuffixLong

open PairedInitialClocks

/-- Restore the common power of two to compare the visitor with the m arm. -/
theorem size17 {h J a q n y : ℕ} (pn : 0 < n) (eq : 2^h*n = 44486 + 3^13*q)
    (yc : y + 17 = 2^J*(3^a*n))
    (ok : 1000 * 2^(J-h)*3^a ≤ 936 * 81 * 2^(h-J)) : y < m q := by
  have scale : 0 < 2^(min J h)*n := Nat.mul_pos (by positivity) pn
  have bound : 1000 * (y + 17) ≤ 936 * 81 * (44486 + 3^13*q) := by
    calc
      1000 * (y + 17) = (1000 * 2^(J-h)*3^a) * (2^(min J h)*n) := by
        rw [yc, show (2:ℕ)^J = 2^(J-h) * 2^(min J h) by
          rw [← pow_add, Nat.sub_add_min_cancel]]
        ring
      _ ≤ (936 * 81 * 2^(h-J)) * (2^(min J h)*n) :=
        (Nat.mul_le_mul_right_iff scale).mpr ok
      _ = 936 * 81 * (44486 + 3^13*q) := by
        rw [← eq, min_comm J h, show (2:ℕ)^h = 2^(h-J) * 2^(min h J) by
          rw [← pow_add, Nat.sub_add_min_cancel]]
        ring
  unfold m
  omega

end CollatzConjecture.SuffixLong

namespace CollatzConjecture.SuffixLong
open PairedSuffix Function PairedInitialClocks OneFamilyComponentMinimum

/-- A match between arbitrary signed offsets in the three cycles.
The test compares the two cleared affine constant terms. -/
def Hit (D p a b u v : ℕ) : Prop :=
  a < 2^20 ∧ b < 2^20 ∧ u ≤ 20 ∧ v ≤ 20 ∧
  oddFactor 20 (sample D a) = 3^u ∧ oddFactor 20 (sample p b) = 3^v ∧
  2^20*shortcutStep^[20] (sample D a) + 3^v*(2^20+b) =
    2^20*shortcutStep^[20] (sample p b) + 3^u*(2^20+a)

private theorem intercept {d a u A : ℕ} (sd : d ≤ 136) (sa : a < 2^20)
    (large : 2^20 ≤ A) (res : A ≡ a [MOD 2^20])
    (fac : oddFactor 20 (sample d a) = 3^u) :
    2^20 * shortcutStep^[20] (A-d) + 3^u*(2^20+a) =
      3^u*A + 2^20*shortcutStep^[20] (sample d a) := by
  have he : A%2^20=a := Eq.trans res (Nat.mod_eq_of_lt sa)
  let z := A/2^20-1
  have rep : A=2^20*z+(2^20+a) := by unfold z; omega
  have value : A-d=2^20*z+sample d a := by unfold sample; omega
  rw [value,affine,fac,rep]
  ring

private theorem large_power {e U : ℕ} (big : 20 ≤ e) (pos : 0 < U) :
    2^20 ≤ 3^e*U :=
  (show (2:ℕ)^20 ≤ 3^20 by decide).trans
    ((Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) big).trans (Nat.le_mul_of_pos_right _ pos))

theorem merge {D p a b u v A B : ℕ} (sd : D ≤ 136) (sp : p ≤ 136)
    (test : Hit D p a b u v)
    (la : 2^20 ≤ A) (lb : 2^20 ≤ B) (res : A ≡ a [MOD 2^20])
    (lead : 3^u*A = 3^v*B) :
    shortcutStep^[20] (A-D) = shortcutStep^[20] (B-p) := by
  obtain ⟨sa,sb,_,_,fa,fb,bal⟩ := test
  have mod : 3^u*a ≡ 3^v*b [MOD 2^20] := by
    rw [mul_add (3^v),mul_add (3^u),mul_comm (3^v) (2^20),mul_comm (3^u) (2^20)] at bal
    unfold Nat.ModEq
    omega
  have co : Nat.Coprime (2^20) (3^v) := Nat.Coprime.pow_right v (by decide)
  have rb : B ≡ b [MOD 2^20] := by
    apply Nat.ModEq.cancel_left_of_coprime co
    rw [← lead]
    exact (res.mul_left _).trans mod
  have e := intercept sd sa la res fa
  have f := intercept sp sb lb rb fb
  rw [lead] at e
  omega

private theorem initial {H n l i q : ℕ} (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i) :
    shortcutStep^[H+11] (m q)+d i = 3^(7*l+k i+1)*(81*n) := by
  have st : shortcutStep^[11] (m q)+41 = 3*2^(11*l+i)*(81*n) := by
    rw [start_m,← align,mul_assoc,mul_left_comm (2^H),eq]
    unfold X
    ring
  have first := phase hi (by omega : 0<81*n) st
  rw [← align] at first
  rw [iterate_add_apply]
  exact first

set_option maxHeartbeats 600000

/-- Each accepted 20-step word with offset from the one- or three-cycle
supplies a smaller positive input visiting the second source's orbit. -/
theorem fast {H n l i q p a b u v : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i)
    (off : p=1 ∨ p=5 ∨ p=7 ∨ p=10)
    (res : 3^(7*l+k i+1)*(81*n) ≡ a [MOD 2^20]) (test : Hit (d i) p a b u v) :
    ∃ y j : ℕ, 0 < y ∧ y < m q ∧ shortcutStep^[20+(H+11)] (m q)=shortcutStep^[j] y := by
  obtain ⟨_,hd,hk⟩ := phase_bounds hi
  have pos : 0<81*n := by omega
  let E := 7*l+k i+1+u-v
  have leu := test.2.2.1
  have lev := test.2.2.2.1
  have lower : 40 ≤ E := by unfold E; omega
  have lim : 2^H*(81*n)<16*m q := by
    rw [mul_left_comm,eq]
    unfold m
    omega
  obtain ⟨y,j,py,sm,meet⟩ := SuffixThree.tiny big lower (by unfold E; omega) pos lim off
  have lead : 3^u*(3^(7*l+k i+1)*(81*n))=3^v*(3^E*(81*n)) := by
    rw [← mul_assoc (3^u),← mul_assoc (3^v),← pow_add,← pow_add,show u+(7*l+k i+1)=v+E by unfold E; omega]
  have joined := merge hd (by omega) test (large_power (by omega) pos)
    (large_power (by omega) pos) res lead
  rw [← initial pn eq hi align,← meet,Nat.add_sub_cancel,Nat.add_sub_cancel] at joined
  exact ⟨y,20+j,py,sm,by rw [iterate_add_apply,iterate_add_apply (f := shortcutStep) 20]; exact joined⟩

/-- Additional visitor starting at the signed −17 phase of the long cycle.
The last two hypotheses specify the exponent balance and size test,
both depending on the difference of the lap counts. -/
theorem long {H n l i q c a b u v L z : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i)
    (hc : c<11) (res : 3^(7*l+k i+1)*(81*n) ≡ a [MOD 2^20])
    (test : Hit (d i) (d c) a b u v) (laps : 2 ≤ L)
    (balance : 7*l+k i+5+u = 7*L+k c-3+z+v)
    (size : 1000*2^(11*L+c-6-H)*3^z ≤ 936*81*2^(H-(11*L+c-6))) :
    ∃ y j : ℕ, 0 < y ∧ y < m q ∧ shortcutStep^[20+(H+11)] (m q)=shortcutStep^[j] y := by
  obtain ⟨_,hd,_⟩ := phase_bounds hi
  obtain ⟨_,hp,_⟩ := phase_bounds hc
  have lev := test.2.2.2.1
  obtain ⟨y,py,yc,meet⟩ := from17 laps hc (by positivity : 0<3^z*n)
  have sm := size17 pn eq yc size
  have lead : 3^u*(3^(7*l+k i+1)*(81*n))=3^v*(3^(7*L+k c-3)*(3^z*n)) := by
    rw [show (81:ℕ) = 3^4 by decide]
    simp only [← mul_assoc,← pow_add]
    rw [show u+(7*l+k i+1+4) = v+(7*L+k c-3+z) by omega]
  have lb : 2^20 ≤ 3^(7*L+k c-3)*(3^z*n) := by
    rw [← mul_assoc,← pow_add]
    exact large_power (by omega) pn
  have joined := merge hd hp test (large_power (by omega) (by omega : 0<81*n))
    lb res lead
  rw [← initial pn eq hi align,← meet,Nat.add_sub_cancel,Nat.add_sub_cancel] at joined
  refine ⟨y,20+(11*L+c-6),py,sm,?_⟩
  rw [iterate_add_apply,iterate_add_apply (f := shortcutStep) 20]
  exact joined

#print axioms fast
#print axioms long
end CollatzConjecture.SuffixLong
