import Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
namespace CollatzConjecture.TriplingLowerFirstShortSignedReturn
open Function
open private affine from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
/-- When the short cofactor has the indicated dyadic divisibility, its native orbit
meets the far arm of an interval-funded gate. -/
theorem of_deep {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B : ℕ}
    (parent : 2^51*v=81*B+509) (deep : 2^111∣3^32*v+617)
    (below : TriplingAgreementBelowWith W P B) : P (9*(2^40*v)-1) ↔ P 1 := by
  obtain ⟨u,hu⟩:=deep
  change 1853020188851841*v+617=2596148429267413814265248164610048*u at hu
  have up : 0<u := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [Nat.mul_zero] at hu
    omega
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt up)
  simp only [Nat.succ_eq_add_one] at hu
  let h:=237684487542793012780631851006+237684487542793012780631851008*j
  change 2251799813685248*v=81*B+509 at parent
  have eqh : 32768*h+65536=5559060566555523*v+1851 := by
    calc
      _ = 3*(2596148429267413814265248164610048*(j+1)) := by dsimp only [h];ring
      _ = _ := by rw [←hu];ring
  have hm8 : h ≡ 2715670 [MOD 8] := by
    change (237684487542793012780631851006+237684487542793012780631851008*j)%8=6
    rw [Nat.add_mod,Nat.mul_mod];norm_num
  have ha : 32768*h+65536 ≡ 1851 [MOD 4782969] := by
    change (32768*h+65536)%4782969=1851
    rw [eqh,Nat.add_mod,Nat.mul_mod];norm_num
  have hraw := Nat.ModEq.add_right_cancel' 65536 (ha.trans
    (show 32768*2715670+65536 ≡ 1851 [MOD 4782969] by decide).symm)
  have hm3 : h ≡ 2715670 [MOD 4782969] := Nat.ModEq.cancel_left_of_coprime (by decide) hraw
  have both:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 4782969)).mp ⟨hm8,hm3⟩
  change h%38263752=2715670 at both
  have he : h=2715670+38263752*(h/38263752) := by
    have a:=Nat.mod_add_div h 38263752;rw [both] at a;exact a.symm
  have wt : W h≤h := by
    calc
      W h = W (2715670+38263752*(h/38263752)) := congrArg W he
      _ ≤ _ := TriplingAffineRoute.light_sound hw (c:=(2715670,38263752)) (by decide) (h/38263752)
      _ = h := he.symm
  have fee : 38*h<B := by nlinarith only [eqh,parent, Nat.zero_le B, Nat.zero_le v]
  have pos : 0<h := by dsimp only [h];positivity
  have adm : h%9=1 := by
    calc
      _ = (2715670+38263752*(h/38263752))%9 := congrArg (fun n=>n%9) he
      _ = _ := by rw [Nat.add_mod,Nat.mul_mod];norm_num
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have gate := below h pos adm (wt.trans_lt ((lt_of_le_of_lt (by nlinarith only [Nat.zero_le h] : h≤38*h) fee).trans_le rank))
  have low := TriplingInitialInterval38.initial_interval hp hw below pos (fee.trans_le rank)
  have Q : 9*h-1=(2^96*27-19)+(2^96*27)*j := by
    apply Nat.sub_eq_of_eq_add
    change 9*(237684487542793012780631851006+237684487542793012780631851008*j)=2139160387885137115025686659053+2139160387885137115025686659072*j+1
    ring
  have G : 3^42*v-1=(2^111*3^10-36433234)+(2^111*3^10)*j := by
    change 109418989131512359209*v-1=153299968599811518318548638872022291118+153299968599811518318548638872058724352*j
    have hg : 109418989131512359209*v+36433233=153299968599811518318548638872058724352*(j+1) := by
      calc
        _ = 59049*(1853020188851841*v+617) := by ring
        _ = _ := by rw [hu];ring
    apply Nat.sub_eq_of_eq_add
    apply Nat.add_right_cancel (m:=36433233)
    rw [hg]
    ring
  have l : shortcutStep^[111] (3^42*v-1)=(3^66-7)+3^66*j := by
    rw [G];exact affine (by decide +kernel) (by decide) (by decide +kernel) j
  have r : shortcutStep^[96] (9*h-1)=(3^66-7)+3^66*j := by
    rw [Q];exact affine (by decide +kernel) (by decide) (by decide +kernel) j
  have vpos : 0<v := by clear * -parent;omega
  have native : shortcutStep^[40] (9*(2^40*v)-1)=3^42*v-1 := by
    rw [show 9*(2^40*v)=2^40*(9*v) by ring,adaptive_odd_shift 40 (9*v) (by positivity)]
    rw [show 3^40*(9*v)=3^42*v by ring]
  exact (label hp native).trans ((label hp l).trans ((label hp r).symm.trans (gate.symm.trans low)))

#print axioms of_deep
end CollatzConjecture.TriplingLowerFirstShortSignedReturn
