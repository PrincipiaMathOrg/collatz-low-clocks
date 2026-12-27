import Collatz.Community.Ledger.PreparedMersenneClockSync

namespace CollatzConjecture.PreparedMersenneObstruction
open Function
open PreparedMersenneClockSync (signedCarry)
open private exp_le odd_pow from Collatz.Community.Ledger.PreparedMersenneClockSync
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem carry_initial (b d : ℕ) (hd : d≤3^b) :
    signedCarry b d 0=d := by
  unfold signedCarry
  simp only [shortcutOddCount, Nat.add_zero,iterate_zero,id_eq,pow_zero,one_mul]
  push_cast [Nat.cast_sub hd]
  ring

theorem carry_even (b d H : ℕ)
    (par : shortcutStep^[H] (3^b-d)%2=0) :
    signedCarry b d (H+1)=signedCarry b d H := by
  let x := shortcutStep^[H] (3^b-d)
  have hx : (2:ℤ)*(shortcutStep x : ℤ)=x := by
    exact_mod_cast two_mul_shortcutStep_of_mod_two_eq_zero par
  change x%2=0 at par
  unfold signedCarry
  rw [shortcutOddCount_succ_last,iterate_succ_apply']
  change (3:ℤ)^(b+(shortcutOddCount H (3^b-d)+x%2))-2^(H+1)*(shortcutStep x : ℤ)
    =3^(b+shortcutOddCount H (3^b-d))-2^H*(x:ℤ)
  rw [par,Nat.add_zero,pow_succ (2:ℤ) H,mul_assoc,hx]

theorem carry_odd (b d H : ℕ)
    (par : shortcutStep^[H] (3^b-d)%2=1) :
    signedCarry b d (H+1)=3*signedCarry b d H-(2:ℤ)^H := by
  let x := shortcutStep^[H] (3^b-d)
  have hx : (2:ℤ)*(shortcutStep x : ℤ)=3*(x:ℤ)+1 := by
    exact_mod_cast two_mul_shortcutStep_of_mod_two_eq_one par
  change x%2=1 at par
  unfold signedCarry
  rw [shortcutOddCount_succ_last,iterate_succ_apply']
  change (3:ℤ)^(b+(shortcutOddCount H (3^b-d)+x%2))-2^(H+1)*(shortcutStep x : ℤ)
    =3*(3^(b+shortcutOddCount H (3^b-d))-2^H*(x:ℤ))-2^H
  rw [par,←Nat.add_assoc,pow_succ (3:ℤ),pow_succ (2:ℤ) H,mul_assoc,hx]
  ring

private theorem mersenne_even (h : ℕ) : ((3:ℕ)^h-1)%2=0 := by
  have hp : 0<(3:ℕ)^h := by positivity
  have ho := odd_pow h
  omega

/-- A Mersenne prepared starting point has no positive signed carry except
one. If it still has carry one, at most one odd step has occurred. -/
theorem mersenne_carry (h H : ℕ) :
    signedCarry h 1 H≤0 ∨
      (signedCarry h 1 H=1 ∧ shortcutOddCount H (3^h-1)≤1) := by
  induction H with
  | zero =>
    have hp : 1≤(3:ℕ)^h := by
      have : 0<(3:ℕ)^h := by positivity
      omega
    right
    exact ⟨carry_initial h 1 hp,by simp [shortcutOddCount]⟩
  | succ H ih =>
    let x := shortcutStep^[H] (3^h-1)
    by_cases he : x%2=0
    · have hc := carry_even h 1 H he
      have ho := shortcutOddCount_succ_last H (3^h-1)
      change shortcutOddCount (H+1) (3^h-1)=shortcutOddCount H (3^h-1)+x%2 at ho
      rw [he,Nat.add_zero] at ho
      rw [hc,ho]
      exact ih
    · have ho : x%2=1 := by omega
      have hc := carry_odd h 1 H ho
      have cnt := shortcutOddCount_succ_last H (3^h-1)
      change shortcutOddCount (H+1) (3^h-1)=shortcutOddCount H (3^h-1)+x%2 at cnt
      rw [ho] at cnt
      have pos : (0:ℤ)<2^H := by positivity
      rcases ih with ih|⟨ih,io⟩
      · left; omega
      · by_cases hs : H<2
        · have ho' : shortcutStep^[H] (3^h-1)%2=1 := ho
          have hzero : H≠0 := by
            intro hz
            rw [hz,iterate_zero,id_eq,mersenne_even] at ho'
            omega
          have h1 : H=1 := by omega
          subst H
          have ci : shortcutOddCount 1 (3^h-1)=0 := by
            rw [show 1=0+1 by decide,shortcutOddCount_succ_mod,mersenne_even]
            simp [shortcutOddCount]
          right
          rw [hc,ih,cnt,ci]
          norm_num
        · have hn : (4:ℕ)≤2^H := by
            exact (by decide : (4:ℕ)≤2^2).trans (exp_le 2 2 H (by decide) (by omega))
          have hz : (4:ℤ)≤2^H := by exact_mod_cast hn
          left; omega

private theorem carry_of_halvings (b d L H w : ℕ)
    (hh : H≤L) (hd : d≤3^b)
    (phase : (3:ℕ)^b=d+2^L*w) :
    shortcutOddCount H (3^b-d)=0 ∧ signedCarry b d H=d := by
  have shape : (3:ℕ)^b-d=2^H*(2^(L-H)*w) := by
    rw [phase,←mul_assoc,←pow_add,show H+(L-H)=L by omega]
    omega
  have co : shortcutOddCount H (3^b-d)=0 := by
    rw [shape]
    exact shortcutOddCount_two_pow_mul H _
  have meet : shortcutStep^[H] (3^b-d)=2^(L-H)*w := by
    rw [shape]
    exact shortcutIterate_two_pow_mul H _
  refine ⟨co,?_⟩
  unfold signedCarry
  rw [co,Nat.add_zero,meet]
  have p : (3:ℤ)^b=(d:ℤ)+2^L*(w:ℤ) := by exact_mod_cast phase
  push_cast
  rw [p,←mul_assoc,←pow_add,show H+(L-H)=L by omega]
  ring

private theorem upper_mod8 (t : ℕ) : (3:ℕ)^(517+42*t)%8=3 := by
  have h9 : (3:ℕ)^2 ≡ 1 [MOD 8] := by decide
  have hm : (3:ℕ)^(517+42*t) ≡ 3 [MOD 8] := by
    rw [show 517+42*t=1+2*(258+21*t) by omega,pow_add,pow_mul,pow_one]
    simpa only [one_pow,mul_one] using
      (show (3:ℕ) ≡ 3 [MOD 8] from rfl).mul (h9.pow (258+21*t))
  exact hm

/-- The phase is written as an exact affine shape to avoid unbounded
discrete-log computation inside the proof. -/
theorem upper_carry_phase (t L H w : ℕ) (hL : 3≤L) (hH : H≤L)
    (phase : (3:ℕ)^(518+42*t)=49+2^L*w) :
    signedCarry (517+42*t) 17 H=17 ∨ signedCarry (517+42*t) 17 H=49 := by
  let b := 517+42*t
  let x := (3:ℕ)^b-17
  have bp : 17≤(3:ℕ)^b :=
    (by decide : 17≤(3:ℕ)^3).trans (exp_le 3 3 _ (by decide) (by dsimp [b];omega))
  have hx8 : x%8=2 := by
    have hm := upper_mod8 t
    change (3:ℕ)^b%8=3 at hm
    dsimp [x]
    omega
  have hxe : x%2=0 := by omega
  have it0 : shortcutStep^[0] x=x := rfl
  have it1 : shortcutStep^[1] x=x/2 := by
    simpa only [iterate_one] using shortcutStep_of_mod_two_eq_zero hxe
  have ho1 : shortcutStep^[1] x%2=1 := by rw [it1];omega
  have c0 : signedCarry b 17 0=17 := carry_initial b 17 bp
  have c1 : signedCarry b 17 1=17 := by
    have h := carry_even b 17 0 (by change shortcutStep^[0] x%2=0;simpa using hxe)
    simpa only [Nat.zero_add,c0] using h
  by_cases hs : H<2
  · left
    interval_cases H <;> assumption
  · right
    let i := H-2
    have eq : H= i+2 := by dsimp [i];omega
    have hx1 : 2*(shortcutStep^[1] x)=x := by rw [it1];omega
    have hx2 : 2*(shortcutStep^[2] x)=3*(shortcutStep^[1] x)+1 := by
      rw [show 2=1+1 by decide,iterate_succ_apply']
      exact two_mul_shortcutStep_of_mod_two_eq_one ho1
    have hph : (3:ℕ)^(b+1)=49+2^L*w := by
      change (3:ℕ)^(517+42*t+1)=49+2^L*w
      rw [show 517+42*t+1=518+42*t by omega];exact phase
    have hph' := hph
    rw [pow_succ] at hph'
    have hxval : x+17=3^b := by dsimp [x];omega
    have h2 : shortcutStep^[2] x=2^(L-2)*w := by
      have h4 : 2^L*w=4*(2^(L-2)*w) := by
        conv_rhs =>
          rw [←show (2:ℕ)^2=4 by decide,←mul_assoc,←pow_add,show 2+(L-2)=L by omega]
      omega
    have ho2 : shortcutOddCount 2 x=1 := by
      rw [show 2=1+1 by decide,shortcutOddCount_succ_last,ho1]
      rw [show 1=0+1 by decide,shortcutOddCount_succ_last,it0,hxe]
      simp [shortcutOddCount]
    have shap : shortcutStep^[2] x=2^i*(2^(L-H)*w) := by
      rw [h2,←mul_assoc,←pow_add,show i+(L-H)=L-2 by omega]
    have co : shortcutOddCount H x=1 := by
      rw [show H=2+i by omega,shortcutOddCount_iterate_add,ho2,shap,
        shortcutOddCount_two_pow_mul,Nat.add_zero]
    have meet : shortcutStep^[H] x=2^(L-H)*w := by
      rw [eq,iterate_add_apply,shap,←eq]
      exact shortcutIterate_two_pow_mul i _
    unfold signedCarry
    change (3:ℤ)^(b+shortcutOddCount H x)-2^H*(shortcutStep^[H] x:ℤ)=49
    rw [co,meet]
    have hphz : (3:ℤ)^(b+1)=49+2^L*(w:ℤ) := by exact_mod_cast hph
    push_cast
    rw [hphz,←mul_assoc,←pow_add,show H+(L-H)=L by omega]
    ring

/-- No prepared upper meeting in the explicit long E,O,E… cylinder, for
any Mersenne exponent, throughout the proven synchronization wedge. -/
theorem upper_no_contact (t L H J h w : ℕ) (hL : 3≤L)
    (hH : H≤L) (hJ : J≤L)
    (room : 49*max H J≤15420+1260*t)
    (phase : (3:ℕ)^(518+42*t)=49+2^L*w) :
    shortcutStep^[H] (3^(517+42*t)-17)≠shortcutStep^[J] (3^h-1) := by
  intro hit
  obtain ⟨_,_,hc,_,_⟩ := PreparedMersenneClockSync.pure_upper t h H J room hit
  have hu := upper_carry_phase t L H w hL hH phase
  have hv := mersenne_carry h J
  rcases hu with hu|hu <;> rcases hv with hv|⟨hv,_⟩ <;> omega

/-- In the all-even lower cylinder, any synchronized Mersenne contact
has donor ready exponent at least a−4 (indeed equal to it). -/
theorem lower_no_deep_contact (t L H J h w : ℕ) (hH : H≤L) (hJ : J≤L)
    (room : 49*max H J≤24180+1980*t)
    (phase : (3:ℕ)^(808+66*t)=1+2^L*w)
    (hit : shortcutStep^[H] (3^(808+66*t)-1)=shortcutStep^[J] (3^h-1)) :
    h+h%2=808+66*t := by
  have hb : 1≤(3:ℕ)^(808+66*t) := by
    have : 0<(3:ℕ)^(808+66*t) := by positivity
    omega
  obtain ⟨ho,hcarry⟩ := carry_of_halvings (808+66*t) 1 L H w hH hb phase
  obtain ⟨_,hc,hcarr,_,_⟩ := PreparedMersenneClockSync.pure_lower t h H J room hit
  have hinv := mersenne_carry h J
  rw [ho,Nat.add_zero] at hc
  rw [hcarry] at hcarr
  rcases hinv with hbad|⟨_,hsmall⟩
  · omega
  · omega

#print axioms carry_initial
#print axioms carry_even
#print axioms carry_odd
#print axioms mersenne_carry
#print axioms upper_carry_phase
#print axioms upper_no_contact
#print axioms lower_no_deep_contact
end CollatzConjecture.PreparedMersenneObstruction
