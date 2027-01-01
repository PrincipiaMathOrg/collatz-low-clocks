import Collatz.Community.Ledger.DirectGeneralCentrePairNow
import Collatz.Community.Ledger.DirectPrefixPackets

namespace CollatzConjecture.CompatibleCentrePacketActionNow
open Function
open DirectCentreCarryNow (centreNum actual_shift append_num)
open DirectGeneralCentrePairNow (Compatible)
open PreparedDebtConstructiveNow (actualWord actualWord_identity)
open DirectPrefixPackets (Atom)
open PureIntegerRelayTail (a)
set_option maxHeartbeats 5000000

/-- An equal-clock packet is an action on exact rational compatible
pairs, not an assertion about the orbit of a rational point. -/
theorem packet_action {h o r x k A : ℕ} {L U : List Bool}
    (p : Atom h o r x) (c : Compatible L U k A) (hp : 0<A) :
    ∃ A' > 0,
      Compatible (L++actualWord h r) (U++actualWord h (9*r-1)) (k+h) A' ∧
      A'+2^k*3^o*r=3^o*A+2^k*2^h*x := by
  let l := actualWord h r
  let u := actualWord h (9*r-1)
  obtain ⟨lenL,lenU,numL,numU⟩ := c
  obtain ⟨lenl,col,_⟩ := actualWord_identity h r
  obtain ⟨lenu,cou,_⟩ := actualWord_identity h (9*r-1)
  change l.length=h at lenl
  change u.length=h at lenu
  change l.count true=shortcutOddCount h r at col
  change u.count true=shortcutOddCount h (9*r-1) at cou
  rw [p.clo] at col
  rw [p.chi] at cou
  have el := actual_shift h r
  have eu := actual_shift h (9*r-1)
  rw [p.clo,p.lo] at el
  rw [p.chi,p.hi] at eu
  change 3^o*(r+1)+centreNum l=2^h*(x+1) at el
  change 3^o*(9*r-1+1)+centreNum u=2^h*(9*x-1+1) at eu
  have rpos := p.rpos
  have xpos := p.xpos
  rw [Nat.sub_add_cancel (by omega : 1≤9*r),
      Nat.sub_add_cancel (by omega : 1≤9*x)] at eu
  have eq : centreNum u+9*2^h=9*centreNum l+9*3^o := by
    nlinarith only [el,eu]
  have nl : centreNum (L++l)=3^o*(2^k+A)+2^k*centreNum l := by
    rw [append_num,col,numL,lenL]
  have nu : centreNum (U++u)=3^o*(9*A)+2^k*centreNum u := by
    rw [append_num,cou,numU,lenU]
  have he : centreNum (U++u)+9*2^(k+h)=9*centreNum (L++l) := by
    rw [nl,nu,pow_add]
    nlinarith only [congrArg (fun z : ℕ => 2^k*z) eq]
  have hu : 0<centreNum (U++u) := by
    rw [nu]
    positivity
  let A' := centreNum (L++l)-2^(k+h)
  have hA : 0<A' := by dsimp [A']; omega
  have ha : centreNum (L++l)=2^(k+h)+A' := by dsimp [A']; omega
  have hAu : centreNum (U++u)=9*A' := by omega
  refine ⟨A',hA,⟨?_,?_,ha,hAu⟩,?_⟩
  · change (L++l).length=k+h
    rw [List.length_append,lenL,lenl]
  · change (U++u).length=k+h
    rw [List.length_append,lenU,lenu]
  have e : A'+2^k*3^o*r=3^o*A+2^k*2^h*x := by
    rw [pow_add] at ha
    have E := congrArg (fun z : ℕ => 2^k*z) el
    nlinarith only [ha,nl,E]
  exact e

/-- The outermost atom determines a mod-nine grade independently of
the compatible centre supplied as its input. -/
theorem packet_phase {h o r x k A A' s : ℕ} {L U : List Bool}
    (p : Atom h o r x) (c : Compatible L U k A)
    (co : Compatible (L++actualWord h r) (U++actualWord h (9*r-1)) (k+h) A')
    (ho : 4≤o) (phase : x+12 ≡ 2^(a s) [MOD 81]) :
    (2:ℕ)^(a s+(k+h)) ≡ 12*2^(k+h)+A' [MOD 81] := by
  let l := actualWord h r
  obtain ⟨lenL,_,_,_⟩ := c
  obtain ⟨_,_,num,_⟩ := co
  change centreNum (L++l)=2^(k+h)+A' at num
  obtain ⟨_,col,_⟩ := actualWord_identity h r
  change l.count true=shortcutOddCount h r at col
  rw [p.clo] at col
  have e := actual_shift h r
  rw [p.clo,p.lo] at e
  change 3^o*(r+1)+centreNum l=2^h*(x+1) at e
  have m0 : (3:ℕ)^o ≡ 0 [MOD 81] := by
    change (3:ℕ)^o%81=0%81
    rw [Nat.zero_mod]
    apply Nat.mod_eq_zero_of_dvd
    rw [show o=4+(o-4) by omega,pow_add]
    exact ⟨3^(o-4),rfl⟩
  have m1 : (2:ℕ)^h*(x+1) ≡ centreNum l [MOD 81] := by
    rw [←e]
    simpa only [zero_mul,zero_add] using
      ((m0.mul_right (r+1)).add_right (centreNum l))
  have m2 : centreNum (L++l) ≡ 2^k*centreNum l [MOD 81] := by
    rw [append_num,col,lenL]
    simpa only [zero_mul,zero_add] using
      ((m0.mul_right (centreNum L)).add_right (2^k*centreNum l))
  have m3 := m2.trans (m1.symm.mul_left (2^k))
  have m4 := m3.add_right (11*2^(k+h))
  rw [num] at m4
  have lhs : 2^(k+h)+A'+11*2^(k+h)=12*2^(k+h)+A' := by ring
  have rhs : 2^k*(2^h*(x+1))+11*2^(k+h)=2^(k+h)*(x+12) := by rw [pow_add];ring
  rw [lhs,rhs] at m4
  have m5 := m4.trans (phase.mul_left (2^(k+h)))
  rw [show (2:ℕ)^(k+h)*2^(a s)=2^(a s+(k+h)) by rw [←pow_add,Nat.add_comm]] at m5
  exact m5.symm

/-- Every one of the nine coarse grades has an exact compatible
positive rational centre of length at most 28. No new table search. -/
theorem mod_nine_seed (s : ℕ) (hs : s<9) :
    ∃ L U : List Bool, ∃ k A : ℕ, k≤28 ∧ 0<A ∧
      Compatible L U k A ∧
      (2:ℕ)^(a s+k) ≡ 12*2^k+A [MOD 81] := by
  obtain ⟨h,o,r,x,hl,ho,p,phase⟩ := DirectPrefixPackets.nine_atoms s hs
  let L := DirectJointCentreNow.lower
  let U := DirectJointCentreNow.upper
  have c : Compatible L U 8 49 := by unfold Compatible; decide +kernel
  obtain ⟨A',hA',c',_⟩ := packet_action p c (by decide : 0<49)
  have ph : x+12 ≡ 2^(a s) [MOD 81] := by
    change (x+12)%81=(2:ℕ)^(812+66*s)%81
    exact phase
  exact ⟨L++actualWord h r,U++actualWord h (9*r-1),8+h,A',
    by omega,hA',c',packet_phase p c c' ho ph⟩

#print axioms packet_action
#print axioms packet_phase
#print axioms mod_nine_seed
end CollatzConjecture.CompatibleCentrePacketActionNow
