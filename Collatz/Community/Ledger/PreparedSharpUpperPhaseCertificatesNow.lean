import Collatz.Community.Ledger.PreparedResidueSignatureNow
import Collatz.Community.Ledger.PreparedExactWalletNow

namespace CollatzConjecture.PreparedSharpUpperPhaseCertificatesNow
open Function
open PreparedResidueSignatureNow (sig sig_exact phase_sig modPow modPow_eq residue_sub)
open PreparedDebtConstructiveNow (debtWord recover realize)
open PreparedMersenneClockSync (signedCarry)
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (C)
open PurePreparedLowerAnyClock (W)
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- Take one exact residue certificate and transport its count and debt
to the entire progression, using only binary modular power at the base. -/
theorem fixed_sig (p c m v d x o : ℕ) (A : ℤ)
    (hd : d≤3^p) (hx : x<2^(m+3))
    (hp : modPow 3 (2^(m+3)) p=(x+d)%2^(m+3))
    (hs : sig (m+3) d x=(o,A)) :
    (shortcutOddCount (m+3) (3^(p+2*(2^m*c*v))-d),
      signedCarry (p+2*(2^m*c*v)) d (m+3))=(o,A) := by
  have hp' : (3:ℕ)^p%2^(m+3)=(x+d)%2^(m+3) :=
    (modPow_eq 3 (2^(m+3)) p).symm.trans hp
  have hs' := residue_sub (3^p) (x+d) d (2^(m+3)) hd (by omega) hp'
  rw [show x+d-d=x by omega,Nat.mod_eq_of_lt hx] at hs'
  have h := sig_exact p d (m+3) hd
  rw [hs',hs] at h
  exact (phase_sig p c m v d hd).trans h.symm

private theorem upper_sig (r m v x o : ℕ) (A : ℤ)
    (hx : x<2^(m+3))
    (hp : modPow 3 (2^(m+3)) (517+42*r)=(x+17)%2^(m+3))
    (hs : sig (m+3) 17 x=(o,A)) :
    let t := r+2^m*v
    (shortcutOddCount (m+3) (3^(517+42*t)-17),
      signedCarry (517+42*t) 17 (m+3))=(o,A) := by
  have hd : 17≤(3:ℕ)^(517+42*r) :=
    (by decide : 17≤(3:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := fixed_sig (517+42*r) 21 m v 17 x o A hd hx hp hs
  rw [show 517+42*r+2*(2^m*21*v)=517+42*(r+2^m*v) by ring] at h
  exact h

/-- An empty count menu rules out every independent clock up to the
specified synchronized cap. No bound on the target exponent is needed. -/
theorem upper_empty (t K h I J o : ℕ) (A : ℤ)
    (hs : (shortcutOddCount K (3^(517+42*t)-17),
      signedCarry (517+42*t) 17 K)=(o,A))
    (empty : ∀ q : Fin (K+1), debtWord K q.val A=none)
    (wedge : 49*K≤15420+1260*t) (hI : I≤K) (hJ : J≤K) :
    shortcutStep^[I] (3^(517+42*t)-17)≠shortcutStep^[J] (3^h-1) := by
  intro hit
  have hm := max_le hI hJ
  have eq := (PreparedMersenneClockSync.pure_upper t h I J (by omega) hit).1
  rw [eq] at hit
  have hp : shortcutStep^[K] (3^(517+42*t)-17)=shortcutStep^[K] (3^h-1) := calc
    _=shortcutStep^[K-J] (shortcutStep^[J] (3^(517+42*t)-17)) := by rw [←iterate_add_apply,show K-J+J=K by omega]
    _=shortcutStep^[K-J] (shortcutStep^[J] (3^h-1)) := by rw [hit]
    _=_ := by rw [←iterate_add_apply,show K-J+J=K by omega]
  have hc := (PreparedMersenneClockSync.pure_upper t h K K (by simpa using wedge) hp).2.1
  have hr := recover hp hc.symm
  have hA := congrArg Prod.snd hs
  change signedCarry (517+42*t) 17 K=A at hA
  rw [hA] at hr
  let q : Fin (K+1) := ⟨shortcutOddCount K (3^h-1),by have hh := shortcutOddCount_le K (3^h-1);omega⟩
  have hn := empty q
  change debtWord K (shortcutOddCount K (3^h-1)) A=none at hn
  rw [hn] at hr
  contradiction

theorem upper_nonempty (t K h q o : ℕ) (A : ℤ)
    (hs : (shortcutOddCount K (3^(517+42*t)-17),
      signedCarry (517+42*t) 17 K)=(o,A))
    (hc : h+q=517+42*t+o) (hn : debtWord K q A≠none) :
    shortcutStep^[K] (3^(517+42*t)-17)=shortcutStep^[K] (3^h-1) := by
  have ho := congrArg Prod.fst hs
  have hA := congrArg Prod.snd hs
  change shortcutOddCount K (3^(517+42*t)-17)=o at ho
  change signedCarry (517+42*t) 17 K=A at hA
  cases hd : debtWord K q A with
  | none => contradiction
  | some w =>
    apply realize (w:=w) (q:=q)
    · rw [hA];exact hd
    · omega

def r168 : ℕ := 39349971066092382770030042406591556408912371852479
def r169 : ℕ := 27657957967445159424400563744861292251664911508671
def t168 (v : ℕ) := r168+2^165*v
def t169 (v : ℕ) := r169+2^166*v

theorem no168_before (v h I J : ℕ) (hI : I≤167) (hJ : J≤167) :
    shortcutStep^[I] (3^(517+42*t168 v)-17)≠shortcutStep^[J] (3^h-1) := by
  have hs := upper_sig r168 164 (2*v)
    62357403192785191176690552862561408838653121833642 1 49
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  dsimp only at hs
  rw [show r168+2^164*(2*v)=t168 v by unfold t168;rw [pow_succ];ring] at hs
  exact upper_empty (t168 v) 167 h I J 1 49 hs (by decide +kernel) (by omega) hI hJ

theorem contact168 (v : ℕ) :
    shortcutStep^[168] (3^(517+42*t168 v)-17)=shortcutStep^[168] (3^(b (t168 v)-65)-1) := by
  have hs := upper_sig r168 165 v
    62357403192785191176690552862561408838653121833642 2
    (-187072209578355573530071658587684226515959365500781)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply upper_nonempty (t168 v) 168 (b (t168 v)-65) 67 2 _ hs
  · unfold b;omega
  · decide +kernel

theorem no169_before (v h I J : ℕ) (hI : I≤168) (hJ : J≤168) :
    shortcutStep^[I] (3^(517+42*t169 v)-17)≠shortcutStep^[J] (3^h-1) := by
  have hs := upper_sig r169 165 (2*v)
    155893507981962977941726382156403522096632804584106 2
    (-93536104789177786765035829293842113257979682750317)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  dsimp only at hs
  rw [show r169+2^165*(2*v)=t169 v by unfold t169;rw [pow_succ];ring] at hs
  exact upper_empty (t169 v) 168 h I J 2 _ hs (by decide +kernel) (by omega) hI hJ

theorem contact169 (v : ℕ) :
    shortcutStep^[169] (3^(517+42*t169 v)-17)=shortcutStep^[169] (3^(b (t169 v)-71)-1) := by
  have hs := upper_sig r169 166 v
    530037927138674125001869699331771975128551535585962 3
    (-654752733524244507355250805056894792805857779252807)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply upper_nonempty (t169 v) 169 (b (t169 v)-71) 74 3 _ hs
  · unfold b;omega
  · decide +kernel

/-- Actual W1 upper donor on the sharp-169 progression, not just a
Mersenne-to-Mersenne symbolic contact. -/
theorem physical169 (v : ℕ) :
    let t := t169 v
    let e := b t-71
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^(348+24*t)*C e<B t ∧
      shortcutStep^[b t+114] (C e)=shortcutStep^[a t+169] (9*B t-1) := by
  let t := t169 v
  let e := b t-71
  have ev : e%2=0 := by dsimp [e];unfold b;omega
  have ph : e%6=2 := by dsimp [e];unfold b;omega
  have hf : 64≤e+e%2 := by dsimp [e];unfold b;omega
  have hr : e+e%2+18+(348+24*t)≤a t := by dsimp [e];unfold b a;omega
  have hh := PurePreparedLowerAnyClock.any_clock_upper_short t e 169 169
    (348+24*t) (by omega) hf hr (contact169 v)
  dsimp only at hh
  simp only [ev,add_zero,if_true,if_neg (by omega : e%6≠0)] at hh
  obtain ⟨hp,hrow,hfee,hsh,_,hhit⟩ := hh
  have hclock : 28+e+169-12=b t+114 := by dsimp [e];unfold b;omega
  rw [hclock] at hhit
  exact ⟨hp,hrow,hfee,hsh,hhit⟩

#print axioms fixed_sig
#print axioms upper_empty
#print axioms upper_nonempty
#print axioms no168_before
#print axioms contact168
#print axioms no169_before
#print axioms contact169
#print axioms physical169
end CollatzConjecture.PreparedSharpUpperPhaseCertificatesNow
