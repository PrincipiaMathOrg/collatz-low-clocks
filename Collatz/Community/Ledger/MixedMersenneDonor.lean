import Collatz.Community.Ledger.MixedNamedEvenHelper
namespace CollatzConjecture.MixedMersenneDonor
open Function MixedNamedEvenHelper
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private factor from Collatz.Community.Ledger.MixedNamedEvenHelper
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def D (t : ℕ) := (2^(a t)-13)/9

theorem phase (s : ℕ) : (2:ℕ)^(a (9*s))%10368=6016 := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    rw [show a (9*(s+1))=a (9*s)+54 by unfold a;omega,pow_add,Nat.mul_mod,ih]
    decide +kernel

theorem shape (s : ℕ) : D (9*s)%1152=667 ∧ 9*D (9*s)+13=2^(a (9*s)) := by
  have h:=phase s
  have e:=Nat.mod_add_div ((2:ℕ)^(a (9*s))) 10368
  rw [h] at e
  let k:=((2:ℕ)^(a (9*s)))/10368
  have fac : 2^(a (9*s))=6016+10368*k := e.symm
  unfold D;rw [fac];omega

private theorem shared (s : ℕ) :
    shortcutStep^[8] (c (9*s))=shortcutStep^[5] (9*D (9*s)-1) := by
  let t:=9*s
  let u:=(2:ℕ)^(a t-8)
  have pos : 16≤u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4≤a t-8 by unfold a;omega)
  have f:=factor t 8 (by unfold a;omega)
  change 2^(a t)=256*u at f
  have low : c t=294058+2^8*(72*(u-16)) := by unfold c;omega
  have h : 9*D t+13=2^(a t) := (shape s).2
  have hi : 9*D t-1=4082+2^5*(8*(u-16)) := by omega
  change shortcutStep^[8] (c t)=shortcutStep^[5] (9*D t-1)
  rw [low,hi,shortcutIterate_add_pow,shortcutIterate_add_pow]
  have val : shortcutStep^[8] 294058=shortcutStep^[5] 4082 := by decide +kernel
  have coeff : 72*shortcutSlope 8 294058=8*shortcutSlope 5 4082 := by decide +kernel
  rw [val,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (shortcutSlope 8 _),Nat.mul_comm (shortcutSlope 5 _),coeff]

private theorem donor3 (s : ℕ) :
    shortcutStep^[3] (D (9*s))=2^(a (9*s)-3)-1 := by
  obtain ⟨idx,val⟩:=shape s
  let k:=D (9*s)/1152
  have eqn : D (9*s)=667+2^3*(144*k) := by dsimp [k];omega
  have f:=factor (9*s) 3 (by unfold a;omega)
  conv_lhs => rw [eqn,shortcutIterate_add_pow,show shortcutStep^[3] 667=751 by decide,show shortcutSlope 3 667=9 by decide]
  omega

private theorem upper (t : ℕ) :
    shortcutStep^[62] (9*c t-1)=shortcutStep^[35] (2^(a t-24)-1) := by
  rw [upper62,show a t-24=35+(a t-59) by unfold a;omega,pow_add,run _ _ (Nat.two_pow_pos _)]

private theorem label {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem comparison {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (donor : P (D (9*s)) ↔ P (9*D (9*s)-1)) :
    (P (c (9*s)) ↔ P (9*c (9*s)-1)) ↔
    (P (2^(a (9*s)-3)-1) ↔ P (2^(a (9*s)-24)-1)) := by
  have cd:=label inv 8 (c (9*s))
  rw [shared] at cd
  have d0:=label inv 3 (D (9*s))
  rw [donor3] at d0
  have left:=cd.trans ((label inv 5 _).symm.trans (donor.symm.trans d0))
  have u:=label inv 62 (9*c (9*s)-1)
  rw [upper] at u
  have right:=u.trans (label inv 35 _).symm
  exact ⟨fun old=>left.symm.trans (old.trans right),fun new=>left.trans (new.trans right.symm)⟩

#print axioms comparison
end CollatzConjecture.MixedMersenneDonor
