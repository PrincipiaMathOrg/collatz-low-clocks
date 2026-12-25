import Collatz.Community.Ledger.PureOriginalInversePhysicalNow
import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.OriginalInverseOddStretchNow
open Function TriplingNineStackedThree
open CofactorIntegerRelayNow (M C tower)
open UniversalIntegerRelay (W K D)
open CofactorTerminalPaymentNow (absolute_cash terminal_label)
open private gate0 atom0 from Collatz.Community.Ledger.CofactorLowRelayNow
open PureOriginalInversePhysicalNow (inverse_physical)
open private sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
open PureIntegerRelayTail (a B)
set_option maxHeartbeats 3000000

/-- An actual inverse odd stretch, supplied by a factored affine equality.
No assumption about the convergence of the new cofactor. -/
theorem contact_from_factor (x y w n m : ℕ) (hw : 0<w)
    (shape : x+2=2^(n+1)*w) (target : 3^n*w=2^m*y+1) :
    shortcutStep^[n+1+m] x=y := by
  have eq : x=2*(w*2^n-1) := by
    have pos : 0<w*2^n := Nat.mul_pos hw (Nat.two_pow_pos n)
    rw [pow_succ,show (2:ℕ)^n*2*w=2*(w*2^n) by ring] at shape
    omega
  have one : shortcutStep^[1] x=M w n := by
    rw [eq]
    unfold M
    simpa only [pow_one] using shortcutIterate_two_pow_mul 1 (w*2^n-1)
  have oddRun : shortcutStep^[n] (M w n)=2^m*y := by
    rw [tower w n hw]
    have t : w*3^n=2^m*y+1 := by simpa only [mul_comm] using target
    omega
  have halves := shortcutIterate_two_pow_mul m y
  rw [show n+1+m=m+(n+1) by omega,iterate_add_apply,iterate_add_apply,one,oddRun]
  exact halves

/-- Cleared integer identity sufficient for the actual inverse word E O^n E^m. -/
theorem contact (y c h n m : ℕ) (hc : 0<c)
    (shape : 3^n*(c*3^h+1)=2^(n+1)*(2^m*y+1)) :
    shortcutStep^[n+1+m] (c*3^h-1)=y := by
  have cp : Nat.Coprime (2^(n+1)) (3^n) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have dv : (2:ℕ)^(n+1) ∣ 3^n*(c*3^h+1) := ⟨2^m*y+1,shape⟩
  obtain ⟨w,hw⟩ := cp.dvd_of_dvd_mul_left dv
  have cpos : 0<c*3^h := Nat.mul_pos hc (by positivity)
  have wp : 0<w := by
    by_contra! hz
    have wz : w=0 := by omega
    rw [wz,mul_zero] at hw
    omega
  have t : 3^n*w=2^m*y+1 := by
    have e : (2:ℕ)^(n+1)*(3^n*w)=2^(n+1)*(2^m*y+1) := calc
      _ = 3^n*(2^(n+1)*w) := by ring
      _ = 3^n*(c*3^h+1) := by rw [←hw]
      _ = _ := shape
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
  exact contact_from_factor _ y w n m wp (by omega) t

/-- Exact integer version of (3/2)^(2s)>=2^s, with all surplus
height retained. -/
theorem ratio (H s : ℕ) (hs : 2*s≤H) :
    (2:ℕ)^(H+s)≤3^H := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs
  rw [hr,show 2*s+r+s=3*s+r by omega,pow_add (2:ℕ) (3*s) r,
    pow_add (3:ℕ) (2*s) r,pow_mul (2:ℕ) 3 s,pow_mul (3:ℕ) 2 s]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2:ℕ)^3≤3^2) _)
    (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) _)

/-- Fixed height h, arbitrary odd stretch n: leading W1 budget. -/
theorem budget (t c h n m d L : ℕ) (hL : L≤16)
    (hs : 2*(m+d+18)≤h+n)
    (lead : c*3^(h+n)≤(L*2^(n+1+m))*2^a t) :
    2^d*(8192*(c*2^h))≤2^a t := by
  have rt := ratio (h+n) (m+d+18) hs
  have r0 : (2^d*8192*2^h)*(L*2^(n+1+m))≤3^(h+n) := calc
    _ ≤ (2^d*8192*2^h)*(16*2^(n+1+m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
    _ = 2^((h+n)+(m+d+18)) := by
      rw [show (8192:ℕ)=2^13 by decide,show (16:ℕ)=2^4 by decide]
      simp only [←pow_add]
      congr 1 <;> omega
    _ ≤ _ := rt
  have hle : (2^d*(8192*(c*2^h)))*3^(h+n)≤2^a t*3^(h+n) := calc
    _ = (2^d*8192*2^h)*(c*3^(h+n)) := by ring
    _ ≤ (2^d*8192*2^h)*((L*2^(n+1+m))*2^a t) :=
      Nat.mul_le_mul_left _ lead
    _ = ((2^d*8192*2^h)*(L*2^(n+1+m)))*2^a t := by ring
    _ ≤ 3^(h+n)*2^a t := Nat.mul_le_mul_right _ r0
    _ = _ := by ring
  by_contra! bad
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right bad (by positivity))) hle

/-- The fixed-height actual original-clock-zero purchase, with an odd
stretch before the final m halvings. -/
theorem odd_physical (t y c h n m d L : ℕ)
    (hc : 0<c) (hh : 117≤h) (ph : h%6=0) (hu : c%9=1)
    (hd : 2≤d) (hL : L≤16) (hs : 2*(m+d+18)≤h+n)
    (shape : 3^n*(c*3^h+1)=2^(n+1)*(2^m*y+1))
    (lead : c*3^(h+n)≤(L*2^(n+1+m))*2^a t) :
    0<C c 0 h ∧ C c 0 h%9=1 ∧ W (C c 0 h)=81000*C c 0 h ∧
    2^d*C c 0 h<B t ∧ shortcutStep^[h+14+n+m] (C c 0 h)=y ∧
    ∀ P : ℕ → Prop, (∀ x,P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith W P (B t) → (P y ↔ P 1) := by
  have cp : 0<c*3^h := Nat.mul_pos hc (by positivity)
  have xshape : 2^0*(c*3^h-1)+1=c*3^h := by simp <;> omega
  have bu := budget t c h n m d L hL hs lead
  obtain ⟨pos,unit,fee,shrink,init,labels⟩ :=
    inverse_physical t (c*3^h-1) 0 h c d hh ph hc hu hd xshape bu
  have rest := contact y c h n m hc shape
  refine ⟨pos,unit,fee,shrink,?_,?_⟩
  · rw [show h+14+n+m=(n+1+m)+(h+13+0) by omega,iterate_add_apply,init,rest]
  · intro P inv below
    exact (sameLabel inv (j:=0) rest).symm.trans (labels P inv below)

/-- Fixed LOW smooth height 27 and phase s=3. This uses one checked
atom and direct absolute cash, with no relay tail or convergence. -/
theorem low27_physical (t y c n m d L : ℕ)
    (hc : 0<c) (hu : c%9=8) (hd : 88≤d) (hL : L≤16)
    (hs : 2*(m+d+18)≤27+n)
    (shape : 3^n*(c*3^27+1)=2^(n+1)*(2^m*y+1))
    (lead : c*3^(27+n)≤(L*2^(n+1+m))*2^a t) :
    0<C c 3 27 ∧ C c 3 27%9=1 ∧ W (C c 3 27)=81000*C c 3 27 ∧
    2^d*C c 3 27<B t ∧ shortcutStep^[41+n+m] (C c 3 27)=y ∧
    ∀ P : ℕ → Prop, (∀ x,P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith W P (B t) → (P y ↔ P 1) := by
  let v := c/9
  have hv : c=8+9*v := by dsimp [v];omega
  have cshape : C c 3 27=8192*(c*2^27)-325 := rfl
  have eq : C c 3 27=gate0 v := by
    rw [cshape,hv]
    unfold gate0
    norm_num <;> omega
  obtain ⟨pos,un,fee,lo,_⟩ := atom0 v
  rw [←eq] at pos un fee lo
  have lo' : shortcutStep^[21] (C c 3 27)=shortcutStep^[8] (M c 27) := by
    simpa only [M,hv,mul_comm (8+9*v) (2^27)] using lo
  have init : shortcutStep^[40] (C c 3 27)=c*3^27-1 := calc
    _ = shortcutStep^[19] (shortcutStep^[21] (C c 3 27)) := by rw [←iterate_add_apply]
    _ = shortcutStep^[19] (shortcutStep^[8] (M c 27)) := congrArg (shortcutStep^[19]) lo'
    _ = shortcutStep^[27] (M c 27) := by rw [←iterate_add_apply]
    _ = _ := tower c 27 hc
  have bu := budget t c 27 n m d L hL hs lead
  have lp : 0<c*2^27 := Nat.mul_pos hc (by positivity)
  have lb : 325≤8192*(c*2^27) := by omega
  have bal : 2^d*C c 3 27+2^d*325=2^d*(8192*(c*2^27)) := by
    rw [cshape,←Nat.mul_add,Nat.sub_add_cancel lb]
  have pp : 0<(2:ℕ)^d := Nat.two_pow_pos d
  have shrink : 2^d*C c 3 27<B t := by unfold B;omega
  have cash : c*2^(27+101)≤2^a t := calc
    _ = 2^88*(8192*(c*2^27)) := by rw [show (8192:ℕ)=2^13 by decide];ring
    _ ≤ 2^d*(8192*(c*2^27)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)
    _ ≤ _ := bu
  have rest := contact y c 27 n m hc shape
  refine ⟨pos,un,fee,shrink,?_,?_⟩
  · rw [show 41+n+m=(n+1+m)+40 by omega,iterate_add_apply,init,rest]
  · intro P inv below
    have lbl := terminal_label inv below c 27 27 hc (by decide) Iff.rfl
      (absolute_cash c 27 t hc cash)
    exact (sameLabel inv (j:=0) rest).symm.trans lbl

#print axioms low27_physical
#print axioms odd_physical
#print axioms contact_from_factor
#print axioms contact
#print axioms ratio
#print axioms budget
end CollatzConjecture.OriginalInverseOddStretchNow
