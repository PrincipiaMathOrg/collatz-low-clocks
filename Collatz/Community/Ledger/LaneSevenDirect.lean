import Collatz.Community.Ledger.MonksWords

namespace CollatzConjecture.LaneSevenDirect
open Function
set_option maxRecDepth 50000
set_option maxHeartbeats 380000
set_option exponentiation.threshold 2000

def caller (A : ℕ) := 4*A+618
def hub (X : ℕ) := 243*X-1430
def helper (t : ℕ) := 36658+82944*t
def port (t : ℕ) := 65170+147456*t
def Window (A : ℕ) := A%2^48=85900076987186


theorem along (x a v j : ℕ) (dvd : 2^j∣a) :
    shortcutStep^[j] (x+a*v)=shortcutStep^[j] x+(shortcutSlope j x*(a/2^j))*v := by
  have form : a*v=2^j*((a/2^j)*v) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
  rw [form,shortcutIterate_add_pow,mul_assoc]

theorem direct {A : ℕ} (win : Window A) :
    shortcutStep^[24] (caller A)=shortcutStep^[22] A ∧
    shortcutStep^[50] (9*caller A-1)=shortcutStep^[48] (9*A-1) := by
  let j:=A/2^48
  have val : A=85900076987186+2^48*j := by
    have e:=Nat.mod_add_div A (2^48);unfold Window at win;rw [win] at e;exact e.symm
  clear win
  have a : caller A=343600307949362+2^50*j := by unfold caller;omega
  have b : 9*caller A-1=3092402771544257+9*2^50*j := by omega
  have c : 9*A-1=773100692884673+9*2^48*j := by omega
  constructor
  · rw [a,val,along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel)]
    rw [show shortcutStep^[24] 343600307949362=shortcutStep^[22] 85900076987186 by decide +kernel, show shortcutSlope 24 343600307949362*(2^50/2^24)=shortcutSlope 22 85900076987186*(2^48/2^22) by decide +kernel]
  rw [b,c,along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel)]
  rw [show shortcutStep^[50] 3092402771544257=shortcutStep^[48] 773100692884673 by decide +kernel, show shortcutSlope 50 3092402771544257*(9*2^50/2^50)=shortcutSlope 48 773100692884673*(9*2^48/2^48) by decide +kernel]

theorem coordinates {t : ℕ} (hit : Window (helper t)) :
    caller (helper t)%9437184=6082354 ∧ 15519538≤caller (helper t) ∧
    caller (helper t)%4194304=839474 ∧ (helper t)%9=1 := by
  let A:=helper t
  let j:=A/2^48
  have val : A=85900076987186+2^48*j := by
    have e:=Nat.mod_add_div A (2^48)
    change A%2^48=_ at hit
    rw [hit] at e;exact e.symm
  have row : caller A=343600307949362+2^50*j := by unfold caller;rw [val];ring
  have nine : caller A ≡ 6082354 [MOD 9] := by
    unfold Nat.ModEq caller A helper;omega
  have bin : caller A ≡ 6082354 [MOD 1048576] := by
    rw [row]
    unfold Nat.ModEq;rw [Nat.add_mod,Nat.mul_mod (2^50)]
    norm_num
  refine ⟨?_,?_,?_,?_⟩
  · exact Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 1048576) |>.mp ⟨nine,bin⟩
  · change 15519538≤caller A;rw [row];omega
  · change caller A%4194304=_
    rw [row,Nat.add_mod,Nat.mul_mod (2^50)];norm_num
  · unfold helper;omega

theorem signed {A X : ℕ} (eq : 3^13*A+25901058463690=2^42*X) (bits : 2^15 ∣ X) :
    Window A ∧ shortcutStep^[42] A=hub X ∧
    shortcutStep^[57] (9*A-1)=shortcutStep^[15] (9*hub X-1) := by
  have mod : A%2^57=116335065458488114 := by
    obtain ⟨v,hv⟩:=bits
    have same : 3^13*A ≡ 3^13*116335065458488114 [MOD 2^57] := by
      apply Nat.ModEq.add_right_cancel' 25901058463690
      rw [eq,hv,←Nat.mul_assoc]
      change (2^57*v)%2^57=_
      rw [Nat.mul_mod_right];rfl
    have co : Nat.Coprime (2^57) (3^13) := by decide +kernel
    exact Nat.ModEq.cancel_left_of_coprime co same
  let j:=A/2^57
  have val : A=116335065458488114+2^57*j := by
    have h:= Nat.mod_add_div A (2^57);rw [mod] at h;exact h.symm
  have vx : X=42172284928+52242776064*j := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:ℕ)^42)
    rw [←eq,val];ring
  clear mod bits eq
  have a : 9*A-1=1047015589126393025+9*2^57*j := by omega
  have b : 9*hub X-1=92230787124665+114254951251968*j := by unfold hub;omega
  refine ⟨by unfold Window;rw [val,Nat.add_mod,Nat.mul_mod (2^57)];norm_num,?_,?_⟩
  · rw [val,along _ _ _ _ (by decide +kernel)]
    rw [show shortcutStep^[42] 116335065458488114=243*42172284928-1430 by decide +kernel,
      show shortcutSlope 42 116335065458488114*(2^57/2^42)=243*52242776064 by decide +kernel]
    unfold hub;omega
  rw [a,b,along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel)]
  rw [show shortcutStep^[57] 1047015589126393025=shortcutStep^[15] 92230787124665 by decide +kernel, show shortcutSlope 57 1047015589126393025*(9*2^57/2^57)=shortcutSlope 15 92230787124665*(114254951251968/2^15) by decide +kernel]

theorem contacts {A X : ℕ} (eq : 3^13*A+25901058463690=2^42*X) (bits : 2^15 ∣ X) :
    shortcutStep^[44] (caller A)=hub X ∧
    shortcutStep^[59] (9*caller A-1)=shortcutStep^[15] (9*hub X-1) := by
  obtain ⟨win,lo,hi⟩:=signed eq bits
  obtain ⟨a,b⟩:=direct win
  constructor
  · rw [show 44=20+24 by decide,iterate_add_apply,a,←iterate_add_apply];exact lo
  rw [show 59=9+50 by decide,iterate_add_apply,b,←iterate_add_apply];exact hi

#print axioms coordinates
#print axioms direct
#print axioms signed
#print axioms contacts
end CollatzConjecture.LaneSevenDirect
