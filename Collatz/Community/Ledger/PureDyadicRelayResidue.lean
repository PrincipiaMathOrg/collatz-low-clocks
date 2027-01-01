import Collatz.Community.Ledger.PureDyadicRelayPacked

namespace CollatzConjecture.PureDyadicRelayResidue
open Function TriplingNineStackedThree PureDyadicRelayPacked
open private slopeShift from Collatz.Community.Ledger.PureDyadicRelayPacked

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

def residue (r e c : ℕ) : ℕ :=
  (Nat.powMod 3 e (2^r) + 2^r - c) % 2^r

private theorem residue_eq (r e c : ℕ) (hd : c≤2^r) (he : c≤3^e) :
    residue r e c = (3^e-c)%2^r := by
  let d : ℕ := 2^r
  let m : ℕ := Nat.powMod 3 e d
  have initial : Nat.ModEq d (residue r e c) (m+d-c) := by
    change ((m+d-c)%d)%d=(m+d-c)%d
    rw [Nat.mod_mod]
  have shifted := initial.add_right c
  change Nat.ModEq d (residue r e c + c) ((m+d-c)+c) at shifted
  have hd' : c ≤ d := hd
  have hsub : c ≤ m + d := by omega
  rw [Nat.sub_add_cancel hsub] at shifted
  have phase : Nat.ModEq d (m+d) (3^e) := by
    change (m+d)%d=(3^e)%d
    rw [Nat.add_mod]
    simp only [Nat.mod_self, Nat.add_zero, Nat.mod_mod, m, Nat.powMod_def]
  have target : Nat.ModEq d (residue r e c + c) ((3^e-c)+c) := by
    rw [Nat.sub_add_cancel he]
    exact shifted.trans phase
  have same := Nat.ModEq.add_right_cancel' c target
  change (residue r e c)%d=(3^e-c)%d at same
  change (((m+d-c)%d)%d)=(3^e-c)%d at same
  rw [Nat.mod_mod] at same
  exact same

private theorem shape (r e c : ℕ) (hd : c≤2^r) (he : c≤3^e) :
    let y := residue r e c
    let W := evaluate r y
    W.2=shortcutSlope r (3^e-c) ∧
      2^r*(shortcutStep^[r] (3^e-c))+W.2*(y+c) =
        2^r*W.1+W.2*3^e := by
  let x : ℕ := 3^e-c
  let d : ℕ := 2^r
  let y := residue r e c
  let q := x/d
  have div : y+d*q=x := by
    change residue r e c+d*q=x
    rw [residue_eq r e c hd he]
    exact Nat.mod_add_div x d
  have step : shortcutStep^[r] x=shortcutStep^[r] y+shortcutSlope r y*q := by
    rw [←div, shortcutIterate_add_pow]
  have coefficient : shortcutSlope r y=shortcutSlope r x := by
    rw [←div, slopeShift]
  have power : (3:ℕ)^e=y+d*q+c := by
    rw [div]
    exact (Nat.sub_add_cancel he).symm
  change (evaluate r y).2=shortcutSlope r x ∧
    d*(shortcutStep^[r] x)+(evaluate r y).2*(y+c) =
      d*(evaluate r y).1+(evaluate r y).2*3^e
  rw [evaluate_eq]
  refine ⟨coefficient,?_⟩
  change d*(shortcutStep^[r] x)+shortcutSlope r y*(y+c) =
    d*(shortcutStep^[r] y)+shortcutSlope r y*3^e
  rw [step, power]
  ring

def Check (r e g c : ℕ) : Prop :=
  let a := residue r e c
  let b := residue r (e+g) c
  let L := evaluate r a
  let H := evaluate r b
  L.2=H.2*3^g ∧
    2^r*L.1+H.2*(b+c)=2^r*H.1+L.2*(a+c)

instance (r e g c : ℕ) : Decidable (Check r e g c) := by
  unfold Check
  infer_instance

theorem certify (r e g c : ℕ) (hd : c≤2^r) (he : c≤3^e)
    (checked : Check r e g c) :
    shortcutStep^[r] (3^e-c)=shortcutStep^[r] (3^(e+g)-c) ∧
      shortcutSlope r (3^e-c)*3^e=shortcutSlope r (3^(e+g)-c)*3^(e+g) := by
  have large : c≤(3:ℕ)^(e+g) := he.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  let a := residue r e c
  let b := residue r (e+g) c
  let L := evaluate r a
  let H := evaluate r b
  change L.2=H.2*3^g ∧
    2^r*L.1+H.2*(b+c)=2^r*H.1+L.2*(a+c) at checked
  obtain ⟨scale,offset⟩ := checked
  obtain ⟨ls,lv⟩ := shape r e c hd he
  obtain ⟨hs,hv⟩ := shape r (e+g) c hd large
  change L.2=shortcutSlope r (3^e-c) at ls
  change H.2=shortcutSlope r (3^(e+g)-c) at hs
  change 2^r*(shortcutStep^[r] (3^e-c))+L.2*(a+c)=2^r*L.1+L.2*3^e at lv
  change 2^r*(shortcutStep^[r] (3^(e+g)-c))+H.2*(b+c)=2^r*H.1+H.2*3^(e+g) at hv
  have lead : L.2*3^e=H.2*3^(e+g) := by
    rw [scale, pow_add]
    ac_rfl
  refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) ?_,?_⟩
  · rw [lead] at lv
    omega
  · rw [←ls,←hs]
    exact lead

#print axioms certify
end CollatzConjecture.PureDyadicRelayResidue
