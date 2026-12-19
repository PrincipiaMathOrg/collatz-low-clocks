import Collatz.Community.Ledger.OriginalSharedTowerCycleCrossing

/-! # Simultaneous ordinary alignment of three positive-cycle arms

The three affine arms spend respectively 24, 0 and 7 extra clock offsets
before the normalized comparison as encoded by their original entry clocks.
One binary class puts all three normalized endpoints at a common value
after 42 ordinary steps, through paths with 23, 11 and 17 odd steps.
-/
namespace CollatzConjecture.OriginalSharedTowerTripleMeeting

open Function
open OriginalSinglePairReduction (upper)
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 160000

abbrev residue : ℕ := 3853164468975

/-- One binary cylinder synchronizes all three arms by actual ordinary iterates. -/
theorem post {q : ℕ} (phase : q%2^42=residue) :
    T^[42] (1+3^12*q)=T^[42] (1+q) ∧ T^[42] (1+q)=T^[42] (2+3^6*q) := by
  let t:=q/(2^42)
  have h : q=residue+2^42*t := (Nat.mod_add_div q (2^42)).symm.trans (congrArg (fun r=>r+2^42*t) phase)
  have affine (a c : ℕ) : a+c*q=(a+c*residue)+(2^42*c)*t := by rw [h];ring
  have one : 1+q=(1+residue)+(2^42*1)*t := by simpa only [one_mul] using affine 1 1
  let z:=82479607877+94143178827*t
  have A : T^[42] (1+q)=z := (congrArg (T^[42]) one).trans
    (lift_at (n:=42) (a:=1+residue) (u:=1) (step:=2^42*1) (base:=82479607877) (slope:=94143178827)
      rfl (by decide +kernel) (by decide +kernel) t)
  have B : T^[42] (1+3^12*q)=z := (congrArg (T^[42]) (affine 1 (3^12))).trans
    (lift_at (n:=42) (a:=1+3^12*residue) (u:=3^12) (step:=2^42*3^12)
      (base:=82479607877) (slope:=94143178827) rfl (by decide +kernel) (by decide +kernel) t)
  have D : T^[42] (2+3^6*q)=z := (congrArg (T^[42]) (affine 2 (3^6))).trans
    (lift_at (n:=42) (a:=2+3^6*residue) (u:=3^6) (step:=2^42*3^6)
      (base:=82479607877) (slope:=94143178827) rfl (by decide +kernel) (by decide +kernel) t)
  exact ⟨B.trans A.symm,A.trans D.symm⟩

private theorem order (a b c x : ℕ) :
    T^[a+(b+c)] x=T^[a] (T^[b] (T^[c] x)) :=
  (iterate_add_apply T a (b+c) x).trans (congrArg (T^[a]) (iterate_add_apply T b c x))

private theorem final_odd (q : ℕ) : T (1+486*q)=2+3^6*q := by
  have odd : ¬Even (1+486*q) := by rw [Nat.even_iff];omega
  rw [shortcutStep,ite_eq_right odd];norm_num1;omega

/-- The original lower and the two requested upper endpoints all coincide
at the displayed clocks. -/
theorem positive {B C D k w : ℕ} (phase : (3^k*w)%2^42=residue)
    (low : T^[14] B=1+2^24*(4^k*w)) (middle : T^[112] (upper C)=1+4^k*w)
    (last : T^[103] (upper D)=1+9*2^7*(4^k*w)) :
    T^[2*k+80] B=T^[2*k+154] (upper C) ∧ T^[2*k+154] (upper C)=T^[2*k+152] (upper D) := by
  let q:=3^k*w
  have a : T^[2*(k+12)] (T^[14] B)=1+3^12*q := by
    rw [low,show 2^24*(4^k*w)=4^(k+12)*w by rw [pow_add];ring,
      OriginalCycleCenterDescent.laps,pow_add];dsimp only [q];ring
  have b : T^[2*k] (T^[112] (upper C))=1+q := by rw [middle,OriginalCycleCenterDescent.laps]
  have d : T^[2*(k+3)] (T^[103] (upper D))=1+486*q := by
    rw [last,show 9*2^7*(4^k*w)=4^(k+3)*(18*w) by rw [pow_add];ring,
      OriginalCycleCenterDescent.laps,pow_add];dsimp only [q];ring
  have AB:=post phase
  have leftClock : 2*k+80=42+(2*(k+12)+14) := by ring
  have midClock : 2*k+154=42+(2*k+112) := by ring
  have rightClock : 2*k+152=42+(1+(2*(k+3)+103)) := by ring
  have l:=((congrArg (fun n : ℕ=>T^[n] B) leftClock).trans (order 42 (2*(k+12)) 14 B)).trans
    (congrArg (T^[42]) a)
  have mid:=((congrArg (fun n : ℕ=>T^[n] (upper C)) midClock).trans (order 42 (2*k) 112 (upper C))).trans
    (congrArg (T^[42]) b)
  have inner : T^[2*(k+3)+103] (upper D)=1+486*q :=
    (iterate_add_apply T (2*(k+3)) 103 (upper D)).trans d
  have single : T^[1] (T^[2*(k+3)+103] (upper D))=2+3^6*q :=
    ((congrFun (iterate_one T) _).trans (congrArg T inner)).trans (final_odd q)
  have right:=((congrArg (fun n : ℕ=>T^[n] (upper D)) rightClock).trans
    (order 42 1 (2*(k+3)+103) (upper D))).trans (congrArg (T^[42]) single)
  exact ⟨l.trans (AB.1.trans mid.symm),mid.trans (AB.2.trans right.symm)⟩

#print axioms post
#print axioms positive
end CollatzConjecture.OriginalSharedTowerTripleMeeting
