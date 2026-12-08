import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.TriplingClockThirteenDepthTwentyFourOrdinaryTail
open Function
set_option maxHeartbeats 1000000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n h : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem join (k : ℕ) :
    shortcutStep^[46] (236580237213695+633318697598976*k) =
      shortcutStep^[9] (222295132671+595077871104*k) := by
  rw [show 633318697598976=2^46*9 by decide, show 595077871104=2^9*1162261467 by decide,
    Nat.mul_assoc,Nat.mul_assoc,shortcutIterate_add_pow,shortcutIterate_add_pow]
  have a : shortcutStep^[46] 236580237213695=shortcutStep^[9] 222295132671 := by decide +kernel
  have b : shortcutSlope 46 236580237213695*9=shortcutSlope 9 222295132671*1162261467 := by decide +kernel
  rw [a,←Nat.mul_assoc,←Nat.mul_assoc,b]

/-- A purely dyadic condition closes the whole depth-twenty-four signed tail,
with no restriction on the odd cofactor, the ternary residue or the choice of rank. -/
theorem triplingClockThirteenDepthTwentyFourOrdinaryTailAgreement
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {u : ℕ} (deep : 2^22 ∣ 3^19*u+221)
    (below : TriplingAgreementBelowWith W P (2^24*u)) :
    let source := (3^19*u+221)/8192-1
    shortcutStep^[46] (9*(2^24*u)-1)=shortcutStep^[9] source ∧
      0<source ∧ 38*source<2^24*u ∧ (P (2^24*u) ↔ P (9*(2^24*u)-1)) := by
  have m : 3^19*u+221 ≡ 3^19*1566809+221 [MOD 4194304] :=
    (Nat.mod_eq_zero_of_dvd deep).trans (by decide)
  have congr := Nat.ModEq.cancel_left_div_gcd (by decide : 0<4194304)
    (Nat.ModEq.add_right_cancel' 221 m)
  rw [show Nat.gcd 4194304 (3^19)=1 by decide,Nat.div_one] at congr
  change u%4194304=1566809 at congr
  let k := u/4194304
  have eu : u=1566809+4194304*k := by rw [←congr]; exact (Nat.mod_add_div ..).symm
  have euPos : 0<u := by rw [eu]; exact Nat.add_pos_left (by decide) _
  let source := (3^19*u+221)/8192-1
  have es : source=222295132671+595077871104*k := by
    dsimp only [source]; rw [eu]; clear * - k; norm_num1; omega
  have ex : 9*(2^24*u)-1=236580237213695+633318697598976*k := by rw [eu]; clear * - k; norm_num1; omega
  have arr : shortcutStep^[46] (9*(2^24*u)-1)=shortcutStep^[9] source := by rw [es,ex]; exact join k
  have src : 0<source := by rw [es]; exact Nat.add_pos_left (by decide) _
  have budget : 38*source<2^24*u := by rw [es,eu]; clear * - k; norm_num1; omega
  have cap := (extendedTriplingWeight_ge (2^24*u)).trans (hw.1 _)
  have pb := TriplingInitialInterval38.initial_interval hp hw below euPos
    ((Nat.mul_lt_mul_of_pos_right (by decide : 38<2^24) euPos).trans_le cap)
  have ps := TriplingInitialInterval38.initial_interval hp hw below src (budget.trans_le cap)
  have halve := shortcutFork_halvings 24 u
  have lower := label hp (2^24*u) 24
  rw [halve] at lower
  have upper := label hp (9*(2^24*u)-1) 46
  rw [arr] at upper
  exact ⟨arr,src,budget,(lower.trans pb).trans (upper.trans ((label hp source 9).symm.trans ps)).symm⟩

#print axioms triplingClockThirteenDepthTwentyFourOrdinaryTailAgreement
end CollatzConjecture.TriplingClockThirteenDepthTwentyFourOrdinaryTail
