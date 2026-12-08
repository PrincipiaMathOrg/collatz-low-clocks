import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingShallowAdaptive
import Collatz.Ledger.ShortcutForkFirstContact

/-!
# A common residual comparison for tied widths five and seven

Write the original parent as `B = 3 + 32*a`. Width five has odd `a`, and
width seven has `a = 4*t` with odd `t`. Five shortcut steps send the two
arms to `C = 1 + 9*a` and `9*C - 1`. The rank in this file is the original
shallow-adaptive rank at `B`.
-/

namespace CollatzConjecture.TriplingTiedFiveSevenLink
open Function
private noncomputable abbrev W : ℕ → ℕ := shallowAdaptiveTriplingWeight

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m x y : ℕ} (e : shortcutStep^[m] x=y) : P x ↔ P y := by
  subst y
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply]; exact (hp x).trans ih

/-- The direct comparison at `C` costs at least the parent rank, as does the
free-phase comparison at `(3*C+1)/4` whenever that phase applies. -/
def blocked (B C : ℕ) : Prop :=
  shallowAdaptiveTriplingWeight B ≤ shallowAdaptiveTriplingWeight C ∧
    (TriplingFreePhaseBase C →
      shallowAdaptiveTriplingWeight B ≤ shallowAdaptiveTriplingWeight ((3*C+1)/4))

private theorem rank (B : ℕ) : B ≤ W B :=
  (extendedTriplingWeight_ge B).trans (shallowAdaptiveTriplingWeight_compatible.1 B)

private theorem lightEven {c : ℕ} (even : c%2=0) (not8 : ¬8∣c)
    (tern : c%81=46 ∨ c%81=55) : W c ≤ c := by
  have avoid {M r d : ℕ} (div : d∣M) (diff : c%d ≠ r%d) : c%M≠r := by
    intro e
    exact diff ((Nat.mod_mod_of_dvd c div).symm.trans (congrArg (·%d) e))
  have b8 : c%8≠0 := by clear * -not8; omega
  have raw : extendedTriplingWeight c=c := by
    simp only [extendedTriplingWeight,
      ite_eq_right (avoid (M:=8192) (r:=2031) (d:=2) (by decide) (by rw [even];decide)),
      ite_eq_right (avoid (M:=16) (r:=1) (d:=2) (by decide) (by rw [even];decide)),
      ite_eq_right (avoid (M:=4782969) (r:=1) (d:=81) (by decide) (by clear * -tern; omega)),
      ite_eq_right (avoid (M:=4782969) (r:=4782952) (d:=81) (by decide) (by clear * -tern; omega)),
      ite_eq_right (avoid (M:=1099511627776) (r:=1099511627759) (d:=2) (by decide) (by rw [even];decide)),
      ite_eq_right (avoid (M:=1099511627776) (r:=1099511627768) (d:=8) (by decide) b8),
      ite_eq_right (avoid (M:=1099511627776) (r:=1099511627775) (d:=2) (by decide) (by rw [even];decide)),
      ite_eq_right (avoid (M:=1099511627776) (r:=0) (d:=8) (by decide) b8),one_mul]
  exact shallowAdaptiveTriplingWeight_compatible.2.2 c raw (.inl (by clear * -even;omega))
    (avoid (d:=2) (by decide) (by rw [even];decide))

private theorem lightSeven {c : ℕ} (bin : c%8=5) (tern : c%81=46)
    (short : ¬274877906944∣3*c+1) (notFree : ¬TriplingFreePhaseBase c) : W c=c := by
  have raw : extendedTriplingWeight c=c := by unfold extendedTriplingWeight; split_ifs <;> omega
  simp only [W,shallowAdaptiveTriplingWeight,deepAdaptiveTriplingWeight,adaptiveTriplingWeight,
    ite_eq_right (show c%16≠9 by omega),ite_eq_right short,
    ite_eq_right (show ¬(TriplingFreePhaseBase c ∨ c%262144=194543) by
      rintro (h|h); exact notFree h; omega),raw]

private theorem donor {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B z : ℕ} (eight : 8∣z) (tern : z%3=1) (fee : 19*z ≤ 6*B)
    (below : TriplingAgreementBelowWith W P B) : P z ↔ P 1 := by
  let n:=1+2*(z/24)
  have form : z=8*(z/8) := by omega
  have e : shortcutStep n=z/8 := by
    have odd : ¬Even n := by rw [Nat.even_iff]; dsimp [n]; omega
    rw [shortcutStep,ite_eq_right odd]; dsimp [n]; omega
  have hal : shortcutStep^[3] z=z/8 := by
    nth_rw 1 [form]
    exact shortcutFork_halvings 3 _
  have E := (label hp hal).trans (label hp (m:=1) e).symm
  have cost : 38*n<B := by dsimp [n]; omega
  exact E.trans (TriplingInitialInterval38.initial_interval hp shallowAdaptiveTriplingWeight_compatible
    below (by dsimp [n]; omega) (cost.trans_le (rank B)))

set_option maxHeartbeats 1400000 in
/-- On the blocked family the lower arm reaches the label of one. At width five
put `z = 1+9*a`, and at width seven put `z = 1+27*t`. In both cases `8 ∣ z`
and the odd predecessor of `z/8` costs less than the original budget. -/
theorem paid_left_of_blocked {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a : ℕ) (physical : Odd a ∨ ∃ t, a = 4*t ∧ Odd t) (adm : (3+32*a) % 9 = 1)
    (block : blocked (3+32*a) (1+9*a))
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+32*a)) : P (1+9*a) ↔ P 1 := by
  obtain ⟨payC,payK⟩ := block
  have rawB := rank (3+32*a)
  rcases physical with ⟨j,hj⟩ | ⟨t,rfl,j,hj⟩
  · have eight : 8∣1+9*a := by
      by_contra no
      have fl := lightEven (c:=1+9*a) (by clear * -hj; omega) no (.inl (by clear * -adm; omega))
      exact (not_lt_of_ge payC) (fl.trans_lt ((show 1+9*a<3+32*a by omega).trans_le rawB))
    apply donor hp eight (by clear * -a; omega) _ below
    clear * -hj; omega
  · let K:=1+27*t
    let C:=1+9*(4*t)
    have E : 3*C+1=4*K := by dsimp [C,K]; ring
    have eight : 8∣K := by
      by_contra no
      by_cases phase : TriplingFreePhaseBase C
      · have fee := payK phase
        change W (3+32*(4*t)) ≤ W ((3*C+1)/4) at fee
        rw [E,Nat.mul_div_right _ (by decide)] at fee
        have fl := lightEven (c:=K) (by dsimp [K]; clear * -hj; omega) no
          (.inr (by dsimp [K]; clear * -adm; omega))
        exact (not_lt_of_ge fee) (fl.trans_lt ((show K<3+32*(4*t) by dsimp [K]; omega).trans_le rawB))
      · have sh : ¬274877906944∣3*C+1 := by rw [E]; clear * -no; omega
        have fl := lightSeven (c:=C) (by dsimp [C]; clear * -hj; omega)
          (by dsimp [C]; clear * -adm; omega) sh phase
        change W (3+32*(4*t)) ≤ W C at payC
        rw [fl] at payC
        exact (not_lt_of_ge payC) ((show C<3+32*(4*t) by dsimp [C]; omega).trans_le rawB)
    have visit : shortcutStep^[2] C=K := by
      rw [show C=1+2^2*(9*t) by dsimp [C];ring,shortcutIterate_add_pow,
        show shortcutStep^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide]
      dsimp [K]; ring
    exact (label hp visit).trans (donor hp eight (by dsimp [K];clear * -t;omega)
      (by dsimp [K];clear * -hj;omega) below)

set_option maxHeartbeats 1800000 in
/-- The original comparison is equivalent to paying the upper arm on the
blocked family at the same parent. -/
theorem common_link {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a : ℕ) (physical : Odd a ∨ ∃ t, a = 4*t ∧ Odd t) (adm : (3+32*a) % 9 = 1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+32*a)) :
    let B:=3+32*a
    let X:=2+9*a
    (P B ↔ P (9*B-1)) ↔ (blocked B (X-1) → (P (9*X-10) ↔ P 1)) := by
  let B:=3+32*a
  let C:=1+9*a
  change (P B ↔ P (9*B-1)) ↔ (blocked B (2+9*a-1) → (P (9*(2+9*a)-10) ↔ P 1))
  rw [show 2+9*a-1=C by dsimp [C];omega,show 9*(2+9*a)-10=9*C-1 by dsimp [C];omega]
  have lo : shortcutStep^[5] B=C := by
    rw [show B=3+2^5*a by rfl,shortcutIterate_add_pow,show shortcutStep^[5] 3=1 by decide,
      show shortcutSlope 5 3=9 by decide]
  have up : shortcutStep^[5] (9*B-1)=9*C-1 := by
    rw [show 9*B-1=26+2^5*(9*a) by dsimp [B];omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 26=8 by decide,show shortcutSlope 5 26=9 by decide]
    dsimp [C];omega
  have l:=label hp lo
  have u:=label hp up
  constructor
  · intro eq block
    exact u.symm.trans (eq.symm.trans (l.trans (paid_left_of_blocked hp a physical adm block below)))
  intro goal
  by_cases cfee : W C<W B
  · exact l.trans ((below C (by dsimp [C];omega) (by dsimp [C];omega) cfee).trans u.symm)
  by_cases block : blocked B C
  · exact l.trans ((paid_left_of_blocked hp a physical adm block below).trans ((goal block).symm.trans u.symm))
  by_cases phase : TriplingFreePhaseBase C
  · have kfee : W ((3*C+1)/4)<W B := by
      by_contra! not
      exact block ⟨Nat.le_of_not_gt cfee,fun _ => not⟩
    obtain ⟨g,v,form,ov,q⟩ := phase
    rw [form,Nat.mul_div_right _ (by decide)] at kfee
    have gate := below (2^g*v) (Nat.mul_pos (by positivity) ov.pos)
      (by clear * -form; dsimp [C] at form; omega) kfee
    exact l.trans ((triplingAgreement_of_freePhase hp form ov q gate).trans u.symm)
  exact False.elim (block ⟨Nat.le_of_not_gt cfee,fun yes => (phase yes).elim⟩)

#print axioms paid_left_of_blocked
#print axioms common_link
end CollatzConjecture.TriplingTiedFiveSevenLink
