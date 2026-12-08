import Collatz.Community.Ledger.TriplingClockTenTwoForms

/-! The admitted comparison at twice the centered cofactor in the two
clock-ten phases with exponents four and five. All prices refer to the
original parent of the clock-ten comparison. -/
namespace CollatzConjecture.TriplingClockTenEvenReceiver
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

private theorem free {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {q h w : ℕ}
    (fac : q=2^h*w) (odd : Odd w) (phase : (3^h*w)%4=3) (k : ℕ) (one : k%4=1) :
    P (k*q-1) ↔ P (3*(k*q)-1) := by
  have kp : 0<k := by omega
  have wp := odd.pos
  have shift (j : ℕ) (jp : 0<j) : P (j*q-1) ↔ P (j*(3^h*w)-1) := by
    rw [show j*q=2^h*(j*w) by rw [fac];ring,show j*(3^h*w)=3^h*(j*w) by ring]
    exact labels hp (adaptive_odd_shift h (j*w) (Nat.mul_pos jp wp))
  have f : (k*(3^h*w))%4=3 := by rw [Nat.mul_mod,one,phase]
  have edge := adaptive_free_phase hp f
  simpa only [Nat.mul_assoc] using (shift k kp).trans (edge.trans (by
    simpa only [Nat.mul_assoc] using (shift (3*k) (by positivity)).symm))

private theorem easy {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {q h w : ℕ}
    (fac : q=2^h*w) (odd : Odd w) (off : (3^h*w)%4≠3) : P (3*q-1) ↔ P (9*q-1) := by
  have ow : Odd (3^h*w) := ((by decide : Odd (3:ℕ)).pow).mul odd
  have f : (3^h*(3*w))%4=3 := by
    rw [show 3^h*(3*w)=3*(3^h*w) by ring]
    have := Nat.odd_iff.mp ow
    omega
  have fact : 3*q=2^h*(3*w) := by rw [fac];ring
  have t := free hp fact ((by decide : Odd (3:ℕ)).mul odd) f 1 (by decide)
  simpa only [one_mul,show 9*q=3*(3*q) by ring] using t

private theorem low_high {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {q h w : ℕ}
    (fac : q=2^h*w) (odd : Odd w) (phase : (3^h*w)%4=3) :
    (P (3*q-1) ↔ P (q-1)) ∧ (P (9*q-1) ↔ P (18*q-1)) := by
  have lower := (free hp fac odd phase 1 (by decide)).symm
  have upper := free hp fac odd phase 9 (by decide)
  have pos := Nat.mul_pos (Nat.two_pow_pos h) odd.pos
  have hit : shortcutStep (18*q-1)=3*(9*q)-1 := by
    have o : Odd (18*q-1) := by rw [Nat.odd_iff];omega
    simp only [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
    omega
  exact ⟨by simpa only [one_mul] using lower,upper.trans (hit ▸ (hp (18*q-1)).symm)⟩

/-- On the hard sign the original defect is exactly the defect of the gate
at twice the cofactor whenever the adjacent lower labels agree. -/
theorem hard_gate_iff {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {q h w : ℕ}
    (fac : q=2^h*w) (odd : Odd w) (phase : (3^h*w)%4=3) (paid : P (q-1) ↔ P q) :
    (P (3*q-1) ↔ P (9*q-1)) ↔ (P (2*q) ↔ P (9*(2*q)-1)) := by
  obtain ⟨lower,upper⟩ := low_high hp fac odd phase
  have halve : P (2*q) ↔ P q := labels hp (shortcutFork_halvings 1 q)
  exact iff_congr (lower.trans (paid.trans halve.symm)) (by simpa only [show 9*(2*q)=18*q by ring] using upper)

/-- The remaining target need only be funded at an odd part on the hard sign. -/
theorem of_hard_target {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {q : ℕ}
    (qp : 0<q) (lo : P (q-1) ↔ P 1)
    (hi : ∀ h w, q=2^h*w → Odd w → (3^h*w)%4=3 → (P (9*q-1) ↔ P 1)) :
    P (3*q-1) ↔ P (9*q-1) := by
  obtain ⟨h,w,fac,odd⟩ := adaptive_exists_odd_part q qp
  by_cases phase : (3^h*w)%4=3
  · exact (low_high hp fac odd phase).1.trans (lo.trans (hi h w fac odd phase).symm)
  exact easy hp fac odd phase

/-- A strictly affordable admitted gate at twice the cofactor suffices on
either sign. The payment is made from the original induction hypothesis. -/
theorem of_gate {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n)) {q B : ℕ}
    (tr : q%27=5) (qPaid : P q ↔ P 1) (lo : P (q-1) ↔ P 1) (price : V (2*q)<V B)
    (below : TriplingAgreementBelowWith V P B) : P (3*q-1) ↔ P (9*q-1) := by
  have pos : 0<q := by omega
  obtain ⟨h,w,fac,odd⟩ := adaptive_exists_odd_part q pos
  by_cases phase : (3^h*w)%4=3
  · apply (hard_gate_iff hp fac odd phase (lo.trans qPaid.symm)).mpr
    exact below (2*q) (by positivity) (by omega) price
  exact easy hp fac odd phase

/-- The physical prefix fixes the ternary class and funds the three integers
around the centered cofactor at the original clock-ten parent. -/
theorem physical_inputs {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (region : D=4 ∨ D=5) (ph : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2^d*u)) :
    let q := (v+1)/3
    q%27=5 ∧ Even q ∧ v=3*q-1 ∧ 38*(q+1)<2^d*u ∧
      (P (q-1) ↔ P 1) ∧ (P q ↔ P 1) ∧ (P (q+1) ↔ P 1) := by
  dsimp only
  let q := (v+1)/3
  have ov := Nat.odd_iff.mp odd
  have tr : v%81=14 := by
    rcases region with rfl|rfl
    · change 81*u=1+1024*v at shape;clear * -shape;omega
    · change 243*u=1+1024*v at shape;clear * -shape;omega
  have form : v=3*q-1 := by dsimp [q];omega
  have qres : q%27=5 := by dsimp [q];omega
  have ev : Even q := by rw [Nat.even_iff];dsimp [q];omega
  have fee : 38*(q+1)<2^d*u := by
    rcases region with rfl|rfl
    · change 81*u=1+1024*v at shape
      rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> norm_num <;> clear * -shape form qres <;> omega
    · change 243*u=1+1024*v at shape
      rcases (show d=2 ∨ d=3 by omega) with rfl|rfl <;> norm_num <;> clear * -shape form qres <;> omega
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockElevenPriceBank.bounds hb _).1)
  have pay (z : ℕ) (p : 0<z) (sm : 38*z<2^d*u) :=
    TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below p (sm.trans_le raw)
  exact ⟨qres,ev,form,fee,pay (q-1) (by omega) (by omega),pay q (by omega) (by omega),pay (q+1) (by omega) fee⟩

/-- In both physical exponents the hard sign leaves exactly one upper label
at the current parent. The opposite sign has an ordinary merger. -/
theorem physical_iff {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1) (region : D=4 ∨ D=5)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2^d*u)) :
    let q := (v+1)/3
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔
      (∀ h w, q=2^h*w → Odd w → (3^h*w)%4=3 → (P (9*q-1) ↔ P 1)) := by
  let q := (v+1)/3
  obtain ⟨qr,_,form,_,lower,_,_⟩ := physical_inputs hp hb odd region ph shape below
  change v=3*q-1 at form
  change P (q-1) ↔ P 1 at lower
  have endstep : shortcutStep (2*v+1)=9*q-1 := by
    have od : Odd (2*v+1) := ⟨v,rfl⟩
    simp only [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr od)]
    change q%27=5 at qr;omega
  have pair : (P v ↔ P (2*v+1)) ↔ (P (3*q-1) ↔ P (9*q-1)) :=
    iff_congr (form ▸ Iff.rfl) (endstep ▸ hp (2*v+1))
  have orig := TriplingClockTenTwoForms.clock_ten_iff hp hb odd adm ph shape below
  constructor
  · intro parent h w fac ow phase
    have unt := pair.mp ((orig.mp parent).2 region)
    exact unt.symm.trans ((low_high hp fac ow phase).1.trans lower)
  · intro need
    apply orig.mpr
    exact ⟨fun h => by omega,fun _ => pair.mpr (of_hard_target hp (by change q%27=5 at qr;omega) lower need)⟩

#print axioms hard_gate_iff
#print axioms of_hard_target
#print axioms of_gate
#print axioms physical_inputs
#print axioms physical_iff
end CollatzConjecture.TriplingClockTenEvenReceiver
