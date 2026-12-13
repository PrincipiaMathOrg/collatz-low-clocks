import Collatz.Community.Ledger.TriplingCrestDropSelectors

/-! Positive ordinary representatives of the upper physical 214 label. -/
namespace CollatzConjecture.TriplingPhysical214UpperCrestDrop
open TriplingProfile214 (stepN stepN_eq)
open TriplingOneFamilyEvenMergers (iter)
open TriplingCrestDropSelectors (Meets drop)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512

/-- The representative is positive and fits the original one-family tariff at the physical parent. -/
def FundedUpper (P : ℕ → Prop) (k z : ℕ) : Prop :=
  0 < z ∧ 196609*z < 10+144*k ∧ (P (9*(10+144*k)-1) ↔ P z)

private theorem upper_entry {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (9*(10+144*k)-1) ↔ P (4*(17+243*k)-1) := by
  have label (n : ℕ) : P n ↔ P (stepN n) := by simpa only [stepN_eq] using hp n
  have odd : stepN (9*(10+144*k)-1)=134+1944*k := by unfold stepN; split_ifs <;> omega
  have even : stepN (134+1944*k)=4*(17+243*k)-1 := by unfold stepN; split_ifs <;> omega
  exact (odd ▸ label _).trans (even ▸ label _)

private theorem positive_step (n : ℕ) : 0<n ↔ 0<shortcutStep n := by
  rw [←stepN_eq,stepN]; split_ifs <;> omega

/-- Drop any certified number of levels from the upper crest and retain a positive affordable label. -/
theorem funded_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k h d w r i q : ℕ) (hd : 21≤d) (height : d≤h+2) (hw : 0<w) (hr : 0<r)
    (shape : 17+243*k=2^h*w) (phase : 3^(h+2-d)*w=r+2^i*q) (meets : Meets d r i) :
    FundedUpper P k (2^(h+2-d)*w-1) := by
  let s := h+2-d
  have hs : s+d=h+2 := by dsimp [s]; omega
  have four : 2^(s+d)*w=4*(17+243*k) := by rw [hs,pow_add,shape]; ring
  have budget : 2^21*(2^s*w)≤4*(17+243*k) := by
    calc
      2^21*(2^s*w) ≤ 2^d*(2^s*w) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hd)
      _ = 2^(s+d)*w := by rw [pow_add]; ring
      _ = 4*(17+243*k) := four
  have transport {R : ℕ → Prop} (invariant : ∀ n, R n ↔ R (shortcutStep n)) :
      R (4*(17+243*k)-1) ↔ R (2^s*w-1) := by
    simpa only [four] using drop invariant s d w r i q hw hr phase meets
  change 0<2^s*w-1 ∧ 196609*(2^s*w-1)<10+144*k ∧ _
  refine ⟨(transport positive_step).mp (by omega),?_,(upper_entry hp k).trans (transport hp)⟩
  change 2097152*(2^s*w)≤4*(17+243*k) at budget
  clear * - budget
  omega

private def apart : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j+1, a, b => decide (a≠b) && apart j (stepN a) (stepN b)

private theorem apart_sound {i a b : ℕ} (ok : apart i a b=true) :
    ∀ j : ℕ, j < i → iter j a≠iter j b := by
  induction i generalizing a b with
  | zero => omega
  | succ i ih =>
    simp only [apart,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro j before
    cases j with
    | zero => exact ok.1
    | succ j => exact ih ok.2 j (by omega)

/-- The two affine progressions meet at this clock, and their intercepts are distinct at every earlier clock. -/
def First (d r i : ℕ) : Prop :=
  Meets d r i ∧ ∀ j : ℕ, j < i → iter j (3^d*r-1)≠iter j (r-1)

private theorem first {d r i : ℕ} (atClock : Meets d r i)
    (before : apart i (3^d*r-1) (r-1)=true) : First d r i :=
  ⟨atClock,apart_sound before⟩

theorem first8571 : First 21 8571 104 := first (by decide +kernel) (by decide +kernel)

theorem firstPower90 : First 21 (3^90) 264 := first (by decide +kernel) (by decide +kernel)

/-- The 8571 meeting lifts to the whole residue class on every legal physical height. -/
theorem upper8571 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k h w q : ℕ) (height : 19≤h) (hw : 0<w) (shape : 17+243*k=2^h*w)
    (phase : 3^(h-19)*w=8571+2^104*q) : FundedUpper P k (2^(h-19)*w-1) := by
  have e : h+2-21=h-19 := by omega
  simpa only [e] using funded_upper hp k h 21 w 8571 104 q (by decide) (by omega) hw (by decide)
    shape (by simpa only [e] using phase) first8571.1

/-- The pure power meeting lifts to the whole residue class on every legal physical height. -/
theorem upperPower90 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k h w q : ℕ) (height : 19≤h) (hw : 0<w) (shape : 17+243*k=2^h*w)
    (phase : 3^(h-19)*w=3^90+2^264*q) : FundedUpper P k (2^(h-19)*w-1) := by
  have e : h+2-21=h-19 := by omega
  simpa only [e] using funded_upper hp k h 21 w (3^90) 264 q (by decide) (by omega) hw (by decide)
    shape (by simpa only [e] using phase) firstPower90.1

/-- A complete physical progression at exact binary height 96. -/
theorem ray8571 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    FundedUpper P (1176563844404482244556362181151129290846487109821565698270229+2^200*t)
      (2^77*(3608628612822044038244357499512249+243*2^104*t)-1) := by
  let k := 1176563844404482244556362181151129290846487109821565698270229+2^200*t
  let w := 3608628612822044038244357499512249+243*2^104*t
  let q := 974000663401908790785249687524785900026+243*3^77*t
  have shape : 17+243*k=2^96*w := by dsimp [k,w]; ring
  have phase : 3^77*w=8571+2^104*q := by dsimp [w,q]; ring
  exact upper8571 hp k 96 w q (by decide) (by dsimp [w]; positivity) shape phase

/-- A complete physical progression at exact binary height 109. -/
theorem rayPower90 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    FundedUpper P (5938043468544210432984760817561187940821478839708937154578434456417239609178664314045817991458663969996431647765+2^373*t)
      (2^90*(2223208113356470952132562912166807830782783705580298829557585612951932089086771201+243*2^264*t)-1) := by
  let k := 5938043468544210432984760817561187940821478839708937154578434456417239609178664314045817991458663969996431647765+2^373*t
  let w := 2223208113356470952132562912166807830782783705580298829557585612951932089086771201+243*2^264*t
  let q := 654597267606578431941854810960754550503108675+243*3^90*t
  have shape : 17+243*k=2^109*w := by dsimp [k,w]; ring
  have phase : 3^90*w=3^90+2^264*q := by dsimp [w,q]; ring
  exact upperPower90 hp k 109 w q (by decide) (by dsimp [w]; positivity) shape phase

#print axioms funded_upper
#print axioms first8571
#print axioms firstPower90
#print axioms upper8571
#print axioms upperPower90
#print axioms ray8571
#print axioms rayPower90
end CollatzConjecture.TriplingPhysical214UpperCrestDrop
