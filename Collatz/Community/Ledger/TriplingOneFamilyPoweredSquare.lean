import Collatz.Community.Ledger.TriplingPairedCycleMerger

/-! Repeated geometry at the physical diagonal centres -134 and -1207.
The original-parent four-corner glue is TriplingPairedCycleMerger. -/
namespace CollatzConjecture.TriplingOneFamilyPoweredSquare
open TriplingAffineRoute TriplingTowerForkRoute
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def point (y : ℕ) : ℕ := 144*y-134

theorem point_legal {y : ℕ} (positive : 0<y) : 0<point y ∧ point y%9=1 := by
  unfold point;omega

theorem point_as_parent {y : ℕ} (positive : 0<y) : point y=10+144*(y-1) := by
  unfold point;omega

private theorem basic_words :
    follow (fun _ => false) (10,144) (digits "HOHH") = some (2,27) ∧
    follow (fun _ => false) (2023,2048) (digits "OOOHOOOHHHO") = some (2162,2187) ∧
    follow (fun _ => false) (21232457,21233664) (digits "OHOOOHHOHHHOHOHHHH") =
      some (177137,177147) ∧
    follow (fun _ => false) (6,8) (digits "HOO") = some (8,9) := by decide +kernel

private theorem low_stem {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (pos : 0<z) : P (point z) ↔ P (27*z-25) := by
  have h := plain hp _ _ _ basic_words.1 (z-1)
  have first : value (10,144) (z-1)=point z := by simp only [value,point];omega
  have last : value (2,27) (z-1)=27*z-25 := by simp only [value];omega
  simpa only [first,last] using h

private theorem low_cycle {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (pos : 0<z) : P (2048*z-25) ↔ P (2187*z-25) := by
  have h := plain hp _ _ _ basic_words.2.1 (z-1)
  have first : value (2023,2048) (z-1)=2048*z-25 := by simp only [value];omega
  have last : value (2162,2187) (z-1)=2187*z-25 := by simp only [value];omega
  simpa only [first,last] using h

private theorem high_stem {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (pos : 0<z) : P (9*point (16384*z)-1) ↔ P (177147*z-10) := by
  have h := plain hp _ _ _ basic_words.2.2.1 (z-1)
  have first : value (21232457,21233664) (z-1)=9*point (16384*z)-1 := by
    simp only [value,point];omega
  have last : value (177137,177147) (z-1)=177147*z-10 := by simp only [value];omega
  simpa only [first,last] using h

private theorem high_cycle {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (pos : 2≤z) : P (8*z-10) ↔ P (9*z-10) := by
  have h := plain hp _ _ _ basic_words.2.2.2 (z-2)
  have first : value (6,8) (z-2)=8*z-10 := by simp only [value];omega
  have last : value (8,9) (z-2)=9*z-10 := by simp only [value];omega
  simpa only [first,last] using h

/-- Arbitrarily many lower laps; no repeated numeric certificate is needed. -/
theorem low_repeat {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a z : ℕ) (pos : 0<z) : P (2048^a*z-25) ↔ P (2187^a*z-25) := by
  induction a generalizing z with
  | zero => simp
  | succ a ih =>
    have first := low_cycle hp (2048^a*z) (by positivity)
    have first' : P (2048^a*2048*z-25) ↔ P (2048^a*(2187*z)-25) := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using first
    have last := ih (2187*z) (by positivity)
    simpa only [pow_succ,mul_assoc] using first'.trans last

theorem high_repeat {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (b z : ℕ) (pos : 2≤z) : P (8^b*z-10) ↔ P (9^b*z-10) := by
  induction b generalizing z with
  | zero => simp
  | succ b ih =>
    have large : 2≤8^b*z := pos.trans (Nat.le_mul_of_pos_left z (by positivity))
    have first := high_cycle hp (8^b*z) large
    have first' : P (8^b*8*z-10) ↔ P (8^b*(9*z)-10) := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using first
    have last := ih (9*z) (by omega)
    simpa only [pow_succ,mul_assoc] using first'.trans last

theorem low_merge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a z : ℕ) (pos : 0<z) : P (point (2187^a*z)) ↔ P (point (2048^a*z)) := by
  have bridge : P (27*(2048^a*z)-25) ↔ P (27*(2187^a*z)-25) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using low_repeat hp a (27*z) (by positivity)
  exact (low_stem hp _ (by positivity)).trans
    (bridge.symm.trans (low_stem hp _ (by positivity)).symm)

theorem high_merge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (b z : ℕ) (pos : 0<z) :
    P (9*point (16384*(9^b*z))-1) ↔ P (9*point (16384*(8^b*z))-1) := by
  have bridge : P (177147*(8^b*z)-10) ↔ P (177147*(9^b*z)-10) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using high_repeat hp b (177147*z) (by omega)
  exact (high_stem hp _ (by positivity)).trans
    (bridge.symm.trans (high_stem hp _ (by positivity)).symm)

def Y (a b u : ℕ) : ℕ := 16384*2187^a*9^b*u
def A (a b u : ℕ) : ℕ := 16384*2048^a*9^b*u
def M (a b u : ℕ) : ℕ := 16384*2048^a*8^b*u
def B (a b u : ℕ) : ℕ := 16384*2187^a*8^b*u

/-- The lower and upper lap counts are independent. -/
theorem geometry {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a b u : ℕ) (pos : 0<u) :
    (P (point (Y a b u)) ↔ P (point (A a b u))) ∧
    (P (9*point (A a b u)-1) ↔ P (9*point (M a b u)-1)) ∧
    (P (point (M a b u)) ↔ P (point (B a b u))) ∧
    (P (9*point (B a b u)-1) ↔ P (9*point (Y a b u)-1)) := by
  constructor
  · simpa only [Y,A,mul_assoc,mul_left_comm,mul_comm] using
      low_merge hp a (16384*9^b*u) (by positivity)
  constructor
  · simpa only [A,M,mul_assoc,mul_left_comm,mul_comm] using
      high_merge hp b (2048^a*u) (by positivity)
  constructor
  · simpa only [M,B,mul_assoc,mul_left_comm,mul_comm] using
      (low_merge hp a (16384*8^b*u) (by positivity)).symm
  · simpa only [Y,B,mul_assoc,mul_left_comm,mul_comm] using
      (high_merge hp b (2187^a*u) (by positivity)).symm

/-- Reuse the canonical four-corner theorem at one original Below. -/
theorem at_three_original_prices {P : ℕ → Prop} {V : ℕ → ℕ} {parent : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P parent)
    (a b u : ℕ) (pos : 0<u)
    (a_paid : V (point (A a b u)) < V parent)
    (b_paid : V (point (B a b u)) < V parent)
    (m_paid : V (point (M a b u)) < V parent) :
    P (point (Y a b u)) ↔ P (9*point (Y a b u)-1) := by
  have apos : 0<A a b u := by unfold A;positivity
  have bpos : 0<B a b u := by unfold B;positivity
  have mpos : 0<M a b u := by unfold M;positivity
  obtain ⟨ll,ul,lr,ur⟩ := geometry hp a b u pos
  exact TriplingPairedCycleMerger.of_three_original_prices below
    (point_legal apos).1 (point_legal apos).2 a_paid
    (point_legal bpos).1 (point_legal bpos).2 b_paid
    (point_legal mpos).1 (point_legal mpos).2 m_paid ll ul lr ur

#print axioms low_repeat
#print axioms high_repeat
#print axioms low_merge
#print axioms high_merge
#print axioms geometry
#print axioms at_three_original_prices
end CollatzConjecture.TriplingOneFamilyPoweredSquare
