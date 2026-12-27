import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval

namespace CollatzConjecture.Row314IndependentStops
open Row314MiddleFootprints (weight Remaining)
open Row314TariffBottom (parent)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

def Stop (W : ℕ → ℕ) (b a : ℕ) : Prop :=
  ∃ j : ℕ, 0 < shortcutStep^[j] a ∧
    ∀ c : ℕ, 0 < c → c % 9 = 1 → c ≤ 38 * shortcutStep^[j] a → W c < W b

theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W b a} (below : TriplingAgreementBelowWith W P b) (s : Stop W b a) : P a ↔ P 1 := by
  obtain ⟨j,pos,cost⟩ := s
  have run (k : ℕ) : P a ↔ P (shortcutStep^[k] a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  apply (run j).trans
  refine TriplingChargedClassRank.interval_of TriplingJoint224225SevenInterval.checked inv
    (V := fun c => c) (fun _ _ _ => le_rfl) (B := 38 * shortcutStep^[j] a + 1) ?_ pos (Nat.lt_succ_self _)
  intro c cp cr lt
  exact below c cp cr (cost c cp cr (Nat.le_of_lt_succ lt))

def score : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, a => (if Even a then 16 else 49) * score n (shortcutStep a)

/-- Unless an affordable stop already occurred, the parity product bounds the orbit. -/
theorem product_bound {W : ℕ → ℕ} {b : ℕ}
    (base : ∀ c, 0<c → c%9=1 → c ≤ 570 → W c < W b)
    (n a : ℕ) (pos : 0<a) (miss : ¬Stop W b a) :
    0 < shortcutStep^[n] a ∧ 32^n * shortcutStep^[n] a ≤ score n a * a := by
  induction n generalizing a with
  | zero => simpa [score] using pos
  | succ n ih =>
    have large : 16 ≤ a := by
      by_contra h
      exact miss ⟨0,pos,fun c p r le => base c p r (by simp only [Function.iterate_zero_apply] at le; omega)⟩
    have step : 0 < shortcutStep a ∧
        32 * shortcutStep a ≤ (if Even a then 16 else 49) * a := by
      unfold shortcutStep
      by_cases e : Even a
      · simp only [if_pos e]; omega
      · simp only [if_neg e]; omega
    have tail : ¬Stop W b (shortcutStep a) := by
      rintro ⟨j,p,f⟩
      apply miss
      refine ⟨j+1,?_,?_⟩ <;> rw [Function.iterate_succ_apply] <;> assumption
    obtain ⟨p,h⟩ := ih _ step.1 tail
    simp only [Function.iterate_succ_apply,score]
    refine ⟨p,?_⟩
    calc
      _ = 32 * (32^n * shortcutStep^[n] (shortcutStep a)) := by ring
      _ ≤ 32 * (score n (shortcutStep a) * shortcutStep a) := Nat.mul_le_mul_left _ h
      _ = score n (shortcutStep a) * (32 * shortcutStep a) := by ring
      _ ≤ score n (shortcutStep a) * ((if Even a then 16 else 49) * a) :=
        Nat.mul_le_mul_left _ step.2
      _ = _ := by ring

theorem score_stop {W : ℕ → ℕ} {b a M n : ℕ}
    (pos : 0<a) (size : a ≤ 9*b) (floor : b ≤ W b)
    (cap : ∀ c, 0<c → c%9=1 → W c ≤ M*c)
    (big : 570*M < b) (save : 342*M*score n a < 32^n) : Stop W b a := by
  by_contra miss
  have base (c : ℕ) (p : 0<c) (r : c%9=1) (le : c ≤ 570) : W c < W b := by
    have h := (cap c p r).trans (Nat.mul_le_mul_left M le)
    rw [Nat.mul_comm M 570] at h
    exact h.trans_lt (big.trans_le floor)
  obtain ⟨p,h⟩ := product_bound base n a pos miss
  apply miss
  refine ⟨n,p,?_⟩
  intro c cp cr le
  refine lt_of_lt_of_le ?_ floor
  suffices 32^n * W c < 32^n * b by
    by_contra! bad
    exact this.not_ge (Nat.mul_le_mul_left _ bad)
  calc
    _ ≤ 32^n * (M * (38 * shortcutStep^[n] a)) :=
      Nat.mul_le_mul_left _ ((cap c cp cr).trans (Nat.mul_le_mul_left M le))
    _ = 38*M*(32^n * shortcutStep^[n] a) := by ring
    _ ≤ 38*M*(score n a * (9*b)) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ size))
    _ = 342*M*score n a*b := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right save (by omega)

#print axioms score_stop

def Both (W : ℕ → ℕ) (b : ℕ) := Stop W b b ∧ Stop W b (9*b-1)

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W b} (s : Both W b) (below : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9*b-1) :=
  (label inv below s.1).trans (label inv below s.2).symm

open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314MiddleFootprints (Kept)
def Residual (L : ℕ) (P : ℕ → Prop) :=
  Row314TariffBottom.Sparse (weight L) Shield Kept
    (fun h => Checked h ∨ Both (weight L) (parent h)) P

theorem reduce {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} :
    Remaining L P ↔ Residual L P := by
  constructor
  · intro old h t n x u e
    exact old h t n x u (fun z => e (Or.inl z))
  intro new h t n x u e
  by_cases hit : Both (weight L) (parent h)
  · exact pay inv hit
  exact new h t n x u (fun z => z.elim e hit)

theorem open_steps {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Residual L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (reduce invariant)
#print axioms pay
#print axioms open_steps
end CollatzConjecture.Row314IndependentStops
