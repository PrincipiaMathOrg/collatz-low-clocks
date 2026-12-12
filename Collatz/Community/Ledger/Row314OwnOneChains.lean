import Collatz.Community.Ledger.Row314OwnOneSwaps

/-! Chains of strictly cheaper row-314 comparisons for row 314 own height one.
The lower arm of the caller meets one end of a first smaller helper, the other
end of that helper meets one end of the next helper, and so on, until the last
free end meets the upper arm of the caller. Every helper is an unraised
row-314 parent of own height one or companion five below the caller, so each
comparison is bought at the caller on any rank that is flat on both families.
One step is the straight or the crossed single-helper transfer. -/

namespace CollatzConjecture.Row314OwnOneChains
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneSwaps (FlatOnBoth)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

structure Step where
  helper : Form
  direct : Bool
  clock : ℕ
  deriving DecidableEq

structure Receipt where
  caller : Form
  low : ℕ
  steps : List Step
  high : ℕ
  deriving DecidableEq

def side (f : Form) (top : Bool) : Form := if top then upper f else f

def RowForm (f : Form) : Prop :=
  Safe f ∧ 0 < f.constant ∧ f.constant % 288 = 82 ∧ f.slope % 288 = 0

instance (f : Form) : Decidable (RowForm f) := by
  unfold RowForm
  infer_instance

def CheapForm (f : Form) : Prop :=
  Avoids f.constant f.slope 2304 1522 ∧ Avoids f.constant f.slope 4608 370 ∧
  Avoids f.constant f.slope 9216 2674 ∧ Avoids f.constant f.slope 9437184 6010930

instance (f : Form) : Decidable (CheapForm f) := by
  unfold CheapForm
  infer_instance

def HelperOK (caller : Form) (s : Step) : Prop :=
  RowForm s.helper ∧ CheapForm s.helper ∧
  (s.helper.constant % 576 = 82 ∧ s.helper.slope % 576 = 0 ∨
    s.helper.constant % 2304 = 2098 ∧ s.helper.slope % 2304 = 0) ∧
  s.helper.constant < caller.constant ∧ s.helper.slope ≤ caller.slope ∧
  2^s.clock ∣ s.helper.slope

instance (caller : Form) (s : Step) : Decidable (HelperOK caller s) := by
  unfold HelperOK
  infer_instance

def linked (caller : Form) (high : ℕ) : Form → ℕ → List Step → Bool
  | cur, j, [] => decide (endpoint cur j = endpoint (upper caller) high)
  | cur, j, s :: rest =>
      decide (endpoint cur j = endpoint (side s.helper (!s.direct)) s.clock) &&
      decide (HelperOK caller s) &&
      linked caller high (side s.helper s.direct) s.clock rest

def CallerOK (r : Receipt) : Prop :=
  RowForm r.caller ∧ CheapForm r.caller ∧
  r.caller.constant % 576 = 82 ∧ r.caller.slope % 576 = 0 ∧
  2^r.low ∣ r.caller.slope ∧ 2^r.high ∣ r.caller.slope

instance (r : Receipt) : Decidable (CallerOK r) := by
  unfold CallerOK
  infer_instance

def good (r : Receipt) : Bool :=
  decide (CallerOK r) && linked r.caller r.high r.caller r.low r.steps

private theorem side_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} (top : Bool) {j t : ℕ} (pos : 0 < f.constant) (precise : 2^j ∣ f.slope) :
    (if top = true then P (9*value f t-1) else P (value f t)) ↔
      P (value (endpoint (side f top) j) t) := by
  cases top
  · simpa [side] using (endpoints_labels inv (k:=t) pos precise).1
  · simpa [side] using (endpoints_labels inv (k:=t) pos precise).2

private theorem cross {P : ℕ → Prop} {c : ℕ} (pay : P c ↔ P (9*c-1)) (d : Bool) :
    (if (!d) = true then P (9*c-1) else P c) ↔ (if d = true then P (9*c-1) else P c) := by
  cases d <;> simp [pay]

private theorem chain {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {caller : Form} {high t : ℕ}
    (buy : ∀ s : Step, HelperOK caller s → (P (value s.helper t) ↔ P (9*value s.helper t-1))) :
    ∀ (steps : List Step) (cur : Form) (j : ℕ) (X : Prop),
      (X ↔ P (value (endpoint cur j) t)) → linked caller high cur j steps = true →
      (X ↔ P (value (endpoint (upper caller) high) t))
  | [], cur, j, X, start, ok => by
      simp only [linked, decide_eq_true_eq] at ok
      rw [← ok]
      exact start
  | s :: rest, cur, j, X, start, ok => by
      simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨eq, fine⟩, more⟩ := ok
      have pay := buy s fine
      obtain ⟨row, _, _, _, _, precise⟩ := fine
      have a := side_label inv (!s.direct) (t:=t) row.2.1 precise
      have b := side_label inv s.direct (t:=t) row.2.1 precise
      rw [eq] at start
      exact chain inv buy rest _ _ X
        (start.trans (a.symm.trans ((cross pay s.direct).trans b))) more

private theorem live_at {f : Form} (row : RowForm f) (t : ℕ) :
    Live (value f t) ∧ value f t % 288 = 82 := by
  have code := mod_val f t _ _ row.2.2.1 row.2.2.2
  exact ⟨ThreeRow224Price.live_of_cheap (safe_at row.1 t).1 (Or.inr code), code⟩

private theorem noRaised {f : Form} (price : CheapForm f) (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised (value f t) := by
  obtain ⟨a,b,c,d⟩ := price
  rintro (x|x|x|x)
  · exact avoids_at a t x
  · exact avoids_at b t x
  · exact avoids_at c t x
  · exact avoids_at d t x

/-- A checked chain pays its whole caller progression on every rank that is
flat on the two unraised row-314 families. -/
theorem receipt_at_weight {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (flat : FlatOnBoth W) {r : Receipt} (ok : good r = true) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (value r.caller t)) : Q P (value r.caller t) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨caller, cheapCaller, base, stride, bl, bh⟩, links⟩ := ok
  have callerFee := flat _ (live_at caller t).1 (Or.inl (mod_val r.caller t _ _ base stride))
    (noRaised cheapCaller t)
  have buy : ∀ s : Step, HelperOK r.caller s →
      (P (value s.helper t) ↔ P (9*value s.helper t-1)) := by
    intro s ⟨row, cheap, phase, small, rate, _⟩
    have place : value s.helper t % 576 = 82 ∨ value s.helper t % 2304 = 2098 := by
      rcases phase with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl (mod_val s.helper t _ _ a b)
      · exact Or.inr (mod_val s.helper t _ _ a b)
    have helperFee := flat _ (live_at row t).1 place (noRaised cheap t)
    have pos : 0 < value s.helper t := by
      have := row.2.1
      unfold value
      omega
    apply below _ pos (safe_at row.1 t).2.2
    rw [helperFee, callerFee]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t rate)
  have lower := (endpoints_labels inv (j:=r.low) (k:=t) caller.2.1 bl).1
  have top := (endpoints_labels inv (j:=r.high) (k:=t) caller.2.1 bh).2
  exact (chain inv buy r.steps r.caller r.low _ lower links).trans top.symm

end CollatzConjecture.Row314OwnOneChains
