import Collatz.Community.Ledger.OneFamilySparseThreeAffineComparisons
import Collatz.Community.Ledger.HeightOneDyadicRefinement
namespace CollatzConjecture.OneFamilySparseAffineRefinements
open Function OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
open private positive from Collatz.Community.Ledger.HeightOneDyadicRefinement

/-- One binary extension funds the unpaid port uniformly over every later lift. -/
theorem one (b d y z a A s k : ℕ) (pos : 0 < y) (odd : z%2=1) (unit : A%2=1)
    (start : 196609*y ≤ 2^k*b) (rate : 196609*z ≤ 2^k*d) :
    ∃ r < 2^(s+k), ∀ u, let j := a+2^s*A*(r+2^(s+k)*u)
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (b+d*j) → (P (y+z*j) ↔ P 1) := by
  have odd' : (z*A)%2=1 := by simp [Nat.mul_mod,odd,unit]
  obtain ⟨r,hr,run⟩ := HeightOneDyadicRefinement.one_port (y+z*a) (z*A) s k odd'
  refine ⟨r,hr,?_⟩
  intro u j P inv below
  let Y := y+z*j
  let v := shortcutStep^[s+(s+k)] Y
  have fall : 2^k*v ≤ Y := by
    have eqn : Y=y+z*a+2^s*(z*A)*(r+2^(s+k)*u) := by dsimp [Y,j]; ring
    dsimp [v]; rw [eqn]; exact run u
  have budget : 196609*Y ≤ 2^k*(b+d*j) := by
    dsimp [Y]; rw [Nat.mul_add, Nat.mul_add (2^k), ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.add_le_add start (Nat.mul_le_mul_right j rate)
  have scaled : 2^k*(196609*v) ≤ 2^k*(b+d*j) := calc
    _ = 196609*(2^k*v) := by ring
    _ ≤ 196609*Y := Nat.mul_le_mul_left _ fall
    _ ≤ _ := budget
  exact (label_iterate inv _ Y).trans (price inv below (positive _ _ (by dsimp [Y]; omega))
    (Nat.le_of_mul_le_mul_left scaled (by positivity : 0 < 2^k)))
#print axioms one

theorem word39 (a A s : ℕ) (unit : A%2=1) :
    ∃ r < 2^(s+3), ∀ u, let j := a+2^s*A*(r+2^(s+3)*u)
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (515134887818+549755813888*j) → Q P (515134887818+549755813888*j) := by
  obtain ⟨r,hr,hit⟩ := one 515134887818 549755813888 13445284 14348907 a A s 3 (by decide) (by decide) unit (by decide) (by decide)
  refine ⟨r,hr,?_⟩
  intro u j P inv below
  apply (OneFamilySparseThreeAffineComparisons.word39 j inv below).mpr
  rw [show 9*(1493923+1594323*j)-23 = 13445284+14348907*j by omega]
  exact hit u P inv below
#print axioms word39

theorem word41 (a A s : ℕ) (unit : A%2=1) :
    ∃ r < 2^(s+6), ∀ u, let j := a+2^s*A*(r+2^(s+6)*u)
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (1542516931978+2199023255552*j) → Q P (1542516931978+2199023255552*j) := by
  obtain ⟨r,hr,hit⟩ := one 1542516931978 2199023255552 271758260 387420489 a A s 6 (by decide) (by decide) unit (by decide) (by decide)
  refine ⟨r,hr,?_⟩
  intro u j P inv below
  apply (OneFamilySparseThreeAffineComparisons.word41 j inv below).mpr
  rw [show 81*(3355040+4782969*j)+20 = 271758260+387420489*j by omega]
  exact hit u P inv below
#print axioms word41

theorem word44 (a A s : ℕ) (unit : A%2=1) :
    ∃ r < 2^(s+3), ∀ u, let j := a+2^s*A*(r+2^(s+3)*u)
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (11245123730826+17592186044416*j) → Q P (11245123730826+17592186044416*j) := by
  obtain ⟨r,hr,hit⟩ := one 11245123730826 17592186044416 247643549 387420489 a A s 3 (by decide) (by decide) unit (by decide) (by decide)
  refine ⟨r,hr,?_⟩
  intro u j P inv below
  apply (OneFamilySparseThreeAffineComparisons.word44 j inv below).mpr
  rw [show 81*(3057328+4782969*j)-19 = 247643549+387420489*j by omega]
  exact hit u P inv below
#print axioms word44

end CollatzConjecture.OneFamilySparseAffineRefinements
