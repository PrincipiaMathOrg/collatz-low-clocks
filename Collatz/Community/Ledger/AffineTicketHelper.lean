import Mathlib

/-!
# Pointwise affine Ticket subclass helper, original price

Part `lean-ae5271c7ad9c`. Abstract core of the stated generalization:
buyer `A' + S' * v` with original price `K * 2^30 * (A' + S' * v)`,
helper `alpha + sigma * v` with gate `m ∣ sigma`, `alpha ≡ g (mod m)`,
Direct `g ≤ alpha`, `alpha % 2304 = 2098`, `sigma % 2304 = 0`, and
bounds `0 < alpha < 2^30 * A'`, `0 < sigma ≤ 2^30 * S'`. Then the
helper is a Ticket (gate congruence and mod-2304 residue preserved at
every `v`) and its original price `alpha + sigma * v` is strictly
below the buyer's at every `v`, provided `1 ≤ K`.

"Raised avoidance" is not defined in the part text, so it is taken as
an explicit hypothesis predicate, not proved. The identification of
this abstract Ticket with the gate16 Shield subclass leaves, and
neither Collatz open step, is claimed here.
-/

namespace AffineTicketHelper

/-- Original price of the buyer `A' + S' * v`. -/
def oldBuyer (K A S v : ℕ) : ℕ := K * 2 ^ 30 * (A + S * v)

/-- Original price of the helper `alpha + sigma * v`. -/
def oldHelper (alpha sigma v : ℕ) : ℕ := alpha + sigma * v

/-- Abstract Ticket: gate congruence, Direct bound, mod-2304 residue,
Raised avoidance (explicit predicate), and pointwise cheaper original
price than the buyer. -/
def Ticket (Raised : ℕ → ℕ → Prop) (K A S m g alpha sigma : ℕ) : Prop :=
  m ∣ sigma ∧ alpha % m = g % m ∧ g ≤ alpha ∧
    alpha % 2304 = 2098 ∧ sigma % 2304 = 0 ∧ Raised alpha sigma ∧
    ∀ v : ℕ, oldHelper alpha sigma v < oldBuyer K A S v

/-- Gate congruence is preserved along the affine helper. -/
theorem gate_congr_at {m g alpha sigma : ℕ}
    (hdvd : m ∣ sigma) (hcongr : alpha % m = g % m) (v : ℕ) :
    (alpha + sigma * v) % m = g % m := by
  obtain ⟨t, ht⟩ := hdvd
  rw [ht]
  have : (alpha + m * t * v) % m = alpha % m := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod]
    simp
  rw [this, hcongr]

/-- The mod-2304 residue `2098` is preserved along the affine helper. -/
theorem residue_at {alpha sigma : ℕ}
    (ha : alpha % 2304 = 2098) (hs : sigma % 2304 = 0) (v : ℕ) :
    (alpha + sigma * v) % 2304 = 2098 := by
  rw [Nat.add_mod, Nat.mul_mod, ha, hs]
  simp

/-- Pointwise price bound: the stated coefficient bounds give
`alpha + sigma * v < 2^30 * (A' + S' * v) ≤ K * 2^30 * (A' + S' * v)`
for `1 ≤ K`, at every `v`. -/
theorem cheaper_at {K A S alpha sigma : ℕ} (hK : 1 ≤ K)
    (ha : alpha < 2 ^ 30 * A) (hs : sigma ≤ 2 ^ 30 * S) (v : ℕ) :
    oldHelper alpha sigma v < oldBuyer K A S v := by
  unfold oldHelper oldBuyer
  have h1 : alpha + sigma * v < 2 ^ 30 * A + 2 ^ 30 * S * v :=
    Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right v hs)
  have h2 : 2 ^ 30 * A + 2 ^ 30 * S * v = 2 ^ 30 * (A + S * v) := by ring
  have h3 : 2 ^ 30 * (A + S * v) ≤ K * 2 ^ 30 * (A + S * v) := by
    calc 2 ^ 30 * (A + S * v) = 1 * (2 ^ 30 * (A + S * v)) := (one_mul _).symm
      _ ≤ K * (2 ^ 30 * (A + S * v)) :=
          Nat.mul_le_mul_right _ hK
      _ = K * 2 ^ 30 * (A + S * v) := by ring
  exact lt_of_lt_of_le (h2 ▸ h1) h3

/-- Main statement: under the part's hypotheses (with Raised avoidance
explicit), the affine helper is a Ticket and is pointwise cheaper
than the buyer at the original price. -/
theorem ticket_of_bounds {Raised : ℕ → ℕ → Prop}
    {K A S m g alpha sigma : ℕ} (hK : 1 ≤ K)
    (hdvd : m ∣ sigma) (hcongr : alpha % m = g % m) (hdirect : g ≤ alpha)
    (ha_res : alpha % 2304 = 2098) (hs_res : sigma % 2304 = 0)
    (hraised : Raised alpha sigma)
    (ha_pos : 0 < alpha) (ha : alpha < 2 ^ 30 * A)
    (_hs_pos : 0 < sigma) (hs : sigma ≤ 2 ^ 30 * S) :
    Ticket Raised K A S m g alpha sigma ∧
      ∀ v : ℕ, (alpha + sigma * v) % m = g % m ∧
        (alpha + sigma * v) % 2304 = 2098 ∧
        0 < alpha + sigma * v ∧
        oldHelper alpha sigma v < oldBuyer K A S v := by
  have hcheap : ∀ v : ℕ, oldHelper alpha sigma v < oldBuyer K A S v :=
    fun v => cheaper_at hK ha hs v
  refine ⟨⟨hdvd, hcongr, hdirect, ha_res, hs_res, hraised, hcheap⟩, fun v => ?_⟩
  exact ⟨gate_congr_at hdvd hcongr v, residue_at ha_res hs_res v,
    by omega, hcheap v⟩

end AffineTicketHelper
