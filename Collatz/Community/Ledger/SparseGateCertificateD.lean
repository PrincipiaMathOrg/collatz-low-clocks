import Collatz.Community.Ledger.SparseGateSplice

/-! # The decidable gate-certificate subclass `D`, and `Paid` on `D`

Part lean-a10ae1e03133 (from "Sparse: pay a specified member of R or map it to a strictly smaller
obligation"). Buyer `B = buyer k = 10+144k`, `X k = 9B-1`, `tower v = 17+243v`, `L k = size (buyer k)`.

* `OorTest k`: the literal finite survival test of `TriplingSparseObstruction.oorWitness` at index `k`
  (`1 ≤ k`, `T^2(615+576(k-1)) = 9B-1`, survival through `size(615+576(k-1))`).
  `oorTest_iff : OorTest k ↔ oorWitness (buyer k)`.
* `Cert k v q p o`: `0<v`, `B/3 < buyer v < 3B/5`, `77 ≤ q`, `2^q ∣ tower v`, with
  `z = 3^(q+2)*(tower v/2^q) - 1`; `T^p z = X k` with every node before the hit `≥ X k`;
  `2^44*3^o ≤ 2^p ≤ 2^(L+100)*3^o`; `2^77 ∣ tower k`; `OorTest k` and `OorTest v`.
* `D k := ∃ v < k, ∃ q ≤ L+8, ∃ p ≤ 12L+200, ∃ o ≤ 4L+20, Cert k v q p o`. It is a finite search,
  `DecidablePred D`.
* `paid_of_D`: `D k → Paid (buyer k) ∧ S (buyer k) ∧ V (buyer k) = buyer k`, via
  `SparseGateSplice.gate_splice_phase`. The helper `buyer v` is `oorWitness`, lies in `S`, and has
  `V = buyer v < buyer k`.
-/

namespace CollatzConjecture.SparseGateCertificateD
open Function SparseReverseBlocks SparseMixedGate
open SparseBalancedGate (X)
open TriplingSparseObstruction (oorWitness)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open SparseReversePaid (Paid)

def L (k : ℕ) : ℕ := (buyer k).size

/-- The literal finite survival test behind `oorWitness (buyer k)`. -/
def OorTest (k : ℕ) : Prop :=
  1 ≤ k ∧ shortcutStep^[2] (615+576*(k-1)) = 9*buyer k-1 ∧
    ∀ a ≤ (615+576*(k-1)).size, 615+576*(k-1) ≤ shortcutStep^[a] (615+576*(k-1))

instance (k : ℕ) : Decidable (OorTest k) := by unfold OorTest; infer_instance

theorem oorTest_iff (k : ℕ) : OorTest k ↔ oorWitness (buyer k) := by
  constructor
  · rintro ⟨hk, h2, hs⟩
    exact ⟨k-1, by unfold buyer; omega, h2, hs⟩
  · rintro ⟨j, hj, h2, hs⟩
    have e : j = k-1 := by unfold buyer at hj; omega
    have hk : 1 ≤ k := by unfold buyer at hj; omega
    subst e
    exact ⟨hk, h2, hs⟩

/-- The gate start determined by the helper tower. -/
def zOf (q v : ℕ) : ℕ := 3^(q+2)*(tower v/2^q) - 1

def Cert (k v q p o : ℕ) : Prop :=
  0 < v ∧ buyer k < 3*buyer v ∧ 5*buyer v < 3*buyer k ∧ 77 ≤ q ∧ 2^q ∣ tower v ∧
  shortcutStep^[p] (zOf q v) = X k ∧ (∀ j < p, X k ≤ shortcutStep^[j] (zOf q v)) ∧
  2^44*3^o ≤ 2^p ∧ 2^p ≤ 2^(L k+100)*3^o ∧ 2^77 ∣ tower k ∧ OorTest k ∧ OorTest v

instance (k v q p o : ℕ) : Decidable (Cert k v q p o) := by unfold Cert; infer_instance

def D (k : ℕ) : Prop :=
  ∃ v < k, ∃ q ≤ L k + 8, ∃ p ≤ 12*L k + 200, ∃ o ≤ 4*L k + 20, Cert k v q p o

instance : DecidablePred D := fun k => by unfold D; infer_instance

theorem paid_of_cert {k v q p o : ℕ} (vk : v < k) (c : Cert k v q p o) :
    Paid (buyer k) ∧ S (buyer k) ∧ V (buyer k) = buyer k ∧
      oorWitness (buyer v) ∧ S (buyer v) ∧ V (buyer v) = buyer v ∧ buyer v < buyer k := by
  obtain ⟨vp, _, r2, q77, dq, hit, safe, _, _, phk, ok, _⟩ := c
  have bin : 2^q * (tower v / 2^q) = tower v := Nat.mul_div_cancel' dq
  have wpos : 0 < tower v / 2^q := by
    rcases Nat.eq_zero_or_pos (tower v / 2^q) with h | h
    · rw [h, mul_zero] at bin; unfold tower at bin; omega
    · exact h
  have tern : 3^(q+2) * (tower v / 2^q) = zOf q v + 1 := by
    have : 0 < 3^(q+2) * (tower v / 2^q) := Nat.mul_pos (by positivity) wpos
    unfold zOf; omega
  have hx : 4*buyer v - 1 ≤ X k := by unfold X; omega
  have safe' : ∀ j < p, 4*buyer v - 1 ≤ shortcutStep^[j] (zOf q v) :=
    fun j hj => hx.trans (safe j hj)
  have phv : 2^77 ∣ tower v := (pow_dvd_pow 2 q77).trans dq
  obtain ⟨mc, sv, sk, vc, vb, lt, paid⟩ := SparseGateSplice.gate_splice_phase vp vk bin tern hit
    safe' ((oorTest_iff k).mp ok) phk phv
  exact ⟨paid, sk, vb, mc, sv, vc, lt⟩

theorem paid_of_D {k : ℕ} (hD : D k) :
    Paid (buyer k) ∧ S (buyer k) ∧ V (buyer k) = buyer k := by
  obtain ⟨v, vk, q, _, p, _, o, _, c⟩ := hD
  obtain ⟨a, b, d, _⟩ := paid_of_cert vk c
  exact ⟨a, b, d⟩

#print axioms oorTest_iff
#print axioms paid_of_cert
#print axioms paid_of_D
end CollatzConjecture.SparseGateCertificateD
