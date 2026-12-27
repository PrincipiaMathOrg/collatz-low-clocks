import Collatz.Community.Ledger.MergerDoubleContact
import Collatz.Community.Ledger.SparseGate881
import Collatz.Community.Ledger.SparseMixedGate

/-! # The DM `2^20/3^13` double-contact family pays its buyer (part lean-b3c1acf29d80)

Notes n-cf021cd417, n-005039093f and n-8e6cfbf29f. For every `j`:

* `k j = 510436373 + 2^14·3^13·j`, `v j = 335710725 + 2^34·j`, and `3^13·v + 40673 = 2^20·k` (`v_eq`).
* `B j = buyer (k j)`, `c j = buyer (v j)`, with `0 < c j < B j`.
* `lower`: `T^18 B = T^38 c`, and `upper`: `T^2 (9B-1) = T^22 (9c-1)`. Both are affine in `j`:
  each side is `5518937513 + 3^24·j` and `496144154623 + 3·8463329722368·j`, respectively.
* `oor_c`: `oorWitness B → oorWitness c`. The helper's oor path `4c-1 → 9c-1 → …` stays above
  `4c-1` for its first 24 steps (`early`, a kernel check on the whole progression). At step 24 it
  joins the buyer's oor path at `T^2 (9B-1)`.
* `paid`: `oorWitness B → SparseReversePaid.Paid B`, by
  `MergerDoubleContact.paid_of_gate_contact` with the straight double contact and the earlier
  sparse gate `c` (`S c` from `oor_c`). No Small, cash or phase input is needed.

Not proved here: which `j` satisfy `oorWitness (B j)`. Residues alone do not give `S`
(n-cf021cd417: `j = 18` has `¬S B`, `j = 466` has `¬S c`). -/

namespace CollatzConjecture.DMDoubleContact
open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open OriginalWalletGraph (Meet E)

set_option maxRecDepth 40000

def k (j : ℕ) : ℕ := 510436373 + 26121388032*j
def v (j : ℕ) : ℕ := 335710725 + 17179869184*j
def B (j : ℕ) : ℕ := buyer (k j)
def c (j : ℕ) : ℕ := buyer (v j)
/-- The helper's oor start `4c - 1`. -/
def src (j : ℕ) : ℕ := 193369377639 + 9895604649984*j

theorem v_eq (j : ℕ) : 1594323 * v j + 40673 = 1048576 * k j := by
  unfold v k; omega

theorem c_pos (j : ℕ) : 0 < c j := by
  show 0 < 10+144*(335710725 + 17179869184*j); omega

theorem c_lt (j : ℕ) : c j < B j := by
  show 10+144*(335710725 + 17179869184*j) < 10+144*(510436373 + 26121388032*j); omega

theorem lower (j : ℕ) : shortcutStep^[18] (B j) = shortcutStep^[38] (c j) := by
  have e1 : B j = 73502837722 + 2^18*(14348907*j) := by
    show 10+144*(510436373 + 26121388032*j) = _; ring
  have e2 : c j = 48342344410 + 2^38*(9*j) := by
    show 10+144*(335710725 + 17179869184*j) = _; ring
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[18] 73502837722 = 5518937513 by decide +kernel,
    show shortcutStep^[38] 48342344410 = 5518937513 by decide +kernel,
    show shortcutSlope 18 73502837722 = 19683 by decide +kernel,
    show shortcutSlope 38 48342344410 = 31381059609 by decide +kernel]
  ring

theorem upper (j : ℕ) : shortcutStep^[2] (9*B j-1) = shortcutStep^[22] (9*c j-1) := by
  have e1 : 9*B j-1 = 661525539497 + 2^2*(8463329722368*j) := by
    show 9*(10+144*(510436373 + 26121388032*j))-1 = _; omega
  have e2 : 9*c j-1 = 435081099689 + 2^22*(5308416*j) := by
    show 9*(10+144*(335710725 + 17179869184*j))-1 = _; omega
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[2] 661525539497 = 496144154623 by decide +kernel,
    show shortcutStep^[22] 435081099689 = 496144154623 by decide +kernel,
    show shortcutSlope 2 661525539497 = 3 by decide +kernel,
    show shortcutSlope 22 435081099689 = 4782969 by decide +kernel]
  ring

/-- The two meetings as a straight double contact. -/
theorem contact (j : ℕ) : Meet (B j) (c j) ∧ Meet (9*B j-1) (9*c j-1) :=
  ⟨⟨18, 38, lower j⟩, ⟨2, 22, upper j⟩⟩

def check (i : ℕ) : Bool := decide (193369377639 ≤ shortcutStep^[i] 193369377639 ∧
  2^i ∣ 9895604649984 ∧ 9895604649984 ≤ shortcutSlope i 193369377639*(9895604649984/2^i))

/-- The first 24 nodes of the helper's oor path stay above its start, on the whole family. -/
theorem early (j : ℕ) {i : ℕ} (l : i < 24) : src j ≤ shortcutStep^[i] (src j) := by
  have all : (List.range 24).all check = true := by decide +kernel
  have ok := List.all_eq_true.mp all i (List.mem_range.mpr l)
  obtain ⟨small, dvd, growth⟩ := of_decide_eq_true ok
  have eq : src j = 193369377639 + 2^i*((9895604649984/2^i)*j) := by
    rw [← mul_assoc, Nat.mul_div_cancel' dvd]; rfl
  conv => rhs; rw [eq, shortcutIterate_add_pow, ← mul_assoc]
  exact Nat.add_le_add small (Nat.mul_le_mul_right j growth)

theorem src_two (j : ℕ) : shortcutStep^[2] (src j) = 9*c j-1 := by
  have e : src j = SparseMixedGate.S0 (v j) := by
    show 193369377639 + 9895604649984*j = 4*(10+144*(335710725 + 17179869184*j))-1; omega
  rw [e]
  exact (SparseMixedGate.source (v j)).1

/-- The helper inherits the oor witness of the buyer. -/
theorem oor_c {j : ℕ} (mem : oorWitness (B j)) : oorWitness (c j) := by
  obtain ⟨r, form, hit, safe⟩ := mem
  have f : 10+144*(510436373 + 26121388032*j) = 154+144*r := form
  have shape : src j = 615+576*(v j - 1) := by unfold src v; omega
  have rel : src j ≤ 615+576*r := by unfold src; omega
  refine ⟨v j - 1, ?_, ?_, ?_⟩
  · show 10+144*v j = 154+144*(v j - 1)
    unfold v; omega
  · rw [← shape]; exact src_two j
  rw [← shape]
  intro a ha
  by_cases l : a < 24
  · exact early j l
  have sl : (src j).size ≤ (615+576*r).size := Nat.size_le.mpr (lt_of_le_of_lt rel
    (Nat.size_le.mp (le_refl _)))
  have four : shortcutStep^[4] (615+576*r) = shortcutStep^[2] (9*B j-1) := by
    rw [show (4:ℕ) = 2+2 by rfl, iterate_add_apply, hit]
  have orig := rel.trans (safe (a-24+4) (by omega))
  rw [iterate_add_apply, four, upper j] at orig
  rw [show a = a-24+(22+2) by omega, iterate_add_apply, iterate_add_apply shortcutStep 22 2,
    src_two j]
  exact orig

/-- **The DM family pays its buyer** from the buyer's oor witness alone. -/
theorem paid {j : ℕ} (mem : oorWitness (B j)) : SparseReversePaid.Paid (B j) :=
  MergerDoubleContact.paid_of_gate_contact (by have := c_lt j; omega) (SparseGate881.support mem)
    (Or.inl (contact j)) ⟨c_pos j, SparseGate881.support (oor_c mem), c_lt j⟩

#print axioms lower
#print axioms upper
#print axioms early
#print axioms oor_c
#print axioms paid
end CollatzConjecture.DMDoubleContact
