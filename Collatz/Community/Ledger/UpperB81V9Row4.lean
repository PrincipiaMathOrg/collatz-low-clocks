import Collatz.Community.Ledger.UpperB81V9Row4Pool
import Collatz.Community.Ledger.UpperB81V9Row4T0
import Collatz.Community.Ledger.UpperB81V9Row4T1
import Collatz.Community.Ledger.UpperB81V9Row4T2
import Collatz.Community.Ledger.UpperB81V9Row4T3
import Collatz.Community.Ledger.UpperB81V9Row4T4
import Collatz.Community.Ledger.UpperB81V9Row4T5
import Collatz.Community.Ledger.UpperB81V9Row4T6
import Collatz.Community.Ledger.UpperB81V9Row4T7
import Collatz.Community.Ledger.UpperB81V9Row4T8

namespace CollatzConjecture.UpperB81V9Row4
open NativeProfileFlow (Ready ordinary)
open NativeUpperPathAPI (Tree upper value Wallet)
open Row314BinaryJoin (Result)
set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

theorem verify_fork' {pool : Array NativeUpperPathAPI.Form}
    {f g : NativeUpperPathAPI.Form} {r h : ℕ} {l u : Tree}
    (hl : NativeUpperPathAPI.verify pool f g r (h + 1) l = true)
    (hu : NativeUpperPathAPI.verify pool f g (r + 2 ^ h) (h + 1) u = true) :
    NativeUpperPathAPI.verify pool f g r h (.fork l u) = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, hu⟩

/-- 9876 dyadic leaves, maximum depth 45, sharded over T0-T8. -/
def tree : Tree := (.fork t0 (.fork (.fork t1 (.fork (.fork (.fork (.fork t2 t3) t4) t5) (.fork t6 t7))) t8))

theorem treeOK : NativeUpperPathAPI.verify fs.toArray b (upper b) 0 0 tree = true :=
  (verify_fork' t0_ok (verify_fork' (verify_fork' t1_ok (verify_fork' (verify_fork' (verify_fork' (verify_fork' t2_ok t3_ok) t4_ok) t5_ok) (verify_fork' t6_ok t7_ok))) t8_ok))

theorem graph {P H : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fund : ∀ x, H x → Wallet fs.toArray P x) :
    Result H (fun z => P (value b z)) (fun z => P (value (upper b) z)) 0 1 := by
  have h := NativeUpperPathAPI.sound inv fund treeOK
  first | exact h | simpa only [pow_zero] using h

theorem supported_value (w : ℕ) : NativeProfileFlow.Supported (value b w) :=
  NativeProfileFlow.assemble (fs := fs) (b := b)
    (by first | decide | (unfold b; decide) | (simp only [b]; norm_num))
    (fun hf => eligible_all _ hf) (fun inv fund => graph inv fund) w

/-- **`Supported` on the whole row**: `B(v)` for every `v = 9 + 64 w`. -/
theorem supported (w : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (121 + 128 * w)) := by
  have e : 3262650918149458 + 4874877920083968 * (121 + 128 * w) = value b w := by
    first | (unfold value b; ring) | (unfold value b; omega) | (simp only [value, b]; ring)
  rw [e]
  exact supported_value w

open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion in
/-- The original-buyer transfer of `NativeUpperProfileSpend.support` on this row. -/
theorem transfer {h w : ℕ} (cb : Callback h)
    (deep : 65536 ∣ NativeUpperProfileSieve.E (Row314CommonRank.parent h))
    (hp : Row314CommonRank.parent h = 3262650918149458 + 4874877920083968 * (121 + 128 * w)) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q P (Row314CommonRank.parent h) :=
  NativeUpperProfileSpend.support cb deep (by rw [hp]; exact supported w)


end CollatzConjecture.UpperB81V9Row4

#print axioms CollatzConjecture.UpperB81V9Row4.treeOK
#print axioms CollatzConjecture.UpperB81V9Row4.eligible_all
#print axioms CollatzConjecture.UpperB81V9Row4.supported
#print axioms CollatzConjecture.UpperB81V9Row4.transfer
