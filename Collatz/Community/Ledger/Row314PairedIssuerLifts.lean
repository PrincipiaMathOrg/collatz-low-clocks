import Collatz.Community.Ledger.HeightOnePairedRecords
import Collatz.Community.Ledger.Row314Source4575Paid
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314PairedIssuerLifts

open HeightOnePairedRecords (record Earlier)
open Row314CommonRank (parent Paid)
open Row314Source4575Paid (stock source)

theorem original_paid {W : ℕ → ℕ} {h k : ℕ}
    (hit : Earlier shortcutStep W k (parent h)) : Paid W h := by
  obtain ⟨c, pos, _, unit, price, eqn⟩ := hit
  have lo := congrArg Prod.fst eqn
  have hi := congrArg Prod.snd eqn
  change shortcutStep^[k] c = shortcutStep^[k] (parent h) at lo
  change shortcutStep^[k] (9*c-1) = shortcutStep^[k] (9*parent h-1) at hi
  exact Or.inr (Or.inr (Or.inl ⟨c, pos, unit, price, ⟨k,k,lo.symm⟩, ⟨k,k,hi.symm⟩⟩))

/-- Equal endpoints and equal odd-step products give the same two contacts at every lift. -/
theorem lift_record {k a b : ℕ} (pa : 0 < a) (pb : 0 < b)
    (same : record shortcutStep k a = record shortcutStep k b)
    (first : shortcutSlope k a = shortcutSlope k b)
    (second : shortcutSlope k (9*a-1) = shortcutSlope k (9*b-1)) (n : ℕ) :
    record shortcutStep k (a+2^k*n) = record shortcutStep k (b+2^k*n) := by
  have lo := congrArg Prod.fst same
  have hi := congrArg Prod.snd same
  change shortcutStep^[k] a = shortcutStep^[k] b at lo
  change shortcutStep^[k] (9*a-1) = shortcutStep^[k] (9*b-1) at hi
  have arm (c : ℕ) (pos : 0 < c) :
      9*(c+2^k*n)-1 = (9*c-1) + 2^k*(9*n) := by
    rw [Nat.mul_add]
    have e : 9*(2^k*n) = 2^k*(9*n) := by ring
    omega
  unfold record
  rw [arm a pa, arm b pb]
  simp only [shortcutIterate_add_pow, lo, hi, first, second]

theorem stock_cylinder {k u v : ℕ} (less : u < v)
    (same : record shortcutStep k (source u) = record shortcutStep k (source v))
    (lower : shortcutSlope k (source u) = shortcutSlope k (source v))
    (upper : shortcutSlope k (9*source u-1) = shortcutSlope k (9*source v-1))
    (n : ℕ) {h : ℕ} (address : parent h = source (v+2^k*n)) : Paid stock h := by
  apply original_paid (k := k)
  rw [address]
  have expand (j : ℕ) :
      source (j+2^k*n) = source j + 2^k*(519400496868360192*n) := by
    unfold source
    ring
  apply HeightOnePairedRecords.of_common_tariff (c := source (u+2^k*n)) (fee := 2^65)
  · unfold source
    omega
  · unfold source
    omega
  · unfold source
    omega
  · decide
  · exact Row314Source4575Paid.source_stock _
  · exact Row314Source4575Paid.source_stock _
  · rw [expand u, expand v]
    exact lift_record (by unfold source; omega) (by unfold source; omega) same lower upper _

#print axioms original_paid
#print axioms lift_record
#print axioms stock_cylinder
end CollatzConjecture.Row314PairedIssuerLifts
