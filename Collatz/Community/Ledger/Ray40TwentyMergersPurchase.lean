import Collatz.Community.Ledger.Ray40TwentyMergersSupport
import Collatz.Community.Ledger.Ray40OddAbsoluteBudget

/-! # Fixed-helper NewPurchase on the 21 ray-40 merger classes

`Ray40TwentyMergers` gives `Merged (buyer v)` on 21 whole classes of `q = 3^k w (mod 2^j)` (every `k > 0`) and
on cofinal exact-depth-8480 families; `Ray40TwentyMergersSupport.supports_of_merged` turns a merger into
`Supports W c k` at the fixed odd helper `c = Ray40OddAbsoluteBudget.c v` for every `W`, `k`. With
`Ray40OddAbsoluteBudget.prepaid_fixed` this is `Row314PrepaidFrontier.NewPurchase (buyer v)`
(`new_purchase_of_merged`), the Source exclusion asked for in n-bb90075df1.

* `purchase_j_r`: every `k > 0`, `v`, `w` with `terminal v = 1 + 4^k w`, `3^k w ≡ r (mod 2^j)`.
* `cofinal_purchase_j_r`: cofinal exact depth 8480.

Nothing here concerns the complementary classes. -/

namespace CollatzConjecture.Ray40TwentyMergersPurchase
open Ray40IntervalGeometry (buyer terminal)
open OriginalPaidRayResidual (Merged)

theorem new_purchase_of_merged {v : ℕ} (m : Merged (buyer v)) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  (Ray40OddAbsoluteBudget.prepaid_fixed
    (Ray40TwentyMergersSupport.supports_of_merged m _ _)).2.2

theorem cofinal_family {N : ℕ}
    (fam : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v)) :
    ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
      Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨v, w, hv, hw, ht, m⟩ := fam
  exact ⟨v, w, hv, hw, ht, new_purchase_of_merged m⟩

theorem purchase_7_49 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^7 = 49) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_7_49 pos addr cls)

theorem cofinal_purchase_7_49 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_7_49 N)

theorem purchase_8_145 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^8 = 145) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_8_145 pos addr cls)

theorem cofinal_purchase_8_145 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_8_145 N)

theorem purchase_9_65 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^9 = 65) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_9_65 pos addr cls)

theorem cofinal_purchase_9_65 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_9_65 N)

theorem purchase_9_209 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^9 = 209) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_9_209 pos addr cls)

theorem cofinal_purchase_9_209 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_9_209 N)

theorem purchase_9_293 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^9 = 293) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_9_293 pos addr cls)

theorem cofinal_purchase_9_293 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_9_293 N)

theorem purchase_10_157 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 157) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_10_157 pos addr cls)

theorem cofinal_purchase_10_157 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_10_157 N)

theorem purchase_10_193 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 193) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_10_193 pos addr cls)

theorem cofinal_purchase_10_193 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_10_193 N)

theorem purchase_10_421 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 421) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_10_421 pos addr cls)

theorem cofinal_purchase_10_421 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_10_421 N)

theorem purchase_10_473 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 473) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_10_473 pos addr cls)

theorem cofinal_purchase_10_473 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_10_473 N)

theorem purchase_10_587 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 587) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_10_587 pos addr cls)

theorem cofinal_purchase_10_587 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_10_587 N)

theorem purchase_10_593 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^10 = 593) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_10_593 pos addr cls)

theorem cofinal_purchase_10_593 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_10_593 N)

theorem purchase_11_315 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 315) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_315 pos addr cls)

theorem cofinal_purchase_11_315 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_315 N)

theorem purchase_11_769 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 769) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_769 pos addr cls)

theorem cofinal_purchase_11_769 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_769 N)

theorem purchase_11_843 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 843) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_843 pos addr cls)

theorem cofinal_purchase_11_843 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_843 N)

theorem purchase_11_849 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 849) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_849 pos addr cls)

theorem cofinal_purchase_11_849 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_849 N)

theorem purchase_11_961 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 961) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_961 pos addr cls)

theorem cofinal_purchase_11_961 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_961 N)

theorem purchase_11_997 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 997) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_997 pos addr cls)

theorem cofinal_purchase_11_997 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_997 N)

theorem purchase_11_1189 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 1189) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_1189 pos addr cls)

theorem cofinal_purchase_11_1189 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_1189 N)

theorem purchase_11_1301 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 1301) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_1301 pos addr cls)

theorem cofinal_purchase_11_1301 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_1301 N)

theorem purchase_11_1753 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 1753) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_1753 pos addr cls)

theorem cofinal_purchase_11_1753 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_1753 N)

theorem purchase_11_1949 {k v w : ℕ} (pos : 0 < k) (addr : terminal v = 1+4^k*w) (cls : 3^k*w % 2^11 = 1949) :
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  new_purchase_of_merged (Ray40TwentyMergers.merged_11_1949 pos addr cls)

theorem cofinal_purchase_11_1949 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  cofinal_family (Ray40TwentyMergers.cofinal_11_1949 N)

#print axioms new_purchase_of_merged
#print axioms purchase_11_1949
#print axioms cofinal_purchase_11_1949
end CollatzConjecture.Ray40TwentyMergersPurchase
