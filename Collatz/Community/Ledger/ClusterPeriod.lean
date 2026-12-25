import Collatz.Community.Ledger.ShortcutPeriodFloor

/- A single pair of neighboring rational bounds for log_2(3).
   The lower neighbor adds eleven copies of 301994/190537
   (componentwise) to 176251/111202. -/
namespace CollatzConjecture.ClusterPeriod
open Function ShortcutPeriodFloor
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 3500000

theorem long {s x p : ℕ} (hs : 2^40≤ s)
    (hf : ∀ i, i<p → s ≤ shortcutStep^[i] x)
    (hp : 0<p) (he : shortcutStep^[p] x=x) : 3800179≤p :=
  period (l:=3498185) (d:=2207109) (a:=301994) (b:=190537) (by omega) hf hp he
    (by decide) (test hs (by decide) (by decide)) (by decide)

#print axioms long

end CollatzConjecture.ClusterPeriod
