import Collatz.Community.Ledger.Row314H2ResetEndpoint
import Collatz.Community.Ledger.RemainingSliceExclusion

namespace CollatzConjecture.Row314BoundaryContact
open Row314H2ResetEndpoint (buyer chartX resetInput)
open Row314ResidualBuyerRank (Live)
open ThreeLowPairRank (Q)
open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Exact reset inputs with odd t already belong to the excluded H2 slice. -/
theorem chart_excluded {v : ℕ} (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (evenNext : 2 ∣ resetInput v + 1) : ¬ Live (buyer v) := by
  obtain ⟨a, ha⟩ := evenNext
  change 2048 * resetInput v = 27 * (8938342108 + 31381059609 * v) + 1 at chart
  have e : v + 2631 + 4096 * (136399189014 + 478875276089 * v) = 4096 * (2315 * a) := by omega
  clear chart ha
  have addr : v = 1465 + 4096 * (v / 4096) := by omega
  have eq : buyer v = Row314CommonRank.parent (RemainingSliceExclusion.hH2 (v / 4096)) := by
    change 48158230212370 + 169075682574336 * v =
      82 + 288 * (860222337505606 + 2404631929946112 * (v / 4096))
    omega
  rw [eq]
  exact RemainingSliceExclusion.not_live_hH2 _

private def walk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c, d => a == c && b == d
  | k+1, a, b, c, d =>
    if b % 2 = 0 then
      if a % 2 = 0 then walk k (a/2) (b/2) c d
      else walk k ((3*a+1)/2) (3*(b/2)) c d
    else false

private theorem sound (k a b c d z : ℕ) (ok : walk k a b c d = true) :
    shortcutStep^[k] (a+b*z) = c+d*z := by
  induction k generalizing a b with
  | zero =>
    simp only [walk, Bool.and_eq_true, beq_iff_eq] at ok
    rw [ok.1, ok.2, iterate_zero_apply]
  | succ k ih =>
    rw [walk] at ok
    split at ok
    · rename_i hb
      have bz : b*z = 2*((b/2)*z) := by rw [← Nat.mul_assoc, show 2*(b/2) = b by omega]
      have step (n : ℕ) : shortcutStep n = if Even n then n/2 else (3*n+1)/2 := rfl
      rw [iterate_succ_apply, step]
      split at ok
      · rename_i ha
        rw [if_pos (Nat.even_iff.mpr (by omega)), show (a+b*z)/2 = a/2 + b/2*z by omega]
        exact ih _ _ ok
      · rename_i ha
        rw [if_neg (fun h => ha (by have := Nat.even_iff.mp h; omega)), show (3*(a+b*z)+1)/2 = (3*a+1)/2 + 3*(b/2)*z by
          rw [Nat.mul_assoc 3]; omega]
        exact ih _ _ ok
    · contradiction

def v21 (z : ℕ) := 935891166572648826297 + 1180591620717411303424*z
def y21 (z : ℕ) := 7947617007379969962586785794194 + 10025620904132800550879134482432*z

theorem contacts (z : ℕ) :
    shortcutStep^[65] (buyer (v21 z)) = y21 z ∧
    shortcutStep^[103] (9*buyer (v21 z)-1) = shortcutStep^[38] (9*y21 z-1) := by
  have b : buyer (v21 z) = 158236437803562191897381804084326162 + 199609334114337914477276873531326464*z := by
    change 48158230212370 + 169075682574336 * (935891166572648826297 + 1180591620717411303424*z) = _
    omega
  rw [b]
  constructor
  · exact sound 65 158236437803562191897381804084326162 199609334114337914477276873531326464 7947617007379969962586785794194 10025620904132800550879134482432 z (by decide +kernel)
  · rw [show 9*(158236437803562191897381804084326162 + 199609334114337914477276873531326464*z)-1 =
         1424127940232059727076436236758935457 + 1796484007029041230295491861781938176*z by omega,
        show 9*y21 z-1 = 71528553066419729663281072147745 + 90230588137195204957912210341888*z by unfold y21; omega]
    exact (sound 103 1424127940232059727076436236758935457 1796484007029041230295491861781938176
      11201590195501429013204630819 14130386091738734504764811067 z (by decide +kernel)).trans
      (sound 38 71528553066419729663281072147745 90230588137195204957912210341888
      11201590195501429013204630819 14130386091738734504764811067 z (by decide +kernel)).symm

theorem transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Q P (buyer (v21 z)) ↔ Q P (y21 z) := by
  have lab (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  obtain ⟨l,r⟩ := contacts z
  have a := lab 65 (buyer (v21 z))
  have b := lab 103 (9*buyer (v21 z)-1)
  rw [l] at a
  rw [r] at b
  exact iff_congr a (b.trans (lab 38 _).symm)

#print axioms chart_excluded
#print axioms contacts
#print axioms transfer
end CollatzConjecture.Row314BoundaryContact
