import Collatz.Community.Ledger.TriplingOriginalParentTernaryTail

namespace CollatzConjecture.TriplingSparseMersenneQuarterExit
open Function
set_option maxRecDepth 10000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem merger (x : ℕ) (res : x%16384=9945 ∨ x%16384=10417) :
    shortcutStep^[14] (x-1) = shortcutStep^[14] (27*x-1) := by
  rcases res with h | h
  · have l := shortcutIterate_add_pow 14 9944 (x/16384)
    have r := shortcutIterate_add_pow 14 268514 (27*(x/16384))
    rw [show x-1=9944+2^14*(x/16384) by omega,
        show 27*x-1=268514+2^14*(27*(x/16384)) by omega,l,r]
    rw [show shortcutStep^[14] 9944=443 by decide, show shortcutStep^[14] 268514=443 by decide,
        show shortcutSlope 14 9944=729 by decide, show shortcutSlope 14 268514=27 by decide]
    omega
  · have l := shortcutIterate_add_pow 14 10416 (x/16384)
    have r := shortcutIterate_add_pow 14 281258 (27*(x/16384))
    rw [show x-1=10416+2^14*(x/16384) by omega,
        show 27*x-1=281258+2^14*(27*(x/16384)) by omega,l,r]
    rw [show shortcutStep^[14] 10416=155 by decide, show shortcutStep^[14] 281258=155 by decide,
        show shortcutSlope 14 10416=243 by decide, show shortcutSlope 14 281258=9 by decide]
    omega

theorem return_at_center {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B L : ℕ}
    (shape : 3*B+34=8192*2^L)
    (res : 3^(L+5)%16384=9945 ∨ 3^(L+5)%16384=10417) : P B ↔ P (9*B-1) := by
  have p : 0<2^L := by positivity
  have l := shortcutIterate_add_pow 5 10 (B/32)
  have r := shortcutIterate_add_pow 13 8089 (3*2^L-1)
  have lower : shortcutStep^[5] B = 2^(L+8)*1-1 := by
    rw [show B=10+2^5*(B/32) by omega,l,show shortcutStep^[5] 10=1 by decide,
        show shortcutSlope 5 10=3 by decide,pow_add]
    norm_num
    omega
  have upper : shortcutStep^[13] (9*B-1)=2^L*243-1 := by
    rw [show 9*B-1=8089+2^13*(3*2^L-1) by omega,r,show shortcutStep^[13] 8089=80 by decide,
        show shortcutSlope 13 8089=81 by decide]
    omega
  have left := (label hp 5 B)
  have right := (label hp 13 (9*B-1))
  rw [lower] at left
  rw [upper] at right
  have ll := label hp (L+8) (2^(L+8)*1-1)
  have rr := label hp L (2^L*243-1)
  rw [adaptive_odd_shift (L+8) 1 (by decide)] at ll
  rw [adaptive_odd_shift L 243 (by decide)] at rr
  have lhs : 3^(L+8)*1=27*3^(L+5) := by rw [show L+8=(L+5)+3 by omega,pow_add]; ring
  have rhs : 3^L*243=3^(L+5) := by rw [pow_add]; ring
  rw [lhs] at ll
  rw [rhs] at rr
  have m := merger _ res
  have last := label hp 14 (27*3^(L+5)-1)
  rw [← m] at last
  exact left.trans (ll.trans (last.trans ((label hp 14 _).symm.trans (rr.symm.trans right.symm))))

end CollatzConjecture.TriplingSparseMersenneQuarterExit
