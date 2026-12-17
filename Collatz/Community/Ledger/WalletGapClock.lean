import Collatz.Community.Ledger.WalletSuffixKernel
namespace CollatzConjecture.WalletGapClock
abbrev M : ℕ:=2^4096*196609
set_option exponentiation.threshold 12000
def next (p h : ℕ) :=(p*M*3^h/1328).log2+1
theorem price_bound (p h : ℕ) : p*M*3^h<1328*2^(next p h) :=by
  rw [Nat.mul_comm 1328]
  exact (Nat.div_lt_iff_lt_mul (by decide : 0<1328)).mp Nat.lt_log2_self
theorem monotime {p : ℕ} (enough : 1328≤p*M) (h : ℕ) : h≤next p h :=by
  have ge : 2^h≤p*M*3^h/1328 :=by
    apply (Nat.le_div_iff_mul_le (by decide : 0<1328)).mpr
    rw [Nat.mul_comm (2^h)]
    exact Nat.mul_le_mul enough (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have nz : p*M*3^h/1328≠0 :=(lt_of_lt_of_le (by positivity : 0<2^h) ge).ne'
  exact ((Nat.le_log2 nz).mpr ge).trans (Nat.le_succ _)

theorem affordable {p n b h a u : ℕ} (bp : 0<b) (start : 1328*(n+1)≤p*b)
    (cut : next p h=h+a) (shape : shortcutStep^[h] n=2^a*u) : M*u<b :=by
  have small:=WalletSuffixKernel.growth h n
  rw [shape] at small
  have shrink : 2^h*(2^a*u)≤3^h*(n+1) :=(Nat.mul_le_mul_left _ (Nat.le_succ _)).trans small
  apply Nat.lt_of_mul_lt_mul_left (a:=1328*2^(next p h))
  calc
    _ = (M*1328)*(2^h*(2^a*u)) :=by rw [cut,pow_add];ring
    _ ≤ (M*1328)*(3^h*(n+1)) :=Nat.mul_le_mul_left _ shrink
    _ = (M*3^h)*(1328*(n+1)) :=by ring
    _ ≤ (M*3^h)*(p*b) :=Nat.mul_le_mul_left _ start
    _ = (p*M*3^h)*b :=by ring
    _ < _ :=Nat.mul_lt_mul_of_pos_right (price_bound p h) bp

#print axioms affordable
end CollatzConjecture.WalletGapClock
