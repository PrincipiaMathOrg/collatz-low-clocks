import Collatz.Community.Ledger.Lower16DutyCutoff
import Collatz.Community.Ledger.PhysicalRectangleTransfer
import Collatz.Community.Ledger.Lower16AdjacentProgressions
namespace CollatzConjecture.WalletSuffixKernel
open OriginalEvenIntervalPrice (actualRate)
open private crt from Collatz.Community.Ledger.Lower16AdjacentProgressions
set_option exponentiation.threshold 15000
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
abbrev M:=actualRate*196609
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

private theorem step (n : ℕ) : 2*(shortcutStep n+1)≤3*(n+1) :=by
  unfold shortcutStep;split_ifs <;> omega
theorem growth (h n : ℕ) : 2^h*(shortcutStep^[h] n+1)≤3^h*(n+1) :=by
  induction h with
  | zero =>simp
  | succ h ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_succ]
    calc
      _ = 2^h*(2*(shortcutStep (shortcutStep^[h] n)+1)) :=by ring
      _ ≤ 2^h*(3*(shortcutStep^[h] n+1)) :=Nat.mul_le_mul_left _ (step _)
      _ = 3*(2^h*(shortcutStep^[h] n+1)) :=by ring
      _ ≤ 3*(3^h*(n+1)) :=Nat.mul_le_mul_left 3 ih
      _ = _ :=by ring
theorem affordable {p n b h a u : ℕ} (bp : 0<b) (start : 1328*(n+1)≤p*b)
    (cut : next p h=h+a) (shape : shortcutStep^[h] n=2^a*u) : M*u<b :=by
  have small:=growth h n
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

theorem residue (c s a : ℕ) (odd : Odd s) :
    ∃ r<2^a,∃ u,∀ n,c+s*(r+2^a*n)=2^a*(u+s*n) :=by
  let p:=2^a
  have pp : 0<p :=by dsimp [p];positivity
  obtain ⟨o,k,eq⟩:=crt (odd.coprime_two_right.pow_right a) odd.pos pp c 0
  rw [Nat.zero_add] at eq
  have m : o%p ≡ o [MOD p] :=by change (o%p)%p=o%p;rw [Nat.mod_mod]
  have m' := (m.mul_left s).add_left c
  rw [eq] at m'
  have z : (c+s*(o%p))%p=0 :=by
    calc
      _ = (p*k)%p :=m'
      _ = _ :=by simp
  obtain ⟨u,hu⟩:=Nat.dvd_of_mod_eq_zero z
  refine ⟨o%p,Nat.mod_lt _ pp,u,?_⟩
  intro n
  calc
    _ = (c+s*(o%p))+s*2^a*n :=by ring
    _ = _ :=by rw [hu];dsimp [p];ring

theorem force (c s h a : ℕ) (odd : Odd s) :
    ∃ r<2^a,∀ n,∃ u,shortcutStep^[h] (c+2^h*s*(r+2^a*n))=2^a*u :=by
  obtain ⟨m,om,form⟩:=PhysicalRectangleTransfer.affine c s h h odd le_rfl
  have step : ∀ v,shortcutStep^[h] (c+2^h*s*v)=shortcutStep^[h] c+m*v :=by
    simpa only [Nat.sub_self,pow_zero,Nat.one_mul] using form
  obtain ⟨r,rb,u,all⟩:=residue (shortcutStep^[h] c) m a om
  exact ⟨r,rb,fun n=>⟨u+m*n,(step _).trans (all n)⟩⟩
#print axioms affordable
#print axioms force
end CollatzConjecture.WalletSuffixKernel
