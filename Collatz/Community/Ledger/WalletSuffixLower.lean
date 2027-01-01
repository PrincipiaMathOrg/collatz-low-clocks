import Collatz.Community.Ledger.WalletSuffixKernel
import Collatz.Community.Ledger.OriginalEveryH1Clock
import Collatz.Ledger.ProtectedShortcutClocks
namespace CollatzConjecture.WalletSuffixLower
open WalletSuffixKernel (M)
open OriginalEveryH1Clock (lower)
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 16000
def b (q : ℕ):=82+576*q
private theorem floor_power (k n : ℕ) : n≤2^k*shortcutStep^[k] n :=by
  have z:=shortcutSlope_mul_le_shortcutIterate k n
  rw [shortcutSlope_eq_three_pow] at z
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans z
private theorem odd_power {k n : ℕ} (run : 2^k∣n+1) : 3^k*n≤2^k*shortcutStep^[k] n :=by
  have eq:=shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one run)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at eq
  have le:=Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) k
  omega
private theorem odd_rise {k n : ℕ} (run : 2^k∣n+1) : n ≤ shortcutStep^[k] n :=by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) k)).trans (odd_power run)
private theorem hold {k h n : ℕ} (hk : h≤k) (run : 2^h∣n+1) :
    3^h*n≤2^k*shortcutStep^[k] n :=by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le hk
  have tail:=Nat.mul_le_mul_left (2^h) (floor_power s (shortcutStep^[h] n))
  calc
    _ ≤ _ :=odd_power run
    _ ≤ _ :=tail
    _ = _ :=by rw [pow_add,show h+s=s+h by omega,Function.iterate_add_apply];ring

theorem locked {q h d : ℕ} (head : 2^h∣lower q+1) (price : 576*2^d≤729*M*3^h)
    (k : ℕ) (bound : k≤d) : b q≤M*shortcutStep^[k] (lower q) :=by
  have ratio : 729*b q≤576*lower q :=by unfold b lower;omega
  by_cases early : k≤h
  · have run:=(pow_dvd_pow 2 early).trans head
    have start : b q≤lower q :=by unfold b lower;omega
    exact (start.trans (odd_rise run)).trans (Nat.le_mul_of_pos_left _ (by decide +kernel : 0<M))
  have keep:=hold ((show h≤k by omega)) head
  apply Nat.le_of_mul_le_mul_left _ (show 0<576*2^k by positivity)
  calc
    _ ≤ (576*2^d)*b q :=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bound))
    _ ≤ (729*M*3^h)*b q :=Nat.mul_le_mul_right _ price
    _ = (M*3^h)*(729*b q) :=by ring
    _ ≤ (M*3^h)*(576*lower q) :=Nat.mul_le_mul_left _ ratio
    _ = (576*M)*(3^h*lower q) :=by ring
    _ ≤ (576*M)*(2^k*shortcutStep^[k] (lower q)) :=Nat.mul_le_mul_left _ keep
    _ = _ :=by ring

theorem worst (h : ℕ) : ∃ seed<2^h,∀ n,2^h∣lower (seed+2^h*n)+1 :=by
  obtain ⟨r,rt,u,all⟩:=WalletSuffixKernel.residue 108 729 h (by decide)
  exact ⟨r,rt,fun n=>⟨u+729*n,by rw [←all n];unfold lower;ring⟩⟩

theorem extend (d seed m : ℕ) (odd : Odd m) (cap : ℕ)
    (blocked : ∀ v k,k≤d→b (seed+2^d*m*v)≤M*shortcutStep^[k] (lower (seed+2^d*m*v))) :
    ∃ offset<2^cap,∀ n,let q:=seed+2^d*m*(offset+2^cap*n)
      ∀ j,j≤cap→b q≤M*shortcutStep^[j] (b q) :=by
  obtain ⟨s,os,form⟩:=PhysicalRectangleTransfer.affine (lower seed) (729*m) d d ((show Odd (729:ℕ) by decide).mul odd) le_rfl
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (shortcutStep^[d] (lower seed)+1) s cap os
  refine ⟨r,rb,?_⟩
  intro n
  let v:=r+2^cap*n
  let q:=seed+2^d*m*v
  have value : lower q=lower seed+2^d*(729*m)*v :=by unfold lower;dsimp [q];ring
  have suffix : 2^cap∣ shortcutStep^[d] (lower q)+1 :=by
    have tail:=form v
    rw [Nat.sub_self,pow_zero,Nat.one_mul] at tail
    refine ⟨u+s*n,?_⟩
    rw [value,tail,←all n];dsimp [v];ring
  change ∀ j,j≤cap→b q≤M*shortcutStep^[j] (b q)
  intro j lim
  by_cases early : j≤6
  · have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) early
    have enough : 2^j≤M :=p.trans (by decide +kernel : (2:ℕ)^6≤M)
    exact (floor_power j (b q)).trans (Nat.mul_le_mul_right _ enough)
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le (show 6≤j by omega)
  rw [show j=k+6 by omega,Function.iterate_add_apply,show shortcutStep^[6] (b q)=lower q from (OriginalEveryH1Clock.six q).1]
  by_cases inside : k≤d
  · exact blocked v k inside
  obtain ⟨w,eqw⟩:=Nat.exists_eq_add_of_le (show d≤k by omega)
  have run:=(pow_dvd_pow 2 (show w≤cap by omega)).trans suffix
  have rise:=odd_rise run
  rw [show k=w+d by omega,Function.iterate_add_apply]
  exact (blocked v d le_rfl).trans (Nat.mul_le_mul_left M rise)
theorem escape (h d seed m : ℕ) (odd : Odd m) (initial : 2^h∣lower seed+1)
    (hd : h≤d) (price : 576*2^d≤729*M*3^h) (cap : ℕ) :
    ∃ offset<2^cap,∀ n,let q:=seed+2^d*m*(offset+2^cap*n)
      ∀ j,j≤cap→b q≤M*shortcutStep^[j] (b q) :=by
  apply extend d seed m odd cap
  intro v k early
  let q:=seed+2^d*m*v
  have value : lower q=lower seed+2^d*(729*m)*v :=by unfold lower;dsimp [q];ring
  have add : 2^h∣2^d*((729*m)*v) :=(pow_dvd_pow 2 hd).trans (dvd_mul_right (2^d) ((729*m)*v))
  have headRun : 2^h∣lower q+1 :=by
    rw [value,show lower seed+2^d*(729*m)*v+1=(lower seed+1)+2^d*((729*m)*v) by ring]
    exact dvd_add initial add
  exact locked headRun price k early
#print axioms worst
#print axioms escape
end CollatzConjecture.WalletSuffixLower
