import Collatz.Community.Ledger.WalletUpperSharpSpine
namespace CollatzConjecture.WalletUpperSharpLower
open WalletUpperSharpSpine (Head)
open WalletSuffixLower (b)
open OriginalEveryH1Clock (higher)
open WalletSuffixKernel (M)
open private floor_power odd_rise hold from Collatz.Community.Ledger.WalletSuffixLower
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 16000
theorem locked {q h d : ℕ} (head : 2^h∣higher q+1) (price : 576*2^d≤6561*M*3^h)
    (k : ℕ) (bound : k≤d) : b q≤M*shortcutStep^[k] (higher q) :=by
  have ratio : 6561*b q≤576*higher q :=by unfold b higher;omega
  by_cases early : k≤h
  · have run:=(pow_dvd_pow 2 early).trans head
    have first : b q≤higher q :=by unfold b higher;omega
    exact (first.trans (odd_rise run)).trans (Nat.le_mul_of_pos_left _ (by decide +kernel : 0<M))
  have keep:=hold (show h≤k by omega) head
  apply Nat.le_of_mul_le_mul_left _ (show 0<576*2^k by positivity)
  calc
    _ ≤ (576*2^d)*b q :=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bound))
    _ ≤ (6561*M*3^h)*b q :=Nat.mul_le_mul_right _ price
    _ = (M*3^h)*(6561*b q) :=by ring
    _ ≤ (M*3^h)*(576*higher q) :=Nat.mul_le_mul_left _ ratio
    _ = (576*M)*(3^h*higher q) :=by ring
    _ ≤ (576*M)*(2^k*shortcutStep^[k] (higher q)) :=Nat.mul_le_mul_left _ keep
    _ = _ :=by ring

theorem escape {h d seed w : ℕ} (head : Head h seed w) (hd : h≤d) (price : 576*2^d≤6561*M*3^h)
    (m : ℕ) (odd : Odd m) (cap : ℕ) : ∃ r<2^cap,∀ n,let q:=seed+2^d*m*(r+2^cap*n)
      ∀ j,j≤cap→b q≤M*shortcutStep^[j] (9*b q-1) :=by
  obtain ⟨s,os,form⟩:=PhysicalRectangleTransfer.affine (higher seed) (6561*m) d d ((show Odd (6561:ℕ) by decide).mul odd) le_rfl
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (shortcutStep^[d] (higher seed)+1) s cap os
  refine ⟨r,rb,?_⟩
  intro n
  let v:=r+2^cap*n
  let q:=seed+2^d*m*v
  have value : higher q=higher seed+2^d*(6561*m)*v :=by unfold higher;dsimp [q];ring
  have init : 2^h∣higher seed+1 :=by
    refine ⟨9*w,?_⟩
    rw [show 2^h*(9*w)=9*(2^h*w) by ring,←head];unfold higher;ring
  have headRun : 2^h∣higher q+1 :=by
    rw [value,show higher seed+2^d*(6561*m)*v+1=(higher seed+1)+2^d*((6561*m)*v) by ring]
    exact dvd_add init ((pow_dvd_pow 2 hd).trans (dvd_mul_right _ _))
  have suffix : 2^cap∣ shortcutStep^[d] (higher q)+1 :=by
    have tail:=form v;rw [Nat.sub_self,pow_zero,Nat.one_mul] at tail
    refine ⟨u+s*n,?_⟩
    rw [value,tail,←all n];dsimp [v];ring
  change ∀j,j≤cap→b q≤M*shortcutStep^[j] (9*b q-1)
  intro j lim
  by_cases early : j≤6
  · have enough : 2^j≤M :=(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) early).trans (by decide +kernel : (2:ℕ)^6≤M)
    have large : b q≤9*b q-1 :=by unfold b;omega
    exact (large.trans (floor_power j _)).trans (Nat.mul_le_mul_right _ enough)
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le (show 6≤j by omega)
  rw [show j=k+6 by omega,Function.iterate_add_apply,show shortcutStep^[6] (9*b q-1)=higher q from (OriginalEveryH1Clock.six q).2]
  by_cases inside : k≤d
  · exact locked headRun price k inside
  obtain ⟨g,eg⟩:=Nat.exists_eq_add_of_le (show d≤k by omega)
  have run:=(pow_dvd_pow 2 (show g≤cap by omega)).trans suffix
  have rise:=odd_rise run
  rw [show k=g+d by omega,Function.iterate_add_apply]
  exact (locked headRun price d le_rfl).trans (Nat.mul_le_mul_left M rise)
#print axioms escape
end CollatzConjecture.WalletUpperSharpLower
