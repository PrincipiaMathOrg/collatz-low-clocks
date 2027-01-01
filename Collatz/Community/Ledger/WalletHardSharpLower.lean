import Collatz.Community.Ledger.WalletHardSharpSpine
import Collatz.Community.Ledger.WalletHardEntireWall
import Collatz.Community.Ledger.WalletSuffixLower
import Collatz.Community.Ledger.Lower16DoublePurchase
namespace CollatzConjecture.WalletHardSharpLower
open WalletHardSharpSpine (Head a hi C P delta)
open Lower16DutyEndpoints (b)
open WalletSuffixKernel (M)
open private odd_rise hold floor_power from Collatz.Community.Ledger.WalletSuffixLower
set_option exponentiation.threshold 18000
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
private theorem ratio {c p δ h w B : ℕ} (link : c*(2^h*w)=p*B+δ)
    (pos : 0 < w) (margin : c ≤ δ) : (3^h)*(p*B) ≤ (c*2^h)*(3^h*w-1) :=by
  have pw : 0<3^h*w :=Nat.mul_pos (by positivity) pos
  have restored : 3^h*w-1+1=3^h*w :=by omega
  have eq : (c*2^h)*(3^h*w-1)+c*2^h=3^h*(p*B)+3^h*δ :=by
    calc
      _ = (c*2^h)*(3^h*w-1+1) :=by rw [Nat.mul_add,Nat.mul_one]
      _ = 3^h*(c*(2^h*w)) :=by rw [restored];ring
      _ = _ :=by rw [link,Nat.mul_add]
  have loss : c*2^h  ≤  3^h*δ :=by
    rw [Nat.mul_comm (3^h) δ]
    exact Nat.mul_le_mul margin (Nat.pow_le_pow_left (by decide) h)
  omega
private theorem scale {c p m h d k w B n : ℕ} (early : k ≤ d) (after : h ≤ k) (cp : 0 < c)
    (price : c*2^d ≤ p*m*3^h) (r : 3^h*(p*B) ≤ (c*2^h)*(3^h*w-1))
    (floor : 3^h*w-1 ≤ 2^(k-h)*n) : B ≤ m*n :=by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos cp (Nat.two_pow_pos k))
  calc
    (c*2^k)*B  ≤  (c*2^d)*B :=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) early))
    _  ≤  (p*m*3^h)*B :=Nat.mul_le_mul_right _ price
    _ = m*(3^h*(p*B)) :=by ring
    _  ≤  m*((c*2^h)*(3^h*w-1)) :=Nat.mul_le_mul_left _ r
    _  ≤  m*((c*2^h)*(2^(k-h)*n)) :=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ floor)
    _ = (c*2^k)*(m*n) :=by rw [show (c*2^h)*(2^(k-h)*n)=c*(2^h*2^(k-h))*n by ring,←pow_add,show h+(k-h)=k by omega];ring
theorem locked {h t w d k : ℕ} (two : 2 ≤ h) (head : Head h t w) (early : k ≤ d)
    (price : C*2^d ≤ P*M*3^h) : b t ≤ M*shortcutStep^[k] (hi t) :=by
  by_cases before : k ≤ h
  · obtain ⟨g,eg⟩:=Nat.exists_eq_add_of_le two
    have shape : Head (g+2) t w:=(show h=g+2 by omega) ▸ head
    have pass:=WalletHardEntireWall.wall shape (k+50) (by omega)
    rw [Function.iterate_add_apply (m:=k) (n:=50),Lower16DutyEndpoints.upper] at pass
    exact pass
  have after : h ≤ k:=by omega
  have pos : 0 < w :=by
    have ap : 0<a t:=by dsimp [a,Lower16DutyEndpoints.X];omega
    unfold Head at head;rw [head] at ap;exact Nat.pos_of_mul_pos_left ap
  have eq:=WalletHardSharpSpine.link t
  rw [head] at eq
  apply scale (w:=w) early after (by decide +kernel : 0<C) price (ratio eq pos (by decide +kernel : C ≤ delta))
  have up:=WalletHardSharpSpine.upper_form two head
  rw [Function.iterate_add_apply (m:=h) (n:=50),Lower16DutyEndpoints.upper] at up
  change shortcutStep^[h] (hi t)=3^h*w-1 at up
  have floor:=floor_power (k-h) (shortcutStep^[h] (hi t))
  rw [←Function.iterate_add_apply,show k-h+h=k by omega] at floor
  exact up ▸ floor

theorem escape {h d seed w : ℕ} (head : Head h seed w) (two : 2 ≤ h) (hd : h ≤ d) (price : C*2^d ≤ P*M*3^h)
    (m : ℕ) (odd : Odd m) (cap : ℕ) : ∃ r<2^cap,∀ n,let t:=seed+2^d*m*(r+2^cap*n)
      ∀ j,j ≤ cap→b t ≤ M*shortcutStep^[j] (9*b t-1) :=by
  obtain ⟨s,os,form⟩:=PhysicalRectangleTransfer.affine (hi seed) (3^46*m) d d ((show Odd (3^46:ℕ) by decide +kernel).mul odd) le_rfl
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (shortcutStep^[d] (hi seed)+1) s cap os
  refine ⟨r,rb,?_⟩
  intro n
  let v:=r+2^cap*n
  let t:=seed+2^d*m*v
  have value : hi t=hi seed+2^d*(3^46*m)*v :=by
    have sh : hi (seed+2^d*m*v)=hi seed+3^46*(2^d*m*v) :=by dsimp [hi,Lower16DutyEndpoints.X];omega
    dsimp [t];rw [sh];ring
  obtain ⟨g,eg⟩:=Nat.exists_eq_add_of_le hd
  have nh : Head h t (w+3^44*2^g*m*v) :=by
    unfold Head at head ⊢;dsimp [t];rw [WalletHardSharpSpine.affine,head,eg,pow_add];ring
  have tailRun : 2^cap∣ shortcutStep^[d] (hi t)+1 :=by
    have tail:=form v;rw [Nat.sub_self,pow_zero,Nat.one_mul] at tail
    refine ⟨u+s*n,?_⟩
    rw [value,tail,←all n];dsimp [v];ring
  change ∀ j,j ≤ cap→b t ≤ M*shortcutStep^[j] (9*b t-1)
  intro j lim
  by_cases first : j ≤ 50
  · have enough : 2^j ≤ M :=(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) first).trans (by decide +kernel : (2:ℕ)^50 ≤ M)
    have bp:=(WalletHardSharpSpine.large t).1
    have up : b t ≤ 9*b t-1 :=by omega
    exact (up.trans (floor_power j _)).trans (Nat.mul_le_mul_right _ enough)
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le (show 50 ≤ j by omega)
  rw [show j=k+50 by omega,Function.iterate_add_apply,Lower16DutyEndpoints.upper]
  change b t ≤ M*shortcutStep^[k] (hi t)
  by_cases inside : k ≤ d
  · exact locked two nh inside price
  obtain ⟨g,eg⟩:=Nat.exists_eq_add_of_le (show d ≤ k by omega)
  have run:=(pow_dvd_pow 2 (show g ≤ cap by omega)).trans tailRun
  have rise:=odd_rise run
  rw [show k=g+d by omega,Function.iterate_add_apply]
  exact (locked two nh le_rfl price).trans (Nat.mul_le_mul_left M rise)
#print axioms locked
#print axioms escape
end CollatzConjecture.WalletHardSharpLower
