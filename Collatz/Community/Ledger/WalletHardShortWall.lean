import Collatz.Community.Ledger.WalletHardEntireWall
namespace CollatzConjecture.WalletHardShortWall
open WalletHardSharpSpine (Head a hi)
open Lower16DutyEndpoints (b)
open WalletSuffixKernel (M)
open private odd_rise floor_power from Collatz.Community.Ledger.WalletSuffixLower
set_option maxHeartbeats 500000
theorem early {h t w e : ℕ} (head : Head h t w) (two : 2≤h) (cheap : e≤2080) :
    ∀ i≤h+50+e,b t≤M*shortcutStep^[i] (9*b t-1) :=by
  obtain ⟨H,eq⟩:=Nat.exists_eq_add_of_le two
  have shape : Head (H+2) t w:=(show h=H+2 by omega) ▸ head
  have first:=WalletHardEntireWall.small_wall shape
  have coef : 2^50*2^e≤M :=by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 50+e≤2130 by omega)).trans OriginalEvenIntervalPrice.magnitude.2.2.1
  intro i cap
  by_cases inside : i≤h+50
  · exact (first i (by omega)).trans (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans coef))
  obtain ⟨k,ek⟩:=Nat.exists_eq_add_of_le (show h+50 ≤ i by omega)
  have ksmall : k≤e:=by omega
  let n:=shortcutStep^[h+50] (9*b t-1)
  have floor:=floor_power k n
  have cost : 2^50*2^k≤M :=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ksmall)).trans coef
  have add : shortcutStep^[i] (9*b t-1)=shortcutStep^[k] n :=by rw [show i=k+(h+50) by omega,Function.iterate_add_apply]
  rw [add]
  calc
    _ ≤ 2^50*n :=first _ (by omega)
    _ ≤ 2^50*(2^k*shortcutStep^[k] n) :=Nat.mul_le_mul_left _ floor
    _ = (2^50*2^k)*shortcutStep^[k] n :=by rw [Nat.mul_assoc]
    _ ≤ _ :=Nat.mul_le_mul_right _ cost
theorem escape {h e seed w : ℕ} (head : Head h seed w) (two : 2≤h) (cheap : e≤2080)
    (m : ℕ) (odd : Odd m) (cap : ℕ) :
    ∃ r<2^cap,∀ n,let t:=seed+2^(h+e)*m*(r+2^cap*n)
      ∀ i≤cap,b t≤M*shortcutStep^[i] (9*b t-1) :=by
  let d:=h+e
  obtain ⟨s,os,form⟩:=PhysicalRectangleTransfer.affine (hi seed) (3^46*m) d d ((show Odd (3^46:ℕ) by decide +kernel).mul odd) le_rfl
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (shortcutStep^[d] (hi seed)+1) s cap os
  refine ⟨r,rb,?_⟩
  intro n
  let v:=r+2^cap*n
  let t:=seed+2^d*m*v
  have value : hi t=hi seed+2^d*(3^46*m)*v :=by
    have sh : hi (seed+2^d*m*v)=hi seed+3^46*(2^d*m*v) :=by dsimp [hi,Lower16DutyEndpoints.X];omega
    dsimp [t];rw [sh];ring
  have nh : Head h t (w+3^44*2^e*m*v) :=by
    unfold Head at head ⊢;dsimp [t,d];rw [WalletHardSharpSpine.affine,head,pow_add];ring
  have tailRun : 2^cap∣ shortcutStep^[d] (hi t)+1 :=by
    have tail:=form v;rw [Nat.sub_self,pow_zero,Nat.one_mul] at tail
    refine ⟨u+s*n,?_⟩
    rw [value,tail,←all n];dsimp [v];ring
  change ∀ i≤cap,b t≤M*shortcutStep^[i] (9*b t-1)
  intro i capi
  by_cases inside : i≤d+50
  · exact early nh two cheap i (by dsimp [d] at inside;omega)
  obtain ⟨k,ek⟩:=Nat.exists_eq_add_of_le (show d+50 ≤ i by omega)
  have run:=(pow_dvd_pow 2 (show k≤cap by omega)).trans tailRun
  have add : shortcutStep^[i] (9*b t-1)=shortcutStep^[k] (shortcutStep^[d] (hi t)) :=by
    rw [show i=k+(d+50) by omega,Function.iterate_add_apply (m:=k) (n:=d+50),Function.iterate_add_apply (m:=d) (n:=50),Lower16DutyEndpoints.upper]
    rfl
  have orig:=early nh two cheap (d+50) (by dsimp [d];omega)
  rw [Function.iterate_add_apply,Lower16DutyEndpoints.upper] at orig
  rw [add];exact orig.trans (Nat.mul_le_mul_left M (odd_rise run))
#print axioms early
#print axioms escape
end CollatzConjecture.WalletHardShortWall
