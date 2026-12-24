import Collatz.Community.Ledger.WalletFaultOrbitFloor
import Collatz.Ledger.ShortcutDrift
namespace CollatzConjecture.WalletFaultReciprocals
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
open Finset Filter

noncomputable def corrected (c i:ℕ):ℝ := 2^i*(T^[i] c:ℝ)/3^(O i c)
noncomputable def potential (c i:ℕ):ℝ :=
  1/(T^[i] c:ℝ)+6/(c:ℝ)*(corrected c i-c)

theorem lower (c i:ℕ):(c:ℝ)≤corrected c i:=by
  unfold corrected
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  exact_mod_cast WalletFaultOrbitFloor.mass i c

theorem positive {c:ℕ} (hc:0<c) (i:ℕ):0<T^[i] c:=by
  induction i with
  | zero=>exact hc
  | succ i ih=>
    rw [Function.iterate_succ_apply']
    simp only [shortcutStep,Nat.even_iff]
    split <;> omega

private theorem odd_cost {c z M M':ℝ} (hc:0<c) (hz:0<z) (le:c≤M)
    (eq:M'=M+M/(3*z)):2/z≤6/c*(M'-M):=by
  rw [eq];field_simp; nlinarith

theorem one_step {c:ℕ} (hc:0<c) (i:ℕ):
    1/(T^[i] c:ℝ)+potential c i≤potential c (i+1):=by
  let z:=T^[i] c
  have zpos:0<(z:ℝ):=Nat.cast_pos.mpr (positive hc i)
  have cpos:0<(c:ℝ):=by exact_mod_cast hc
  have nxt:T^[i+1] c=T z:=by rw [Function.iterate_succ_apply']
  have npos:0<(T z:ℝ):=by rw [←nxt];exact_mod_cast positive hc (i+1)
  by_cases e:Even z
  · have dbl:2*(T z:ℝ)=z:=by
      have n:2*T z=z:=by simp [shortcutStep,e];rw [Nat.even_iff] at e;omega
      exact_mod_cast n
    have cnt:O (i+1) c=O i c:=by rw [shortcutOddCount_add];change _+O 1 z=_;simp [shortcutOddCount,e]
    have fee:corrected c (i+1)=corrected c i:=by
      unfold corrected;rw [cnt,nxt,pow_succ]
      change _=2^i*(z:ℝ)/_
      rw [mul_assoc,dbl]
    have reciprocal:1/(z:ℝ)+1/z=1/(T z:ℝ):=by field_simp <;> linarith
    unfold potential;rw [fee,nxt]
    change 1/(z:ℝ)+(1/z+_ )≤_
    linarith
  · have dbl:2*(T z:ℝ)=3*z+1:=by
      have n:2*T z=3*z+1:=by simp [shortcutStep,e];rw [Nat.even_iff] at e;omega
      exact_mod_cast n
    have cnt:O (i+1) c=O i c+1:=by rw [shortcutOddCount_add];change _+O 1 z=_;simp [shortcutOddCount,e]
    have fee:corrected c (i+1)=corrected c i+corrected c i/(3*(z:ℝ)):=by
      unfold corrected;rw [cnt,nxt,pow_succ,pow_succ]
      change _=2^i*(z:ℝ)/_+2^i*(z:ℝ)/_/(3*z)
      rw [mul_assoc,dbl];field_simp <;> ring
    have enough:=odd_cost cpos zpos (lower c i) fee
    have nonneg:0≤1/(T z:ℝ):=by positivity
    unfold potential;rw [nxt]
    change 1/(z:ℝ)+(1/z+_)≤_
    have id:6/(c:ℝ)*(corrected c (i+1)-corrected c i)=
      6/c*(corrected c (i+1)-c)-6/c*(corrected c i-c):=by ring
    rw [id] at enough
    have split:2/(z:ℝ)=1/z+1/z:=by ring
    rw [split] at enough
    linarith

theorem partial_sum {c:ℕ} (hc:0<c) (n:ℕ):
    ∑ i ∈ range n, 1/(T^[i] c:ℝ) ≤ potential c n-1/c:=by
  induction n with
  | zero=>simp [potential,corrected,shortcutOddCount]
  | succ n ih=>rw [sum_range_succ];linarith [one_step hc n]

theorem summable {c:ℕ} (hc:0<c) {M:ℝ} (all:∀i,corrected c i≤M):
    Summable (fun i:ℕ=>1/(T^[i] c:ℝ)):=by
  apply summable_of_sum_range_le (c:=1+6/(c:ℝ)*(M-c)) (fun _=>by positivity)
  intro n
  have min:1≤(T^[n] c:ℝ):=by exact_mod_cast positive hc n
  have inv_le:1/(T^[n] c:ℝ)≤1:=(div_le_one (by linarith)).mpr min
  have f:=mul_le_mul_of_nonneg_left (sub_le_sub_right (all n) (c:ℝ)) (by positivity:0≤6/(c:ℝ))
  have hi:=partial_sum hc n
  unfold potential at hi
  linarith [show 0≤1/(c:ℝ) by positivity]

#print axioms partial_sum
#print axioms summable
end CollatzConjecture.WalletFaultReciprocals
