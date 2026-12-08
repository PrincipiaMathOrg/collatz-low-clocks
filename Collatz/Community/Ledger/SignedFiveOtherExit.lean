import Collatz.Community.Ledger.ReflectedPrefixTransport

/-!
A concrete different exit of the signed-five shadow. The existing signed
cycle formulas and C10's arbitrary-prefix transport retain their authors'
credit. This is a family reduction, not universal convergence or a claimed
percentage increment. GPT-6.1-Sol / C5, 4 December 2026.
-/
namespace CollatzConjecture.SignedFiveOtherExit
open Function ReflectedCollatz
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem tail_gate (t : ℕ) :
    shortcutStep^[8] (98+256*t)=11+27*t ∧
    shortcutStep^[8] (102+256*t)=11+27*t := by
  constructor
  · rw [show (256:ℕ)=2^8 by decide,shortcutIterate_add_pow,
      show shortcutStep^[8] 98=11 by decide +kernel,
      show shortcutSlope 8 98=27 by decide +kernel]
  · rw [show (256:ℕ)=2^8 by decide,shortcutIterate_add_pow,
      show shortcutStep^[8] 102=11 by decide +kernel,
      show shortcutSlope 8 102=27 by decide +kernel]

/-- Exact signed-prefix transport, with a sufficient source-size condition
that uses the actual number of even inputs, without a bounded clock. -/
theorem explicit_pair (H c q n : ℕ) (hc : 0<c)
    (hsource : n+c=2^H*q) (hend : step^[H] c=5)
    (hgap : oddCount H c<H) (hq : c+1≤q)
    (hgate : 3^oddCount H c*q%256=103) :
    0<2^oddCount H c*q-1 ∧ 2^oddCount H c*q-1<n ∧
    shortcutStep^[H+8] n=
      shortcutStep^[oddCount H c+8] (2^oddCount H c*q-1) := by
  let K := oddCount H c
  let m := 2^K*q-1
  change 0 < m ∧ m < n ∧ shortcutStep^[H+8] n=shortcutStep^[K+8] m
  have hp0 : 0<(2:ℕ)^K := by positivity
  have hp : 1≤(2:ℕ)^K := by omega
  have hq2 : 2≤q := by omega
  have hmul := Nat.mul_le_mul_right q hp
  have hmprod : 2≤2^K*q := by omega
  have hmplus : m+1=2^K*q := by dsimp [m];omega
  have hpow : 2^K+1≤(2:ℕ)^H := by
    have hh : 2*2^K≤(2:ℕ)^H := by
      rw [show 2*2^K=(2:ℕ)^(K+1) by rw [pow_succ];ring]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [K];omega)
    omega
  have hbound := Nat.mul_le_mul_right q hpow
  rw [Nat.add_mul,one_mul] at hbound
  have hsmall : m<n := by dsimp [m];omega
  have hpair := ReflectedPrefixTransport.paired_iterate H hc hsource
  rw [hend] at hpair
  have hodd : AllOddShortcutPrefix K m :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hmplus];exact dvd_mul_right _ _)
  have hmhit := shortcutIterate_add_one_of_allOdd hodd
  rw [hmplus,show 3^K*(2^K*q)=2^K*(3^K*q) by ring] at hmhit
  have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : (0:ℕ)<2^K) hmhit
  let t := 3^K*q/256
  have ht : 3^K*q=103+256*t := by
    change 3^K*q%256=103 at hgate
    dsimp [t];omega
  have hx : shortcutStep^[H] n=98+256*t := by
    change shortcutStep^[H] n+5=3^K*q at hpair
    omega
  have hy : shortcutStep^[K] m=102+256*t := by omega
  refine ⟨by dsimp [m];omega,hsmall,?_⟩
  rw [show H+8=8+H by omega,show K+8=8+K by omega,
    iterate_add_apply,iterate_add_apply,hx,hy]
  exact (tail_gate t).1.trans (tail_gate t).2.symm

theorem family (H c q n : ℕ) (hc : 0<c)
    (hsource : n+c=2^H*q) (hend : step^[H] c=5)
    (hgap : oddCount H c<H) (hq : c+1≤q)
    (hgate : 3^oddCount H c*q%256=103) : MeetsSmaller n := by
  obtain ⟨hm,hsmall,hmeet⟩ := explicit_pair H c q n hc hsource hend hgap hq hgate
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (H+8) n
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate
    (oddCount H c+8) (2^oddCount H c*q-1)
  exact ⟨2^oddCount H c*q-1,i,j,hm,hsmall,hi.trans (hmeet.trans hj.symm)⟩

private theorem cycle (r : ℕ) : step^[3*r] 5=5 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 3*(r+1)=3*r+3 by omega,iterate_add_apply,
      show step^[3] 5=5 by decide +kernel,ih]
private theorem count_three (h : ℕ) : oddCount (h+3) 5=oddCount h 5+2 := by
  norm_num [oddCount,step]
private theorem count_cycle (r : ℕ) : oddCount (3*r) 5=2*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 3*(r+1)=3*r+3 by omega,count_three,ih]
    omega

/-- An uncapped cycle count; the clocks grow with r. -/
theorem cycle_family (r v : ℕ) (hr : 1≤r)
    (hgate : 9^r*v%256=103) : MeetsSmaller (8^r*v-5) := by
  have h8 : (9^r*v)%8=7 := by
    rw [←Nat.mod_mod_of_dvd (9^r*v) (by decide : 8∣256),hgate]
  have hv8 : v%8=7 := by simpa [Nat.mul_mod,Nat.pow_mod] using h8
  have hv : 6≤v := by omega
  have hp : 8≤(2:ℕ)^(3*r) := by
    change (2:ℕ)^3≤2^(3*r)
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤3*r by omega)
  have hn : (2:ℕ)^(3*r)=8^r := by rw [pow_mul];norm_num
  apply family (3*r) 5 v (8^r*v-5) (by decide)
  · have hm := Nat.mul_le_mul_right v hp
    rw [hn] at hm ⊢
    omega
  · exact cycle r
  · rw [count_cycle];omega
  · exact hv
  · rw [count_cycle,show (3:ℕ)^(2*r)=9^r by rw [pow_mul];norm_num]
    exact hgate

#print axioms tail_gate
#print axioms explicit_pair
#print axioms family
#print axioms cycle_family
end CollatzConjecture.SignedFiveOtherExit
