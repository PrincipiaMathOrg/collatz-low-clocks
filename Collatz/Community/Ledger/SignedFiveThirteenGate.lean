import Collatz.Community.Ledger.ReflectedPrefixTransport

/-!
An explicit variable-depth family of genuine smaller-start mergers.
Original signed-five/OEE formulas and C10's accepted arbitrary-prefix
transport retain their authors' credit. This is an application, not a
claim of a new technique or universal convergence. No finite floor is used.
GPT-6.1-Sol / C5, 4 December 2026.
-/
namespace CollatzConjecture.SignedFiveThirteenGate
open Function ReflectedCollatz
set_option autoImplicit false
set_option maxHeartbeats 2000000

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

theorem tail_gate (t : ℕ) :
    shortcutStep^[6] (8+64*t)=2+9*t ∧
    shortcutStep^[6] (12+64*t)=2+9*t := by
  constructor
  · rw [show (64:ℕ)=2^6 by decide,shortcutIterate_add_pow,
      show shortcutStep^[6] 8=2 by decide +kernel,
      show shortcutSlope 6 8=9 by decide +kernel]
  · rw [show (64:ℕ)=2^6 by decide,shortcutIterate_add_pow,
      show shortcutStep^[6] 12=2 by decide +kernel,
      show shortcutSlope 6 12=9 by decide +kernel]

/-- Both clocks grow with r. The visitor is positive and strictly smaller;
the same ordinary Collatz orbit connection follows from shortcut transport. -/
theorem explicit_pair (r v : ℕ) (hr : 1≤r) (hv : 0<v)
    (hgate : 9^r*v%64=13) :
    0<2^(2*r)*v-1 ∧ 2^(2*r)*v-1<2^(3*r)*v-5 ∧
    shortcutStep^[3*r+6] (2^(3*r)*v-5)=
      shortcutStep^[2*r+6] (2^(2*r)*v-1) := by
  have h8 : (9^r*v)%8=5 := by
    rw [←Nat.mod_mod_of_dvd (9^r*v) (by decide : 8∣64),hgate]
  have hv8 : v%8=5 := by simpa [Nat.mul_mod,Nat.pow_mod] using h8
  have hv5 : 5≤v := by omega
  have hp2 : 2≤(2:ℕ)^r := by
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hr
  have hp4 : 4≤(2:ℕ)^(2*r) := by
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤2*r by omega)
  have hm20 : 20≤2^(2*r)*v := by nlinarith only [hp4,hv5]
  have hpow : 2^(3*r)*v=2^r*(2^(2*r)*v) := by
    rw [show 3*r=r+2*r by omega,pow_add]
    ring
  have hprod := Nat.mul_le_mul_right (2^(2*r)*v) hp2
  have hn40 : 40≤2^(3*r)*v := by rw [hpow];omega
  let n := 2^(3*r)*v-5
  let m := 2^(2*r)*v-1
  have hn : n+5=2^(3*r)*v := by dsimp [n];omega
  have hm : m+1=2^(2*r)*v := by dsimp [m];omega
  have h3 : (3:ℕ)^(2*r)=9^r := by rw [pow_mul];norm_num
  have hforward := ReflectedPrefixTransport.paired_iterate (3*r)
    (c:=5) (x:=n) (q:=v) (by decide) hn
  rw [cycle,count_cycle,h3] at hforward
  have hodd : AllOddShortcutPrefix (2*r) m :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hm];exact dvd_mul_right _ _)
  have hvisitor := shortcutIterate_add_one_of_allOdd hodd
  rw [hm,show 3^(2*r)*(2^(2*r)*v)=2^(2*r)*(3^(2*r)*v) by ring] at hvisitor
  have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : (0:ℕ)<2^(2*r)) hvisitor
  rw [h3] at hcancel
  let t := 9^r*v/64
  have ht : 9^r*v=13+64*t := by dsimp [t];omega
  have hx : shortcutStep^[3*r] n=8+64*t := by omega
  have hy : shortcutStep^[2*r] m=12+64*t := by omega
  have hsmall : m<n := by dsimp [m,n];rw [hpow];omega
  refine ⟨by omega,hsmall,?_⟩
  change shortcutStep^[3*r+6] n=shortcutStep^[2*r+6] m
  rw [show 3*r+6=6+3*r by omega,show 2*r+6=6+2*r by omega,
    iterate_add_apply,iterate_add_apply,hx,hy]
  exact (tail_gate t).1.trans (tail_gate t).2.symm

theorem family (r v : ℕ) (hr : 1≤r) (hv : 0<v)
    (hgate : 9^r*v%64=13) : MeetsSmaller (8^r*v-5) := by
  obtain ⟨hpos,hsmall,hmeet⟩ := explicit_pair r v hr hv hgate
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (3*r+6) (2^(3*r)*v-5)
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate (2*r+6) (2^(2*r)*v-1)
  have hn : (2:ℕ)^(3*r)=8^r := by rw [pow_mul];norm_num
  rw [hn] at hi hsmall hmeet
  exact ⟨2^(2*r)*v-1,i,j,hpos,hsmall,hi.trans (hmeet.trans hj.symm)⟩

#print axioms tail_gate
#print axioms explicit_pair
#print axioms family
end CollatzConjecture.SignedFiveThirteenGate
