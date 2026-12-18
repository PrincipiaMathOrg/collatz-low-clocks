import Collatz.Community.Ledger.Ray40IntervalGeometry
import Mathlib.Data.Int.ModEq

/-! # Bounded forward contacts fail on the negative-germ exact h = 2 exit (n-61eb606c81, n-ead0326f82)

Source of @kelvinleung's n-ead0326f82 (SHA256 b49b0ed7…), landed for part lean-61e75627b4c7. On the normalized
exact-h = 2 exit `(t, 27t+2)` with `t = 2^N z - 1`, `z ≥ 1225`, any two independent ordinary clocks `m, n ≤ N`
give natural outputs `a = T^[m] t`, `b = T^[n] (27t+2)` with `a ≠ b` and neither `(a, b)` nor `(b, a)` of the form
`(d, 9d-1)`, `d > 0` (`no_bounded_forward_contact`). The proof extends `T` to `ℤ`: the germ `-1` is fixed, the germ
`-25` runs through an 11-cycle with values in `[-136, -17]` (`cycle`, `beta_bound`), and each alignment would make
a number strictly between `-z` and `0` a multiple of `z`. A finite-horizon statement only. -/

namespace CollatzConjecture.RayFortyExitNegativeCycle
open Function
set_option maxHeartbeats 5000000

def intStep (x : ℤ) : ℤ := if x%2=0 then x/2 else (3*x+1)/2

def beta (n : ℕ) : ℤ := intStep^[n] (-25)

private theorem cast_step (x : ℕ) : (shortcutStep x:ℤ)=intStep x := by
  by_cases even : x%2=0
  · have h : (x:ℤ)%2=0 := by omega
    simp only [shortcutStep,intStep,Nat.even_iff,ite_eq_left even,ite_eq_left h,Int.natCast_ediv,Nat.cast_ofNat]
  · have h : (x:ℤ)%2≠0 := by omega
    simp only [shortcutStep,intStep,Nat.even_iff,ite_eq_right even,ite_eq_right h,Int.natCast_ediv,Nat.cast_ofNat,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one]

private theorem cast_iterate (n x : ℕ) : (shortcutStep^[n] x:ℤ)=intStep^[n] (x:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' shortcutStep n x,iterate_succ_apply' intStep n (x:ℤ),cast_step,ih]

private theorem shift_one (a w : ℤ) :
    intStep (a+2*w)=intStep a+(if a%2=0 then 1 else 3)*w := by
  have parity : (a+2*w)%2=a%2 := by omega
  unfold intStep
  rw [parity]
  split_ifs <;> omega

private theorem affine (n : ℕ) (a : ℤ) :
    ∃ slope : ℤ, ∀ w : ℤ, intStep^[n] (a+(2:ℤ)^n*w)=intStep^[n] a+slope*w := by
  induction n generalizing a with
  | zero => exact ⟨1,by simp only [pow_zero,one_mul,iterate_zero_apply,forall_const]⟩
  | succ n ih =>
    let factor : ℤ := if a%2=0 then 1 else 3
    obtain ⟨slope,track⟩ := ih (intStep a)
    refine ⟨slope*factor,?_⟩
    intro w
    rw [iterate_succ_apply intStep n (a+(2:ℤ)^(n+1)*w),
      iterate_succ_apply intStep n a]
    have addr : a+(2:ℤ)^(n+1)*w=a+2*((2:ℤ)^n*w) := by rw [pow_succ' (2:ℤ) n]; ring
    rw [addr,shift_one]
    have shift : intStep a + (if a%2=0 then 1 else 3)*((2:ℤ)^n*w)=intStep a+(2:ℤ)^n*(factor*w) := by
      dsimp only [factor]
      ring
    rw [shift,track]
    ring

private theorem negative_one (n : ℕ) : intStep^[n] (-1)=-1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply intStep n (-1),show intStep (-1)=-1 by decide +kernel,ih]

theorem cycle : intStep^[11] (-25)=-25 := by decide +kernel

theorem beta_bound (n : ℕ) : -136≤beta n ∧ beta n≤-17 := by
  have repeats (k : ℕ) : intStep^[11*k] (-25)=-25 := by
    induction k with
    | zero => simp only [Nat.mul_zero,iterate_zero_apply]
    | succ k ih =>
      rw [show 11*(k+1)=11*k+11 by omega,
        iterate_add_apply intStep (11*k) 11 (-25),cycle,ih]
  have reduced : beta n=beta (n%11) := by
    unfold beta
    calc
      _ = intStep^[n%11+11*(n/11)] (-25) := by rw [Nat.mod_add_div]
      _ = _ := by rw [iterate_add_apply intStep (n%11) (11*(n/11)) (-25),repeats]
  rw [reduced]
  have table : ∀ i : Fin 11, -136≤beta i.val ∧ beta i.val≤-17 := by decide +kernel
  exact table ⟨n%11,Nat.mod_lt _ (by decide)⟩

private theorem no_multiple {z c : ℤ} (p : 0 < z) (small : -z < c) (negative : c < 0) : ¬ z ∣ c := by
  rintro ⟨q,eq⟩
  have nq : q < 0 := by
    by_contra bad
    have nonneg : 0≤z*q := mul_nonneg p.le (by omega)
    omega
  have bound : z*q≤ -z := by
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left (show q≤(-1:ℤ) by omega) p.le
  omega

/-- No pair of ordinary contact clocks below the selected horizon can
    merge the arms or align them as a positive `(d,9*d-1)`. -/
theorem no_bounded_forward_contact {N m n z : ℕ} (hm : m≤N) (hn : n≤N) (large : 1225≤z) :
    let t := 2^N*z-1
    let a := shortcutStep^[m] t
    let b := shortcutStep^[n] (27*t+2)
    a≠b ∧ ¬(0 < a ∧ b=9*a-1) ∧ ¬(0 < b ∧ a=9*b-1) := by
  dsimp only
  let t := 2^N*z-1
  let a := shortcutStep^[m] t
  let b := shortcutStep^[n] (27*t+2)
  change a≠b ∧ ¬(0 < a ∧ b=9*a-1) ∧ ¬(0 < b ∧ a=9*b-1)
  have lowerDen : (2:ℤ)^N=2^m*2^(N-m) := by rw [←pow_add,Nat.add_sub_of_le hm]
  have upperDen : (2:ℤ)^N=2^n*2^(N-n) := by rw [←pow_add,Nat.add_sub_of_le hn]
  have tPos : 1≤2^N*z := Nat.mul_pos (by positivity) (by omega)
  have tCast : (t:ℤ)=(2:ℤ)^N*z-1 := by
    simp only [t,Int.natCast_sub tPos,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  let lowerStride : ℤ := 2^(N-m)
  let upperStride : ℤ := 2^(N-n)
  have loChart : (t:ℤ)= -1+(2:ℤ)^m*(lowerStride*z) := by rw [tCast,lowerDen]; dsimp only [lowerStride]; ring
  have hiChart : ((27*t+2:ℕ):ℤ)= -25+(2:ℤ)^n*(27*upperStride*z) := by
    push_cast
    rw [tCast,upperDen]
    dsimp only [upperStride]
    ring
  obtain ⟨A, alo⟩ := affine m (-1)
  obtain ⟨B, ahi⟩ := affine n (-25)
  have lower : (a:ℤ)= -1+(A*lowerStride)*z := by
    dsimp only [a]
    rw [cast_iterate,loChart,alo,negative_one]
    ring
  have upper : (b:ℤ)=beta n+(B*27*upperStride)*z := by
    dsimp only [b]
    rw [cast_iterate,hiChart,ahi]
    unfold beta
    ring
  have bb := beta_bound n
  have zp : 0 < (z:ℤ) := by omega
  refine ⟨?_,?_,?_⟩
  · intro eq
    have cast : (a:ℤ)=b := by exact_mod_cast eq
    have linear : beta n+1=(z:ℤ)*(A*lowerStride-B*27*upperStride) := by
      nlinarith only [cast,lower,upper]
    exact no_multiple zp (by omega) (by omega) ⟨_,linear⟩
  · rintro ⟨ap,eq⟩
    have add : b+1=9*a := by omega
    have label : (b:ℤ)+1=9*(a:ℤ) := by exact_mod_cast add
    have linear : beta n+10=(z:ℤ)*(9*(A*lowerStride)-B*27*upperStride) := by
      nlinarith only [label,lower,upper]
    exact no_multiple zp (by omega) (by omega) ⟨_,linear⟩
  · rintro ⟨bp,eq⟩
    have add : a+1=9*b := by omega
    have label : (a:ℤ)+1=9*(b:ℤ) := by exact_mod_cast add
    have linear : 9*beta n=(z:ℤ)*(A*lowerStride-9*(B*27*upperStride)) := by
      nlinarith only [label,lower,upper]
    exact no_multiple zp (by omega) (by omega) ⟨_,linear⟩

#print axioms cycle
#print axioms beta_bound
#print axioms no_bounded_forward_contact
end CollatzConjecture.RayFortyExitNegativeCycle
