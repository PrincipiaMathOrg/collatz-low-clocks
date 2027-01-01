import Collatz.Community.Ledger.OriginalInverseAdaptiveRootNow

namespace CollatzConjecture.OriginalInverseBandClockNow
open PureIntegerRelayTail (a B)
set_option maxHeartbeats 4000000

private theorem strict_pow {a b : ℕ} (h : a < b) (n : ℕ) (hn : 0 < n) :
    a^n < b^n := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : a^k ≤ b^k := Nat.pow_le_pow_left h.le _
    have bp : 0 < b^k := Nat.pow_pos (by omega)
    calc
      _ = a^k*a := pow_succ _ _
      _ ≤ b^k*a := Nat.mul_le_mul_right _ hk
      _ < b^k*b := Nat.mul_lt_mul_of_pos_left h bp
      _ = _ := (pow_succ _ _).symm

/-- Padding by whole six-periods preserves the root mod9 and prevents
the minimal cash-certified odd stretch from overshooting the band. -/
theorem pad (q o K x m0 : ℕ) (hm : m0 ≤ 5) (root : 9 ∣ 2^m0*x+1) :
    ∃ m : ℕ, m0 ≤ m ∧ 2*(q+o+1) ≤ K+m ∧
      K+m ≤ max (K+5) (2*(q+o+1)+5) ∧ 9 ∣ 2^m*x+1 := by
  let A := 2*(q+o+1)
  let j := (A-(K+m0)+5)/6
  let m := m0+6*j
  have hpow : ∀ j : ℕ, (2:ℕ)^(6*j)%9=1 := by
    intro v
    induction v with
    | zero => decide
    | succ k ih =>
      rw [show 6*(k+1)=6*k+6 by omega,pow_add,Nat.mul_mod,ih]
      decide
  have h : (2:ℕ)^m*x%9=2^m0*x%9 := by
    dsimp [m]
    rw [pow_add,show (2:ℕ)^m0*2^(6*j)*x=(2^m0*x)*2^(6*j) by ring,
      Nat.mul_mod,hpow,mul_one,Nat.mod_mod]
  refine ⟨m,by dsimp [m];omega,by dsimp [m,j,A];omega,?_ ,?_⟩
  · dsimp [m,j,A]
    by_cases hh : K+m0 ≤ 2*(q+o+1)
    · exact le_trans (by omega : K+(m0+6*((2*(q+o+1)-(K+m0)+5)/6)) ≤ 2*(q+o+1)+5)
        (le_max_right _ _)
    · exact le_trans (by omega : K+(m0+6*((2*(q+o+1)-(K+m0)+5)/6)) ≤ K+5)
        (le_max_left _ _)
  · apply Nat.dvd_of_mod_eq_zero
    have hroot := Nat.mod_eq_zero_of_dvd root
    rw [Nat.add_mod,h,←Nat.add_mod]
    exact hroot

theorem slope_cash (n q o F d : ℕ)
    (ratio : 31*n+84*(q+o) ≥ 53*(F+d+7)) :
    (2:ℕ)^(n+F+d+7) ≤ 3^(n+q+o) := by
  have ec : 53*(n+F+d+7) ≤ 84*(n+q+o) := by omega
  have hp : (2:ℕ)^(53*(n+F+d+7)) ≤ 2^(84*(n+q+o)) :=
    Nat.pow_le_pow_right (by decide) ec
  have h3 : (2:ℕ)^(84*(n+q+o)) ≤ 3^(53*(n+q+o)) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have hall := hp.trans h3
  rw [show 53*(n+F+d+7)=(n+F+d+7)*53 by omega,
    show 53*(n+q+o)=(n+q+o)*53 by omega,pow_mul,pow_mul] at hall
  by_contra! bad
  exact (not_lt_of_ge hall) (strict_pow bad 53 (by decide))

/-- Least n >=2 with the actual slope cash threshold.
The padding guarantees that n-1 fails even at n=2. -/
theorem minimal (q o F d N : ℕ) (hF : 2*(q+o+1) ≤ F) (hN : 2 ≤ N)
    (cashN : (2:ℕ)^(N+F+d+7) ≤ 3^(N+q+o)) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧
      (2:ℕ)^(n+F+d+7) ≤ 3^(n+q+o) ∧
      2*3^(n+q+o) < 3*2^(n+F+d+7) := by
  let P : ℕ → Prop := fun n => 2 ≤ n ∧ (2:ℕ)^(n+F+d+7) ≤ 3^(n+q+o)
  have ex : ∃ n,P n := ⟨N,hN,cashN⟩
  let n := Nat.find ex
  obtain ⟨hn,hcash⟩ := Nat.find_spec ex
  have cap : n ≤ N := Nat.find_min' ex ⟨hN,cashN⟩
  have fail1 : (3:ℕ)^(1+q+o) < 2^(1+F+d+7) := calc
    _ ≤ 4^(1+q+o) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(q+o+1)) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul]
      congr 1 <;> omega
    _ < _ := by
      have h : (2:ℕ)^(2*(q+o+1)+1) ≤ 2^(1+F+d+7) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at h
      have hp := Nat.two_pow_pos (2*(q+o+1))
      omega
  have fail : (3:ℕ)^(n-1+q+o) < 2^(n-1+F+d+7) := by
    by_cases htwo : n=2
    · simpa [htwo] using fail1
    · by_contra! bad
      have hlt : n-1 < Nat.find ex := by change n-1 < n;omega
      have notP := Nat.find_min ex hlt
      exact notP ⟨by omega,bad⟩
  refine ⟨n,hn,cap,hcash,?_⟩
  have a1 : (3:ℕ)^(n+q+o)=3^(n-1+q+o)*3 := by
    rw [←pow_succ,show n-1+q+o+1=n+q+o by omega]
  have a2 : (2:ℕ)^(n+F+d+7)=2^(n-1+F+d+7)*2 := by
    rw [←pow_succ,show n-1+F+d+7+1=n+F+d+7 by omega]
  rw [a1,a2]
  omega

theorem clock_head (t H I d : ℕ) (origin : 3^H ≤ t)
    (cash : (2:ℕ)^(I+d) ≤ 3^H) :
    I < a t ∧ 16 < B t ∧ 8*2^d*2^I ≤ B t := by
  have h3 : (3:ℕ)^H ≤ 2^(2*H) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hi : I+d ≤ 2*H := by
    by_contra! bad
    have hp : (2:ℕ)^(2*H+1) ≤ 2^(I+d) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hp
    have pos := Nat.two_pow_pos (2*H)
    have leq := cash.trans h3
    omega
  have hp3 : ∀ j : ℕ, j+1 ≤ (3:ℕ)^j := by
    intro j
    induction j with
    | zero => decide
    | succ k ih => rw [pow_succ];omega
  have hh := hp3 H
  have ha : I+d+5 ≤ a t := by unfold a;omega
  have hpow : (2:ℕ)^(I+d+5) ≤ 2^a t :=
    Nat.pow_le_pow_right (by decide) ha
  rw [pow_add (2:ℕ) (I+d) 5] at hpow
  norm_num at hpow
  have p := Nat.two_pow_pos (I+d)
  have ep : (8:ℕ)*2^d*2^I=8*2^(I+d) := by rw [pow_add];ring
  have hb : (2:ℕ)^a t ≥ 32 := by omega
  refine ⟨by omega,by unfold B;omega,?_⟩
  rw [ep]
  unfold B
  omega

#print axioms pad
#print axioms slope_cash
#print axioms minimal
#print axioms clock_head
end CollatzConjecture.OriginalInverseBandClockNow
