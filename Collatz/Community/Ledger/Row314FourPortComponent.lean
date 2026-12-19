import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases

namespace CollatzConjecture.Row314FourPortComponent.TernaryLog

/-- The first nonzero ternary digit in the standard period is always one. -/
theorem period_form (n : ℕ) : ∃ w : ℕ, 2^(2*3^n)=1+3^(n+1)*(1+3*w) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let q := 3^n
    let v := 1+3*w
    refine ⟨w+q*v^2+q^2*v^3,?_⟩
    rw [pow_succ (3:ℕ) n,←Nat.mul_assoc,pow_mul,hw,pow_succ (3:ℕ) (n+1),pow_succ (3:ℕ) n]
    dsimp [v,q]
    ring

private theorem periods (n j : ℕ) :
    2^((2*3^n)*j) ≡ 1+3^(n+1)*j [MOD 3*3^(n+1)] := by
  let b := 3^(n+1)
  obtain ⟨w,hw⟩ := period_form n
  have gen : 2^(2*3^n) ≡ 1+b [MOD 3*b] := by
    have id : 2^(2*3^n)=(1+b)+(3*b)*w := by rw [hw]; dsimp [b]; ring
    rw [id]
    simp [Nat.ModEq]
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    change 2^((2*3^n)*(j+1)) ≡ 1+b*(j+1) [MOD 3*b]
    rw [Nat.mul_succ,pow_add]
    apply (ih.mul gen).trans
    have id : (1+b*j)*(1+b)=(1+b*(j+1))+(3*b)*(3^n*j) := by
      dsimp [b]
      rw [pow_succ]
      ring
    change (1+b*j)*(1+b) ≡ 1+b*(j+1) [MOD 3*b]
    rw [id]
    simp [Nat.ModEq]

private theorem digit (x z : ℤ) (unit : x%3≠0) :
    ∃ j : ℕ, ∃ w : ℤ, z-x*(j:ℤ)=3*w := by
  by_cases zero : z%3=0
  · exact ⟨0,z/3,by simp; omega⟩
  · by_cases eq : z%3=x%3
    · exact ⟨1,z/3-x/3,by simp; omega⟩
    · by_cases xu : x%3=1
      · have zu : z%3=2 := by omega
        exact ⟨2,z/3-2*(x/3),by push_cast; omega⟩
      · have xx : x%3=2 := by omega
        have zz : z%3=1 := by omega
        exact ⟨2,z/3-2*(x/3)-1,by push_cast; omega⟩

/-- Every ternary unit has a base-two discrete logarithm at every positive ternary precision. -/
theorem exists_log (a n : ℕ) (unit : a%3≠0) :
    ∃ h : ℕ, 2^h ≡ a [MOD 3^(n+1)] := by
  induction n with
  | zero =>
    by_cases one : a%3=1
    · exact ⟨0,by change 1=a%3; omega⟩
    · exact ⟨1,by change 2=a%3; omega⟩
  | succ n ih =>
    obtain ⟨h,pre⟩ := ih
    let b := 3^(n+1)
    let x := 2^h
    change x ≡ a [MOD b] at pre
    have divides : 3 ∣ b := ⟨3^n,by dsimp [b]; rw [pow_succ]; ac_rfl⟩
    have xunit := pre.of_dvd divides
    change x%3=a%3 at xunit
    have iz : (x:ℤ)%3≠0 := by omega
    obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp pre
    obtain ⟨j,w,hw⟩ := digit (x:ℤ) z iz
    refine ⟨h+(2*3^n)*j,?_⟩
    rw [show 3^(n+1+1)=3*b by dsimp [b]; rw [pow_succ (3:ℕ) (n+1)]; ac_rfl,pow_add]
    apply ((periods n j).mul_left x).trans
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨w,?_⟩
    change (a:ℤ)-↑(x*(1+b*j))=↑(3*b)*w
    push_cast
    calc (a:ℤ)-(x:ℤ)*(1+(b:ℤ)*(j:ℤ))=((a:ℤ)-(x:ℤ))-(b:ℤ)*((x:ℤ)*(j:ℤ)) := by ring
         _ = (b:ℤ)*(z-(x:ℤ)*(j:ℤ)) := by rw [hz]; ring
         _ = _ := by rw [hw]; ring

/-- Add multiples of a certified period to obtain arbitrarily large exponents. -/
theorem cofinal_exponents (a n bound : ℕ) (unit : a%3≠0) :
    ∃ h : ℕ, bound≤h ∧ 2^h ≡ a [MOD 3^(n+1)] := by
  obtain ⟨h,hit⟩ := exists_log a n unit
  obtain ⟨w,hw⟩ := period_form n
  have per : 2^(2*3^n) ≡ 1 [MOD 3^(n+1)] := by rw [hw]; simp [Nat.ModEq]
  have shift := hit.mul (per.pow bound)
  refine ⟨h+(2*3^n)*bound,?_,?_⟩
  · have enough : bound ≤ (2*3^n)*bound := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · simpa only [pow_add,pow_mul,one_pow,mul_one] using shift

#print axioms cofinal_exponents
end CollatzConjecture.Row314FourPortComponent.TernaryLog

namespace CollatzConjecture.Row314FourPortComponent

/-- A ternary-unit affine endpoint takes values cofinally among the doublings of
any prescribed ternary unit. This allows ternary precision zero. -/
theorem place (A y v R : ℕ) (hA : A % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    ∃ s k : ℕ, R < k ∧ A + 3^v * k = 2^s * y := by
  obtain ⟨h, _, ehy⟩ := TernaryLog.cofinal_exponents y v 0 hy
  obtain ⟨l, hl, ehA⟩ :=
    TernaryLog.cofinal_exponents A v (h + (A + 3^v * R)) hA
  let s := l - h
  have hsum : s + h = l := by dsimp [s]; omega
  have hmod : 2^s * y ≡ A [MOD 3^(v+1)] := by
    apply (ehy.symm.mul_left (2^s)).trans
    rwa [← pow_add, hsum]
  have hpow : 3^v ∣ 3^(v+1) := ⟨3, pow_succ 3 v⟩
  have hp : 0 < y := by omega
  have hlen : A + 3^v * R ≤ s := by dsimp [s]; omega
  have hgt : A + 3^v * R < 2^s * y :=
    lt_of_le_of_lt hlen ((Nat.lt_two_pow_self (n := s)).trans_le
      (Nat.le_mul_of_pos_right _ hp))
  have hle : A ≤ 2^s * y := by omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hle).mp (hmod.symm.of_dvd hpow)
  refine ⟨s, k, ?_, hk.symm⟩
  by_contra! hsmall
  have hmult := Nat.mul_le_mul_left (3^v) hsmall
  omega

private theorem halve (s y : ℕ) : shortcutStep^[s] (2^s*y) = y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show 2^s * 2 * y = 2 * (2^s * y) by ring]
    simpa [shortcutStep, even_two_mul] using ih

/-- On one cofinal parameter each port of a synchronized chart reaches the
same prescribed unit at the very same clock. -/
theorem synchronized {ι : Type*} (port : ι → ℕ → ℕ) (H A v : ℕ)
    (chart : ∀ i k, shortcutStep^[H] (port i k) = A + 3^v * k)
    (hA : A % 3 ≠ 0) (y R : ℕ) (hy : y % 3 ≠ 0) :
    ∃ s k : ℕ, R < k ∧ ∀ i, shortcutStep^[s+H] (port i k) = y := by
  obtain ⟨s,k,hk,eq⟩ := place A y v R hA hy
  refine ⟨s,k,hk,?_⟩
  intro i
  rw [Function.iterate_add_apply, chart, eq, halve]

/-- For any odd input the common endpoint may be chosen to be its first
shortcut iterate, including when the original odd input is divisible by 3. -/
theorem odd_input {ι : Type*} (port : ι → ℕ → ℕ) (H A v : ℕ)
    (chart : ∀ i k, shortcutStep^[H] (port i k) = A + 3^v * k)
    (hA : A % 3 ≠ 0) (x R : ℕ) (odd : x % 2 = 1) :
    ∃ s k : ℕ, R < k ∧ ∀ i, shortcutStep^[s+H] (port i k) = shortcutStep x := by
  apply synchronized port H A v chart hA (shortcutStep x) R
  have ne : ¬ Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep, ite_eq_right ne]
  omega

/-- Four successive physical gates on a single height-one progression. -/
def port (i : Fin 4) (k : ℕ) : ℕ :=
  (fun n : ℕ => 9*n-1)^[i.val] (82+576*(5760+2^30*k))

private theorem translate (a s k : ℕ) (hit : shortcutStep^[36] a = 505037)
    (slope : shortcutSlope 36 a * s = 3^23) :
    shortcutStep^[36] (a+2^36*(s*k)) = 505037+3^23*k := by
  rw [shortcutIterate_add_pow, hit, ← Nat.mul_assoc, slope]

private theorem port0 (k : ℕ) :
    shortcutStep^[36] (port 0 k) = 505037+3^23*k := by
  have start : port 0 k = 3317842+2^36*(9*k) := by
    change (82+576*(5760+1073741824*k)) = 3317842+68719476736*(9*k)
    omega
  rw [start]
  exact translate 3317842 9 k (by decide +kernel) (by decide +kernel)

private theorem port1 (k : ℕ) :
    shortcutStep^[36] (port 1 k) = 505037+3^23*k := by
  have start : port 1 k = 29860577+2^36*(81*k) := by
    change (9*(82+576*(5760+1073741824*k))-1) = 29860577+68719476736*(81*k)
    omega
  rw [start]
  exact translate 29860577 81 k (by decide +kernel) (by decide +kernel)

private theorem port2 (k : ℕ) :
    shortcutStep^[36] (port 2 k) = 505037+3^23*k := by
  have start : port 2 k = 268745192+2^36*(729*k) := by
    change (9*(9*(82+576*(5760+1073741824*k))-1)-1) = 268745192+68719476736*(729*k)
    omega
  rw [start]
  exact translate 268745192 729 k (by decide +kernel) (by decide +kernel)

private theorem port3 (k : ℕ) :
    shortcutStep^[36] (port 3 k) = 505037+3^23*k := by
  have start : port 3 k = 2418706727+2^36*(6561*k) := by
    change (9*(9*(9*(82+576*(5760+1073741824*k))-1)-1)-1) = 2418706727+68719476736*(6561*k)
    omega
  rw [start]
  exact translate 2418706727 6561 k (by decide +kernel) (by decide +kernel)

/-- All four physical gates have the same affine endpoint at clock 36. -/
theorem physical_chart (i : Fin 4) (k : ℕ) :
    shortcutStep^[36] (port i k) = 505037+3^23*k := by
  fin_cases i
  · exact port0 k
  · exact port1 k
  · exact port2 k
  · exact port3 k

/-- The four gates enter the ordinary component of every odd input at one common
shortcut clock, at arbitrarily large parameters on the displayed progression. -/
theorem cofinal_four (x R : ℕ) (odd : x % 2 = 1) :
    ∃ s k : ℕ, R < k ∧ ∀ i : Fin 4,
      shortcutStep^[s+36] (port i k) = shortcutStep x :=
  odd_input port 36 505037 23 physical_chart (by decide) x R odd

#print axioms place
#print axioms synchronized
#print axioms odd_input
#print axioms physical_chart
#print axioms cofinal_four
end CollatzConjecture.Row314FourPortComponent
