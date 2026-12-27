import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CollatzConjecture.QuadraticClockCycle

open Function

/-- Necessary arithmetic consequences of the punctured quadratic Walsh spectrum.
    The two alternatives are the large-register estimate and the small-register
    common slice-rank formula, expressed on the actual period's odd proportion. -/
def WalshProfile (q n : ℕ) : Prop :=
  (∃ M : ℕ, 127 ≤ M ∧
    (4*M*(2*q-n) ≤ (M+5)*n ∨ (M-1)*n ≤ 2*M*(2*q-n))) ∨
  ∃ r s j : ℕ, 1 ≤ r ∧ r ≤ 6 ∧ j ≤ 2^r-1 ∧
    (2*q-n)*((2^r-1)*2^s) = j*n

/-- Raw arithmetic of the full quadratic sum after deleting one slice, together
    with the common polar rank of the clock-variable slices. For M=2^r−1 and
    b=2q−n, the first clause says Mb/n differs from 0 or (M+1)/2^s by at most 1. -/
def WalshCounts (r q n : ℕ) : Prop :=
  let M := 2^r-1
  let b := 2*q-n
  ((M*b ≤ n) ∨ ∃ s : ℕ, 2^s*(M*b-n) ≤ (M+1)*n ∧
    (M+1)*n ≤ 2^s*(M*b+n)) ∧
    ∃ s j : ℕ, j ≤ M ∧ b*(M*2^s)=j*n

private theorem profile_of_counts {r q n : ℕ} (hr : 0<r) (raw : WalshCounts r q n) :
    WalshProfile q n := by
  let M := 2^r-1
  let b := 2*q-n
  obtain ⟨full,s,j,hj,eq⟩ := raw
  by_cases small : r≤6
  · exact Or.inr ⟨r,s,j,hr,small,hj,eq⟩
  · have hM : 127≤M := by
      have pow : 128≤2^r := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 7≤r by omega)
      dsimp [M]; omega
    refine Or.inl ⟨M,hM,?_⟩
    change 4*M*b≤(M+5)*n ∨ (M-1)*n≤2*M*b
    rcases full with zero | ⟨j,lo,hi⟩
    · change M*b≤n at zero
      exact Or.inl (by nlinarith)
    · change 2^j*(M*b-n)≤(M+1)*n at lo
      change (M+1)*n≤2^j*(M*b+n) at hi
      by_cases little : j≤1
      · right
        have a : 2^j≤2 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) little
        have x := hi.trans (Nat.mul_le_mul_right (M*b+n) a)
        have e : M-1+1=M := by omega
        have y := congrArg (fun z : ℕ => z*n) e
        nlinarith only [x,y]
      · left
        have a : 4≤2^j := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤j by omega)
        have x := (Nat.mul_le_mul_right (M*b-n) a).trans lo
        have y : M*b≤M*b-n+n := by omega
        nlinarith only [x,y]

private theorem no_band {q n : ℕ} (_hn : 0<n) (lo : 33*n<127*(2*q-n))
    (hi : 42*(2*q-n)<11*n) (h : WalshProfile q n) : False := by
  let b := 2*q-n
  change 33*n<127*b at lo
  change 42*b<11*n at hi
  rcases h with ⟨M, hM, h | h⟩ | ⟨r,s,j,hr,hR,hj,eq⟩
  · change 4*M*b ≤ (M+5)*n at h
    have A := Nat.mul_lt_mul_of_pos_left lo (show 0<4*M by omega)
    have B := Nat.mul_le_mul_right n (show 127*(M+5)≤132*M by omega)
    nlinarith only [A, B, h]
  · change (M-1)*n ≤ 2*M*b at h
    have A := Nat.mul_lt_mul_of_pos_left hi (show 0<M by omega)
    have B := Nat.mul_le_mul_right n (show 11*M≤21*(M-1) by omega)
    nlinarith only [A, B, h]
  · let m := 2^r-1
    have hm : 0 < m := by dsimp [m]; have := Nat.one_lt_two_pow (n:=r) (by omega); omega
    change b*(m*2^s)=j*n at eq
    change j ≤ m at hj
    have hlo : 33*(m*2^s)<127*j := by
      have h1 := Nat.mul_lt_mul_of_pos_right lo (show 0 < m*2^s by positivity)
      apply Nat.lt_of_mul_lt_mul_right (a:=n)
      nlinarith only [h1, eq]
    have hhi : 42*j<11*(m*2^s) := by
      have h1 := Nat.mul_lt_mul_of_pos_right hi (show 0 < m*2^s by positivity)
      apply Nat.lt_of_mul_lt_mul_right (a:=n)
      nlinarith only [h1, eq]
    have small : s≤1 := by
      by_contra! hs
      have four : 4≤2^s := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
      have prod := Nat.mul_le_mul_left m four
      omega
    dsimp [m] at hlo hhi
    interval_cases r <;> interval_cases s <;> norm_num at hlo hhi <;> omega

/-- If a period has the ordinary product bounds and the quadratic frequency
    profile, its positive minimum cannot exceed 189. -/
theorem cutoff {μ n q : ℕ} (hn : 0<n) (hq : 0<q)
    (prodLo : 3^q < 2^n) (prodHi : 2^n*μ^q ≤ (3*μ+1)^q)
    (walsh : WalshProfile q n) : μ≤189 := by
  by_contra! hμ
  have ratio : (2:ℚ)^n ≤ (571/190:ℚ)^q := by
    have c : (2:ℚ)^n / 1 ≤ ((3*(μ:ℚ)+1)/(μ:ℚ))^q := by
      rw [div_one, div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast prodHi
    have hmin : (190:ℚ) ≤ μ := by exact_mod_cast hμ
    have edge : (3*(μ:ℚ)+1)/(μ:ℚ) ≤ (571/190:ℚ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    simpa only [div_one] using c.trans (pow_le_pow_left₀ (by positivity) edge q)
  have a : 80*n < 127*q := by
    have h1 := pow_le_pow_left₀ (by positivity : 0≤(2:ℚ)^n) ratio 80
    have h2 : ((571/190:ℚ)^q)^80 < (2:ℚ)^(127*q) := by
      calc
        _ = ((571/190:ℚ)^80)^q := by rw [← pow_mul, ← pow_mul, Nat.mul_comm q 80]
        _ < ((2:ℚ)^127)^q := pow_lt_pow_left₀ (by norm_num) (by positivity) (Nat.ne_of_gt hq)
        _ = _ := (pow_mul _ _ _).symm
    rw [←pow_mul, Nat.mul_comm n 80] at h1
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp (h1.trans_lt h2)
  have b : 84*q < 53*n := by
    have h1 := Nat.pow_lt_pow_left (by decide : 2^84 < 3^53) (Nat.ne_of_gt hq)
    have h2 := Nat.pow_le_pow_left (Nat.le_of_lt prodLo) 53
    rw [←pow_mul, ←pow_mul] at h1 h2
    rw [Nat.mul_comm q 53, Nat.mul_comm n 53] at h2
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h1.trans_le h2)
  exact no_band hn (by omega) (by omega) walsh

private def reachesWithin : ℕ → ℕ → Bool
  | 0,n => n==1
  | k+1,n => n==1 || reachesWithin k (shortcutStep n)

private theorem reachesWithin_sound {k n : ℕ} (h : reachesWithin k n = true) :
    ∃ i ≤ k, shortcutStep^[i] n = 1 := by
  induction k generalizing n with
  | zero =>
    exact ⟨0, by omega, by simpa [reachesWithin] using h⟩
  | succ k ih =>
    simp only [reachesWithin, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i+1,by omega,by simpa only [iterate_succ_apply] using e⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table : ∀ i : Fin 190, i.val=0 ∨ reachesWithin 79 i.val=true := by decide

/-- Exact shortcut convergence of the whole range used in the cutoff. -/
theorem small_reaches {μ : ℕ} (hp : 0<μ) (hm : μ≤189) :
    ∃ k ≤ 79, shortcutStep^[k] μ = 1 := by
  rcases table ⟨μ,by omega⟩ with h | h
  · exact False.elim ((Nat.ne_of_gt hp) h)
  · exact reachesWithin_sound h

/-- The number of odd departures in the first k actual shortcut steps. -/
def oddCount : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => if Even x then oddCount k (shortcutStep x) else oddCount k (shortcutStep x)+1

private theorem bounds (k x μ : ℕ) (min : ∀ i<k, μ ≤ shortcutStep^[i] x) :
    3^(oddCount k x)*x + oddCount k x ≤ 2^k*(shortcutStep^[k] x) ∧
    2^k*μ^(oddCount k x)*(shortcutStep^[k] x) ≤ (3*μ+1)^(oddCount k x)*x := by
  induction k generalizing x with
  | zero => simp [oddCount]
  | succ k ih =>
    let y := shortcutStep x
    have tail : ∀ i<k, μ ≤ shortcutStep^[i] y := by
      intro i hi
      exact (iterate_succ_apply shortcutStep i x) ▸ min (i+1) (by omega)
    obtain ⟨h₁,h₂⟩ := ih y tail
    let q := oddCount k y
    let z := shortcutStep^[k] y
    change 3^q*y+q≤2^k*z at h₁
    change 2^k*μ^q*z≤(3*μ+1)^q*y at h₂
    have hμ : μ≤x := by simpa using min 0 (by omega)
    by_cases e : Even x
    · have hy : y*2=x := by dsimp [y,shortcutStep]; rw [ite_eq_left e]; rw [Nat.even_iff] at e; omega
      simp only [oddCount, ite_eq_left e, iterate_succ_apply, pow_succ]
      change 3^q*x+q ≤ 2^k*2*z ∧ 2^k*2*μ^q*z ≤ (3*μ+1)^q*x
      rw [←hy]
      constructor <;> nlinarith only [h₁,h₂]
    · have hy : y*2=3*x+1 := by dsimp [y,shortcutStep]; rw [ite_eq_right e]; rw [Nat.even_iff] at e; omega
      simp only [oddCount, ite_eq_right e, iterate_succ_apply]
      change 3^(q+1)*x+(q+1) ≤ 2^(k+1)*z ∧ 2^(k+1)*μ^(q+1)*z ≤ (3*μ+1)^(q+1)*x
      have hstep : 2*μ*y ≤ (3*μ+1)*x := by
        have := Nat.mul_le_mul_left μ (le_of_eq hy)
        nlinarith only [this,hμ]
      have hscale := Nat.mul_le_mul_left (2*μ) h₂
      have hup := Nat.mul_le_mul_left ((3*μ+1)^q) hstep
      have hform := congrArg (fun a : ℕ => 3^q*a) hy
      have hp : 0<3^q := by positivity
      simp only [pow_succ]
      constructor <;> nlinarith only [h₁,hscale,hup,hform,hp]

/-- A closed physical shortcut lap at its positive minimum, with the stated
    Walsh profile, reaches one. No cycle-product inequality is assumed. -/
theorem physical {μ n : ℕ} (hp : 0<μ) (hn : 0<n) (close : shortcutStep^[n] μ=μ)
    (min : ∀ i<n, μ ≤ shortcutStep^[i] μ) (w : WalshProfile (oddCount n μ) n) :
    μ≤189 ∧ ∃ k≤79, shortcutStep^[k] μ=1 := by
  obtain ⟨lo,hi⟩ := bounds n μ μ min
  rw [close] at lo hi
  have hi' : 2^n*μ^(oddCount n μ) ≤ (3*μ+1)^(oddCount n μ) :=
    Nat.le_of_mul_le_mul_right hi hp
  have hq : 0<oddCount n μ := by
    by_contra! hz
    have zero : oddCount n μ=0 := by omega
    simp only [zero, pow_zero, mul_one] at hi'
    have htwo : 1<2^n := Nat.one_lt_two_pow (by omega)
    omega
  have lo' : 3^(oddCount n μ)<2^n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=μ)
    omega
  have cap := cutoff hn hq lo' hi' w
  exact ⟨cap,small_reaches hp cap⟩

/-- Physical cycle result using only the raw Walsh-arithmetic interface. -/
theorem of_counts {r μ n : ℕ} (hr : 0<r) (hp : 0<μ) (hn : 0<n)
    (close : shortcutStep^[n] μ=μ) (min : ∀ i<n, μ ≤ shortcutStep^[i] μ)
    (w : WalshCounts r (oddCount n μ) n) :
    μ≤189 ∧ ∃ k≤79, shortcutStep^[k] μ=1 :=
  physical hp hn close min (profile_of_counts hr w)

/-- The minimum of a positive physical cycle satisfying the raw profile is one. -/
theorem minimum_eq_one {r μ n : ℕ} (hr : 0<r) (hp : 0<μ) (hn : 0<n)
    (close : shortcutStep^[n] μ=μ) (min : ∀ i<n, μ ≤ shortcutStep^[i] μ)
    (w : WalshCounts r (oddCount n μ) n) : μ=1 := by
  have all (k : ℕ) : μ ≤ shortcutStep^[k] μ := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases lt : k<n
      · exact min k lt
      · have eq : shortcutStep^[k] μ=shortcutStep^[k-n] μ := by
          calc
            _ = shortcutStep^[(k-n)+n] μ := congrArg (fun j : ℕ => shortcutStep^[j] μ) (by omega)
            _ = _ := by rw [iterate_add_apply, close]
        rw [eq]
        exact ih (k-n) (by omega)
  obtain ⟨_,k,_,hit⟩ := of_counts hr hp hn close min w
  have h := all k
  rw [hit] at h
  omega

end CollatzConjecture.QuadraticClockCycle
