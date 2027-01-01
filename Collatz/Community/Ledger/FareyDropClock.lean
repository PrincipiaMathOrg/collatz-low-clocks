import Collatz.Community.Ledger.LiftedLateDescent

/-! Uniform stopping clocks from adjacent rational bounds.
No trajectory list or computational convergence input. -/
namespace CollatzConjecture.FareyDropClock
open Function Q5InversePrefix ProtectedRunReturnAlgebra LiftedLateDescent
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 60000

private theorem next_count (n j : ℕ) :
    odds n (j+1) = if Even (shortcutStep^[j] n) then odds n j else odds n j+1 := by
  rw [odds]

theorem upper_before (N n j : ℕ) (hn : N ≤ n)
    (hl : ∀ i < j, n ≤ shortcutStep^[i] n) :
    (2^j*N^(odds n j))*shortcutStep^[j] n ≤ (3*N+1)^(odds n j)*n := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    specialize ih (fun i hi => hl i (by omega))
    have hs := two_mul_step (shortcutStep^[j] n)
    have hu := hl j (Nat.lt_succ_self j)
    rw [next_count,iterate_succ_apply',pow_succ]
    by_cases hp : Even (shortcutStep^[j] n)
    · rw [ite_eq_left hp] at hs
      rw [ite_eq_left hp]
      calc
        _ = (2^j*N^(odds n j))*(2*shortcutStep (shortcutStep^[j] n)) := by ring
        _ ≤ _ := by rw [hs]; exact ih
    · rw [ite_eq_right hp] at hs
      rw [ite_eq_right hp,pow_succ N,pow_succ (3*N+1)]
      have hc : N*(2*shortcutStep (shortcutStep^[j] n)) ≤
          (3*N+1)*shortcutStep^[j] n := by rw [hs]; nlinarith
      calc
        _ = (2^j*N^(odds n j))*(N*(2*shortcutStep (shortcutStep^[j] n))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hc
        _ = (3*N+1)*((2^j*N^(odds n j))*shortcutStep^[j] n) := by ring
        _ ≤ (3*N+1)*((3*N+1)^(odds n j)*n) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring


theorem paid (N c d i k : ℕ) (hi : 0 < i) (hu : (3*N+1)^d < 2^c*N^d)
    (h : c*k ≤ d*i) : (3*N+1)^k < 2^i*N^k := by
  by_cases hz : k=0
  · subst k
    simpa using (one_lt_pow₀ (by decide : (1:ℕ) < 2) hi.ne')
  have he : ((3*N+1)^k)^d < (2^i*N^k)^d := by
    rw [←pow_mul,mul_comm k d,pow_mul,mul_pow,←pow_mul 2 i,
      mul_comm i d,←pow_mul N k,mul_comm k d,pow_mul N]
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left hu hz)
    rw [mul_pow,←pow_mul 2 c]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)
  by_contra! hge
  exact (not_lt_of_ge (Nat.pow_le_pow_left hge d)) he

/-- A single successful integer price at any time implies a merger.
No bound on the time and no assumption about earlier steps. -/
theorem hit (N c d n i : ℕ) (hN : 0 < N) (hn : N ≤ n) (hi : 0 < i)
    (hu : (3*N+1)^d < 2^c*N^d) (hp : c*odds n i ≤ d*i) :
    MeetsSmaller n := by
  by_contra hno
  have hs : ∀ j, n ≤ shortcutStep^[j] n := by
    intro j
    by_contra! hj
    have hx := lower n j
    have hpos : 0 < shortcutStep^[j] n := by
      have hh : 0 < n := by omega
      by_contra! hz
      rw [show shortcutStep^[j] n=0 by omega,mul_zero] at hx
      exact (not_lt_of_ge hx) (by positivity)
    exact hno (via_target n _ j 0 hpos hj rfl)
  have hh := upper_before N n i hn (fun j _ => hs j)
  have hlt := Nat.mul_lt_mul_of_pos_right (paid N c d i _ hi hu hp) (show 0 < n by omega)
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ (hs i))) (hh.trans_lt hlt)

/-- For neighbours a/b and c/d, the two positive score gaps would
give a positive decomposition i = a u + c v, impossible below a+c. -/
theorem neighbours (a b c d i k : ℕ) (he : b*c=a*d+1)
    (hi : i < a+c) (hp : d*i < c*k) : b*i ≤ a*k := by
  by_contra! hq
  have h1 := Nat.mul_le_mul_left a (show d*i+1 ≤ c*k from hp)
  have h2 := Nat.mul_le_mul_left c (show a*k+1 ≤ b*i from hq)
  have h3 : c*(b*i)=a*(d*i)+i := by
    calc
      _ = b*c*i := by ring
      _ = _ := by rw [he]; ring
  rw [h3] at h2
  nlinarith only [hi,h1,h2]

theorem sharp (N a b c d n H : ℕ) (hN : 0 < N) (hn : N ≤ n)
    (he : b*c=a*d+1) (hb : b ≠ 0) (hl : 2^a ≤ 3^b)
    (hu : (3*N+1)^d < 2^c*N^d) (hH : H < a+c) :
    (∀ i ≤ H, n ≤ shortcutStep^[i] n) ↔
    (∀ i ≤ H, 0 < i → d*i < c*odds n i) := by
  constructor
  · intro hs i hi hip
    by_contra! hp
    have hq := upper_before N n i hn (fun j hj => hs j (hj.le.trans hi))
    have hlt := Nat.mul_lt_mul_of_pos_right (paid N c d i _ hip hu hp) (show 0 < n by omega)
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ (hs i hi))) (hq.trans_lt hlt)
  · intro hs i hi
    by_cases hz : i=0
    · simp [hz]
    have hc := neighbours a b c d i _ he (hi.trans_lt hH) (hs i hi (by omega))
    have hp : ((2:ℕ)^i)^b ≤ (3^(odds n i))^b := by
      rw [←pow_mul,←pow_mul,mul_comm i b,mul_comm (odds n i) b]
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hc)
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left hl _
    have hq : (2:ℕ)^i ≤ 3^(odds n i) := by
      by_contra! hg
      exact (not_lt_of_ge hp) (Nat.pow_lt_pow_left hg hb)
    exact Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right n hq).trans (lower n i)) (by positivity)

theorem hit485 (n i : ℕ) (hn : 100000 ≤ n) (hi : 0 < i)
    (hp : 485*odds n i ≤ 306*i) : MeetsSmaller n :=
  hit 100000 485 306 n i (by decide) hn hi (by decide) hp

theorem through1538 (n H : ℕ) (hn : 100000 ≤ n) (hH : H < 1539) :
    (∀ i ≤ H, n ≤ shortcutStep^[i] n) ↔
    (∀ i ≤ H, 0 < i → 306*i < 485*odds n i) :=
  sharp 100000 1054 665 485 306 n H (by decide) hn (by decide) (by decide)
    (by decide) (by decide) hH

theorem hit24727 (n i : ℕ) (hn : 2^29 ≤ n) (hi : 0 < i)
    (hp : 24727*odds n i ≤ 15601*i) : MeetsSmaller n :=
  hit (2^29) 24727 15601 n i (by decide) hn hi (by decide) hp

theorem through75234 (n H : ℕ) (hn : 2^29 ≤ n) (hH : H < 75235) :
    (∀ i ≤ H, n ≤ shortcutStep^[i] n) ↔
    (∀ i ≤ H, 0 < i → 15601*i < 24727*odds n i) :=
  sharp (2^29) 50508 31867 24727 15601 n H (by decide) hn (by decide)
    (by decide) (by decide) (by decide) hH

#print axioms hit485
#print axioms through1538
#print axioms through75234
end CollatzConjecture.FareyDropClock
