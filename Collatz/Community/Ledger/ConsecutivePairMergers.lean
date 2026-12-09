import Collatz.Community.Ledger.PairedLandingTraceBarrier
import Collatz.Community.Ledger.GrowingPairedSourceMerger

/-! Class-wide mergers of the consecutive arms n, n+1 (the arms of q and 3q after the
common prefix, GrowingPairedSourceMerger.adjacent_endpoints). The consecutive phase
n ↦ (3n+1)/4 on n ≡ 1 mod 4 and the 4 mod 8 merger give, for every r, the class
n ≡ 1 + 4^r c_r mod 2^(2r+3) merging at clock 2r+3; total density 1/6. r=0 is the
landed 1/8 family. Part think-038a03913fe8. -/
namespace CollatzConjecture.ConsecutivePairMergers
open Function
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem step_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3*n+1)/2 := by
  unfold shortcutStep
  split_ifs with he
  · have := Nat.even_iff.mp he; omega
  · rfl

theorem step_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n/2 := by
  unfold shortcutStep
  split_ifs with he
  · rfl
  · have := Nat.not_even_iff.mp he; omega

/-- consecutive phase: n ≡ 1 mod 4 keeps the arms consecutive after two steps -/
theorem phase (n : ℕ) (h : n % 4 = 1) :
    shortcutStep^[2] n = (3*n+1)/4 ∧ shortcutStep^[2] (n+1) = (3*n+1)/4 + 1 := by
  have h1 : shortcutStep n = (3*n+1)/2 := step_odd n (by omega)
  have h2 : shortcutStep ((3*n+1)/2) = (3*n+1)/4 := by
    rw [step_even _ (by omega)]; omega
  have h3 : shortcutStep (n+1) = (n+1)/2 := step_even _ (by omega)
  have h4 : shortcutStep ((n+1)/2) = (3*n+1)/4 + 1 := by
    rw [step_odd _ (by omega)]; omega
  constructor
  · rw [show shortcutStep^[2] n = shortcutStep (shortcutStep n) from rfl, h1, h2]
  · rw [show shortcutStep^[2] (n+1) = shortcutStep (shortcutStep (n+1)) from rfl, h3, h4]

/-- the 4 mod 8 merger in three steps -/
theorem merge (n : ℕ) (h : n % 8 = 4) : shortcutStep^[3] n = shortcutStep^[3] (n+1) := by
  rw [show shortcutStep^[3] n = shortcutStep (shortcutStep (shortcutStep n)) from rfl,
      show shortcutStep^[3] (n+1) = shortcutStep (shortcutStep (shortcutStep (n+1))) from rfl]
  rw [step_even n (by omega), step_even (n/2) (by omega), step_odd (n/2/2) (by omega),
      step_odd (n+1) (by omega), step_even ((3*(n+1)+1)/2) (by omega),
      step_even ((3*(n+1)+1)/2/2) (by omega)]
  omega

/-- a second mechanism: the 2 mod 16 merger in four steps -/
theorem merge4 (n : ℕ) (h : n % 16 = 2) : shortcutStep^[4] n = shortcutStep^[4] (n+1) := by
  rw [show shortcutStep^[4] n = shortcutStep (shortcutStep (shortcutStep (shortcutStep n))) from rfl,
      show shortcutStep^[4] (n+1) =
        shortcutStep (shortcutStep (shortcutStep (shortcutStep (n+1)))) from rfl]
  rw [step_even n (by omega), step_odd (n/2) (by omega), step_even ((3*(n/2)+1)/2) (by omega),
      step_odd ((3*(n/2)+1)/2/2) (by omega),
      step_odd (n+1) (by omega), step_odd ((3*(n+1)+1)/2) (by omega),
      step_even ((3*((3*(n+1)+1)/2)+1)/2) (by omega),
      step_even ((3*((3*(n+1)+1)/2)+1)/2/2) (by omega)]
  omega

/-- c r = 3 for even r, 1 for odd r -/
def c (r : ℕ) : ℕ := if r % 2 = 0 then 3 else 1

theorem three_c (r : ℕ) : 3 * c (r+1) = c r + 8 * (r % 2) := by
  unfold c
  split_ifs <;> omega

theorem pow_two_succ (r : ℕ) : 2^(2*(r+1)) = 4 * 2^(2*r) := by
  rw [show 2*(r+1) = 2*r+2 by ring, pow_add]; norm_num; ring

theorem pow_two_succ3 (r : ℕ) : 2^(2*(r+1)+3) = 4 * 2^(2*r+3) := by
  rw [show 2*(r+1)+3 = (2*r+3)+2 by ring, pow_add]; norm_num; ring

theorem pow_two_three (r : ℕ) : 2^(2*r+3) = 8 * 2^(2*r) := by
  rw [pow_add]; norm_num; ring

/-- Every class n ≡ 1 + 4^r c_r (mod 2^(2r+3)) merges class-wide at clock 2r+3. -/
theorem merger_class (r : ℕ) : ∀ n k : ℕ, n = 1 + 2^(2*r) * c r + 2^(2*r+3) * k →
    shortcutStep^[2*r+3] n = shortcutStep^[2*r+3] (n+1) := by
  induction r with
  | zero =>
      intro n k hn
      simp only [c, Nat.zero_mod, ite_true, mul_zero, pow_zero, one_mul] at hn
      exact merge n (by omega)
  | succ r ih =>
      intro n k hn
      have hc := three_c r
      have e1 := pow_two_succ r
      have e2 := pow_two_succ3 r
      have e3 := pow_two_three r
      have hmod : n % 4 = 1 := by
        have d1 : 4 ∣ 2^(2*(r+1)) * c (r+1) := Dvd.dvd.mul_right ⟨2^(2*r), e1⟩ _
        have d2 : 4 ∣ 2^(2*(r+1)+3) * k := Dvd.dvd.mul_right ⟨2^(2*r+3), e2⟩ _
        omega
      obtain ⟨h1, h2⟩ := phase n hmod
      have hrec : (3*n+1)/4 = 1 + 2^(2*r) * c r + 2^(2*r+3) * (3*k + r % 2) := by
        rw [e1, e2] at hn
        subst hn
        have hc' : 12 * 2^(2*r) * c (r+1) = 4 * 2^(2*r) * c r + 32 * 2^(2*r) * (r%2) := by
          rw [show 12 * 2^(2*r) * c (r+1) = 4*2^(2*r) * (3 * c (r+1)) by ring, hc]; ring
        have hnum : 3*(1 + 4*2^(2*r)*c (r+1) + 4*2^(2*r+3)*k)+1
            = 4 * (1 + 2^(2*r) * c r + 2^(2*r+3) * (3*k + r % 2)) := by
          rw [e3]; linarith [hc']
        rw [hnum, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [show 2*(r+1)+3 = (2*r+3)+2 by ring, iterate_add_apply shortcutStep (2*r+3) 2 n,
        iterate_add_apply shortcutStep (2*r+3) 2 (n+1), h1, h2]
      exact ih _ _ hrec

/-- On the admissible class q = 1 + 128·12^t·u: for u ≡ 4^r c_r (mod 2^(2r+3)) the arms
of q and 3q merge at clock 10+2t+2r. r=0 is the landed family u ≡ 3 mod 8. -/
theorem admissible_merger (t r u k : ℕ) (hu : u = 2^(2*r) * c r + 2^(2*r+3) * k) :
    shortcutStep^[10+2*t+2*r] (1+128*12^t*u) = shortcutStep^[10+2*t+2*r] (3*(1+128*12^t*u)) := by
  obtain ⟨h1, h2⟩ := GrowingPairedSourceMerger.adjacent_endpoints t u
  rw [show 10+2*t+2*r = (2*r+3) + (7+2*t) by ring,
    iterate_add_apply shortcutStep (2*r+3) (7+2*t) (1+128*12^t*u),
    iterate_add_apply shortcutStep (2*r+3) (7+2*t) (3*(1+128*12^t*u)), h1, h2]
  have h9 : 3^(4+2*t) % 8 = 1 := by
    rw [show (3:ℕ)^(4+2*t) = 9^(2+t) by rw [show 4+2*t = 2*(2+t) by ring, pow_mul]; norm_num]
    rw [Nat.pow_mod]; norm_num
  obtain ⟨m, hm⟩ : ∃ m, 3^(4+2*t) = 8*m+1 :=
    ⟨3^(4+2*t)/8, by have := Nat.div_add_mod (3^(4+2*t)) 8; omega⟩
  have e3 := pow_two_three r
  have key : 1 + 3^(4+2*t) * u = 1 + 2^(2*r) * c r + 2^(2*r+3) * (k + m * c r + 8*m*k) := by
    rw [hm, hu, e3]; ring
  have := merger_class r (1 + 3^(4+2*t)*u) (k + m*c r + 8*m*k) key
  rw [show 2 + 3^(4+2*t)*u = (1 + 3^(4+2*t)*u) + 1 by ring]
  exact this.symm

#print axioms merger_class
#print axioms admissible_merger
end CollatzConjecture.ConsecutivePairMergers
