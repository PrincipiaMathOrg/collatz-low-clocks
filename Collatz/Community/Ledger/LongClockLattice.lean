import Collatz.Community.Ledger.HercherVerifiedFloor
import Collatz.Community.Ledger.CommonContinuation

/-!
An exact integer test for a strict gain comparison in either direction.
Only the difference in times is bounded. The proof uses the two rows
of a unimodular basis and the existing logarithm bounds.
-/
namespace CollatzConjecture.LongClockLattice
open CommonContinuation HercherFloor.Num
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

def width : ℕ := 103768467013

def eps : ℝ := 1012/100000000000000

def score (h k : ℕ) : ℤ := 103768467013*(k:ℤ) - 65470613321*(h:ℤ)

def weight (h k : ℕ) : ℝ := (3:ℝ)^k / 2^h

theorem eps_pos : 0 < eps := by norm_num [eps]

theorem first_row : eps ≤ 10439860591*Real.log 2 - 6586818670*Real.log 3 := by
  unfold eps
  linarith only [log_two_lo,log_three_hi]

theorem second_row : eps ≤ 58883794651*Real.log 3 - 93328606422*Real.log 2 := by
  unfold eps
  linarith only [log_two_hi,log_three_lo]

/-- The signs of the two integral coordinates agree throughout the open strip. -/
theorem strip {x y : ℤ} (hl : -103768467013 < x) (hu : x < 103768467013)
    (hp : 0 < 65470613321*x + 103768467013*y) :
    eps ≤ (x:ℝ)*Real.log 2 + (y:ℝ)*Real.log 3 := by
  let u : ℤ := 58883794651*x+93328606422*y
  let v : ℤ := 6586818670*x+10439860591*y
  have e : x = 10439860591*u-93328606422*v := by unfold u v; ring
  have f : y = 58883794651*v-6586818670*u := by unfold u v; ring
  have hs : 1 ≤ u+v := by unfold u v; omega
  have hu0 : 0 ≤ u := by omega
  have hv0 : 0 ≤ v := by omega
  have he : (x:ℝ) = 10439860591*(u:ℝ)-93328606422*(v:ℝ) := by exact_mod_cast e
  have hf : (y:ℝ) = 58883794651*(v:ℝ)-6586818670*(u:ℝ) := by exact_mod_cast f
  have hs' : 1 ≤ (u:ℝ)+v := by exact_mod_cast hs
  calc
    _ ≤ ((u:ℝ)+v)*eps := le_mul_of_one_le_left eps_pos.le hs'
    _ ≤ (u:ℝ)*(10439860591*Real.log 2-6586818670*Real.log 3) +
        (v:ℝ)*(58883794651*Real.log 3-93328606422*Real.log 2) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left first_row (by exact_mod_cast hu0))
        (mul_le_mul_of_nonneg_left second_row (by exact_mod_cast hv0))
    _ = _ := by rw [he,hf]; ring

theorem equal {h k j a : ℕ} (hl : h < j + width) (hu : j < h + width)
    (he : score h k = score j a) : h=j ∧ k=a := by
  unfold width at *
  unfold score at he
  let u : ℤ := 58883794651*((h:ℤ)-j)+93328606422*((a:ℤ)-k)
  have e : (h:ℤ)-j = 103768467013*u := by
    dsimp [u]
    linear_combination 93328606422 * he
  have l : (h:ℤ) < j + 103768467013 := by exact_mod_cast hl
  have t : (j:ℤ) < h + 103768467013 := by exact_mod_cast hu
  have h0 : u=0 := by
    rcases lt_trichotomy u 0 with hn|hz|hp
    · have hn' : u ≤ -1 := Int.le_sub_one_of_lt hn
      linarith only [hn',t,e]
    · exact hz
    · have hp' : (1:ℤ) ≤ u := hp
      linarith only [hp',l,e]
  rw [h0,mul_zero] at e
  have h1 : (h:ℤ) = j := sub_eq_zero.mp e
  have h2 : (k:ℤ) = a := by linarith only [he,h1]
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

theorem positive (h k : ℕ) : 0 < weight h k := by unfold weight; positivity

theorem logarithm (h k : ℕ) :
    Real.log (weight h k) = (k:ℝ)*Real.log 3 - (h:ℝ)*Real.log 2 := by
  rw [weight,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]

theorem margin {h k j a : ℕ} (hl : h < j + width) (hu : j < h + width)
    (hs : score h k < score j a) :
    weight h k * Real.exp eps ≤ weight j a := by
  unfold width at hl hu
  unfold score at hs
  have hf := strip (x:=(h:ℤ)-j) (y:=(a:ℤ)-k) (by omega) (by omega) (by omega)
  push_cast at hf
  apply (Real.log_le_log_iff (mul_pos (positive _ _) (Real.exp_pos _)) (positive _ _)).mp
  rw [Real.log_mul (positive _ _).ne' (Real.exp_pos _).ne', Real.log_exp,
    logarithm,logarithm]
  linarith only [hf]

theorem order {h k j a : ℕ} (hl : h < j + width) (hu : j < h + width) :
    weight h k < weight j a ↔ score h k < score j a := by
  have imp {i b t c : ℕ} (hi : i < t + width) (ht : t < i + width)
      (hs : score i b < score t c) : weight i b < weight t c :=
    (lt_mul_of_one_lt_right (positive _ _) (Real.one_lt_exp_iff.mpr eps_pos)).trans_le
      (margin hi ht hs)
  refine ⟨fun hlt => ?_,imp hl hu⟩
  rcases lt_trichotomy (score h k) (score j a) with h|h|h
  · exact h
  · obtain ⟨rfl,rfl⟩ := equal hl hu h
    exact (lt_irrefl _ hlt).elim
  · exact (not_lt_of_ge (imp hu hl h).le hlt).elim

theorem gain_eq (h x : ℕ) : gain h x = weight h (shortcutOddCount h x) :=
  gain_formula h x

#print axioms strip
#print axioms equal
#print axioms margin
#print axioms order
end
end CollatzConjecture.LongClockLattice
