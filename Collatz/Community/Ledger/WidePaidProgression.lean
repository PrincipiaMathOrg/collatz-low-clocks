import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-! Arithmetic progression of cofactors for the delayed-paid family of n-d6da3a4496. -/

namespace CollatzConjecture.WidePaidProgression

def modulus (m : ℕ) : ℕ := 2^104 * 3^(10*m+4)

def firstBound (m : ℕ) : ℕ := 2^(250*m)

def Phase (m w : ℕ) : Prop :=
  3^(1000*m-21) * w ≡ 8571 [MOD 2^104] ∧
  2^(1000*m+6) * w ≡ 2741 [MOD 3^(10*m+4)]

private theorem solve_phase {a n : ℕ} (h : a.Coprime n) (b : ℕ) :
    ∃ z, a*z ≡ b [MOD n] := by
  let c := Nat.chineseRemainder h 0 b
  obtain ⟨z,hz⟩ := Nat.modEq_zero_iff_dvd.mp c.prop.1
  exact ⟨z, hz ▸ c.prop.2⟩

private theorem reduced_phase (m : ℕ) : ∃ z < modulus m, Phase m z := by
  obtain ⟨x,hx⟩ := solve_phase ((by decide : Nat.Coprime 3 (2^104)).pow_left (1000*m-21)) 8571
  obtain ⟨y,hy⟩ := solve_phase ((by decide : Nat.Coprime 2 3).pow (1000*m+6) (10*m+4)) 2741
  have co : Nat.Coprime (2^104) (3^(10*m+4)) := (by decide : Nat.Coprime 2 3).pow ..
  let c := Nat.chineseRemainder co x y
  exact ⟨c.val, Nat.chineseRemainder_lt_mul co x y (by decide) (by positivity), (c.prop.1.mul_left _).trans hx, (c.prop.2.mul_left _).trans hy⟩

private theorem phase_of_modEq {m z w : ℕ} (p : Phase m z)
    (hw : w ≡ z [MOD modulus m]) : Phase m w := by
  exact ⟨((hw.of_dvd (dvd_mul_right ..)).mul_left _).trans p.1, ((hw.of_dvd (dvd_mul_left ..)).mul_left _).trans p.2⟩

theorem first_phase (m : ℕ) : ∃ w₀, firstBound m ≤ w₀ ∧
    w₀ < firstBound m + modulus m ∧ Phase m w₀ := by
  obtain ⟨z,hz,hp⟩ := reduced_phase m
  let base := modulus m * (firstBound m / modulus m)
  have divmod : firstBound m % modulus m + base = firstBound m := Nat.mod_add_div ..
  have modpos : 0 < modulus m := by unfold modulus; positivity
  have rem := Nat.mod_lt (firstBound m) modpos
  let extra := if z < firstBound m % modulus m then modulus m else 0
  have phaseBase : z + base ≡ z [MOD modulus m] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have phaseExtra : z+base+extra ≡ z [MOD modulus m] := by dsimp [extra]; split <;> simp_all [Nat.add_modulus_modEq_iff]
  refine ⟨z+base+extra, ?_, ?_, phase_of_modEq hp phaseExtra⟩
  all_goals dsimp [extra]; split <;> omega

theorem phase_add {m w : ℕ} (p : Phase m w) (t : ℕ) :
    Phase m (w + modulus m * t) := by
  exact phase_of_modEq p (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl)

private theorem count_bound {m : ℕ} (hm : 4 ≤ m) :
    modulus m * 2^(200*m) ≤ firstBound m := by
  have ternary : 3^(10*m+4) ≤ (2:ℕ)^(16*m+7) := by rw [pow_add, pow_mul, pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) m) (by norm_num)
  have expo : 104+(16*m+7)+(200*m) ≤ 250*m := by omega
  calc
    modulus m * 2^(200*m) ≤ (2^104 * 2^(16*m+7)) * 2^(200*m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ternary)
    _ = 2^(104+(16*m+7)+(200*m)) := by simp only [pow_add]
    _ ≤ firstBound m := Nat.pow_le_pow_right (by decide) expo

/-- Every cofactor in the displayed segment has the required phase and size. -/
theorem segment {m : ℕ} (hm : 4 ≤ m) :
    ∃ w₀, firstBound m ≤ w₀ ∧ w₀ < firstBound m + modulus m ∧
      ∀ t < 2^(200*m), let w := w₀ + modulus m * t
        w < 2^(250*m+1) ∧ Phase m w := by
  obtain ⟨w₀,hl,hu,p⟩ := first_phase m
  refine ⟨w₀, hl, hu, ?_⟩
  intro t ht
  refine ⟨?_, phase_add p t⟩
  have hb := (Nat.mul_le_mul_left (modulus m) (Nat.succ_le_of_lt ht)).trans (count_bound hm)
  rw [Nat.mul_succ] at hb
  change w₀ + modulus m*t < 2^(250*m+1)
  rw [pow_succ]
  unfold firstBound at hu hb
  omega

def index (m w : ℕ) : ℕ := (2^(1000*m)*w)/2187

def parent (m w : ℕ) : ℕ := 10 + 288 * index m w

def stride (m : ℕ) : ℕ := 2^(1000*m+109) * 3^(10*m-1)

theorem address {m w : ℕ} (hm : 1 ≤ m) (hp : Phase m w) :
    2^(1000*m)*w = 77 + 2187 * index m w ∧
    6 * parent m w - 1 ≡ 32 [MOD 3^(10*m)] := by
  let a := 2^(1000*m)*w
  have target : 64*a ≡ 2741 [MOD 3^(10*m+4)] := by simpa only [a, pow_add, show (2:ℕ)^6 = 64 by decide, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using hp.2
  have div : 2187 ∣ 3^(10*m+4) := Nat.pow_dvd_pow 3 (show 7 ≤ 10*m+4 by omega)
  have sm : a ≡ 77 [MOD 2187] := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2187 64=1) ((target.of_dvd div).trans (by decide : 2741 ≡ 64*77 [MOD 2187]))
  have run : a = 77 + 2187*index m w := by have hr : a%2187 = 77 := sm; simpa only [index, ← hr] using (Nat.mod_add_div a 2187).symm
  refine ⟨run, ?_⟩
  have form : 81*(6*parent m w-1)+149 = 64*a := by unfold parent; omega
  have modulus_eq : 81*3^(10*m) = 3^(10*m+4) := by rw [pow_add]; ring
  have congr : 81*(6*parent m w-1)+149 ≡ 81*32+149 [MOD 81*3^(10*m)] := by rw [form, modulus_eq]; exact target
  exact Nat.ModEq.mul_left_cancel' (by decide : 81 ≠ 0) (Nat.ModEq.add_right_cancel' 149 congr)

theorem parent_shift {m w : ℕ} (hm : 1 ≤ m) (hp : Phase m w) (t : ℕ) :
    parent m (w + modulus m*t) = parent m w + stride m*t := by
  have scale : 243 * stride m = 32 * 2^(1000*m) * modulus m := by unfold stride modulus; rw [show 10*m+4 = (10*m-1)+5 by omega, pow_add 3, pow_add 2]; ring
  have eqn (v : ℕ) (pv : Phase m v) : 243 * parent m v + 34 = 32*(2^(1000*m)*v) := by rw [(address hm pv).1]; unfold parent; omega
  have eq1 := eqn w hp
  have eq2 := eqn _ (phase_add hp t)
  have delta : 32*(2^(1000*m)*(w+modulus m*t)) = 32*(2^(1000*m)*w) + 243*(stride m*t) := by rw [← Nat.mul_assoc 243, scale]; ring
  omega

#print axioms first_phase
#print axioms segment
#print axioms address
#print axioms parent_shift

end CollatzConjecture.WidePaidProgression
