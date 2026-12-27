import Collatz.Community.Ledger.TriplingSparseInverseWords
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CollatzConjecture.TriplingSparseSignedPrefix
open Function

def step (x : ℤ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1,x => oddCount n (step x) + (if x%2=0 then 0 else 1)

theorem shift (n : ℕ) (x z : ℤ) :
    step^[n] (x+2^n*z) = step^[n] x + 3^(oddCount n x)*z := by
  induction n generalizing x z with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply,oddCount,pow_succ (2:ℤ)]
    by_cases h : x%2=0
    · have eq : step (x+2^n*2*z) = step x+2^n*z := by
        unfold step
        rw [show (x+2^n*2*z)%2=0 by rw [mul_right_comm (2^n) 2 z]; omega, if_pos h, if_pos rfl]
        rw [mul_right_comm (2^n) 2 z]
        omega
      rw [eq,ih,if_pos h]; simp
    · have eq : step (x+2^n*2*z) = step x+2^n*(3*z) := by
        unfold step
        rw [if_neg (show (x+2^n*2*z)%2≠0 by rw [mul_right_comm (2^n) 2 z]; omega),if_neg h]
        rw [show 3*(x+2^n*2*z)+1=3*x+1+2*(2^n*(3*z)) by ring]
        omega
      rw [eq,ih,if_neg h,pow_succ]; ring

theorem positive_of_iter_positive {s : ℕ} {Y : ℤ} (h : 0<step^[s] Y) : 0<Y := by
  by_contra! hY
  have neg (i : ℕ) : step^[i] Y ≤ 0 := by
    induction i with
    | zero => exact hY
    | succ i ih => rw [iterate_succ_apply']; exact (show ∀ x : ℤ, x ≤ 0 → step x ≤ 0 by intro x hx; unfold step; split <;> omega) _ ih
  exact (not_lt_of_ge (neg s)) h

def word : ℕ → ℤ → List Bool
  | 0,_ => []
  | n+1,x => decide (x%2≠0) :: word n (step x)

open TriplingSparseInverseWords

theorem word_odds (n : ℕ) (x : ℤ) : odds (word n x)=oddCount n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : x%2=0 <;> simp [word,oddCount,odds,h,ih]

theorem word_length (n : ℕ) (x : ℤ) : (word n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [word,ih]

theorem undo (n : ℕ) (x : ℤ) : inverse (word n x) ((step^[n] x : ℤ):ℚ)=x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,word]
    by_cases h : x%2=0
    · simp only [h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,inverse,ih]
      have a : 2*step x=x := by unfold step; rw [if_pos h]; omega
      exact_mod_cast a
    · simp only [ne_eq,h,not_false_eq_true,decide_true,inverse,ih]
      have a : 2*step x-1=3*x := by unfold step; rw [if_neg h]; omega
      have b : 2*(step x : ℚ)-1=3*x := by exact_mod_cast a
      linarith

/-- The suffix's signed origin and ternary exponent determine a physical integer seed. -/
theorem seed_representation (i s : ℕ) (y z t : ℤ)
    (x : ℤ) (hx : x=step^[s] y)
    (meet : 2^i*(step^[i] x+1)=6*t*3^i)
    (cancel : 3^(oddCount s y+oddCount i x)*z=6*(17-t)*3^i) :
    let w := word i x
    ((step^[s] (y+2^s*z) : ℤ):ℚ)=102*(3:ℚ)^(evens w)+inverse w (-1) := by
  dsimp only
  let w := word i x
  have inv := displacement w ((step^[i] x:ℤ):ℚ) (-1)
  have length : w.length=i := word_length i x
  have ow : odds w=oddCount i x := word_odds i x
  rw [length,show inverse w ((step^[i] x:ℤ):ℚ)=(x:ℚ) from undo i x] at inv
  have mm : (2:ℚ)^i*((step^[i] x:ℤ)+1)=6*(t:ℚ)*3^i := by exact_mod_cast meet
  have cc : (3:ℚ)^(oddCount s y+oddCount i x)*(z:ℚ)=6*(17-(t:ℚ))*3^i := by exact_mod_cast cancel
  have exp : i=odds w+evens w := length.symm.trans (length_sum w)
  have split3 : (3:ℚ)^i=3^(odds w)*3^(evens w) := by conv_lhs => rw [exp,pow_add]
  rw [pow_add,←ow] at cc
  rw [shift,Int.cast_add,Int.cast_mul,Int.cast_pow,←hx]
  change (x:ℚ)+3^(oddCount s y)*(z:ℚ)=102*3^(evens w)+inverse w (-1)
  apply mul_left_cancel₀ (show (3:ℚ)^(odds w)≠0 by positivity)
  rw [split3] at mm cc
  linear_combination inv + mm + cc

theorem integral_correction (H i o : ℕ) (ho : o ≤ H) (r : ℤ) :
    ∃ z : ℤ, 81 ∣ z ∧ 3^o*z=6*(17-(17+3^(H+5)*r))*3^i := by
  let a := H+5+i-o-4
  have sum : H+5+i=o+(4+a) := by dsimp [a]; omega
  refine ⟨-(6*3^(4+a)*r),?_,?_⟩
  · refine ⟨-(6*3^a*r),?_⟩
    rw [pow_add]; ring
  · calc
      _ = -(6*(3:ℤ)^(o+(4+a))*r) := by rw [pow_add]; ring
      _ = _ := by rw [←sum,pow_add]; ring

theorem word_add_odds (s i : ℕ) (x : ℤ) :
    oddCount (s+i) x = oddCount s x + oddCount i (step^[s] x) := by
  induction s generalizing x with
  | zero => simp [oddCount]
  | succ s ih =>
    rw [Nat.succ_add,oddCount,ih,oddCount,iterate_succ_apply]
    omega

/-- Substitution t ↦ 17 contracts the seed towards a negative signed origin. -/
theorem seed_upper (i s : ℕ) (y z t : ℤ) (ht : 17 ≤ t)
    (meet : 2^i*(step^[s+i] y+1)=6*t*3^i)
    (cancel : 3^(oddCount (s+i) y)*z=6*(17-t)*3^i) :
    t*(y+2^s*z+1) ≤ 17*(y+1) := by
  let w := word (s+i) y
  let a := (3:ℚ)^(odds w)
  let origin := inverse w (-1)
  have aPos : 0 < a := by dsimp [a]; positivity
  have inv := displacement w ((step^[s+i] y:ℤ):ℚ) (-1)
  rw [show inverse w ((step^[s+i] y:ℤ):ℚ)=(y:ℚ) from undo _ _,word_length,pow_add] at inv
  have mm : (2:ℚ)^i*((step^[s+i] y:ℤ)+1)=6*(t:ℚ)*3^i := by exact_mod_cast meet
  have eq : a*((y:ℚ)-origin) = 2^s*(6*t*3^i) := by
    change (3:ℚ)^(odds w)*((y:ℚ)-inverse w (-1)) = _
    linear_combination inv + (2:ℚ)^s*mm
  have cc : a*(z:ℚ)=6*(17-(t:ℚ))*3^i := by
    dsimp [a,w]; rw [word_odds]; exact_mod_cast cancel
  have sign : ((t:ℚ)-17)*(origin+1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (show 0 ≤ t-17 by omega))
      (by have := (signed_bounds w).2; dsimp [origin]; linarith)
  have eq2 : a*((t:ℚ)*((y:ℚ)+2^s*z+1)-17*(y+1))=a*((t-17)*(origin+1)) := by
    linear_combination ((t:ℚ)-17)*eq + (t:ℚ)*2^s*cc
  have bound := mul_nonpos_of_nonneg_of_nonpos aPos.le sign
  rw [←eq2] at bound
  have := nonpos_of_mul_nonpos_right bound aPos
  exact_mod_cast (show (t:ℚ)*((y:ℚ)+2^s*z+1) ≤ 17*(y+1) by linarith)

theorem short_contact (g i H : ℕ) (hg : g ≤ i) (gH : g ≤ H) (t y : ℤ)
    (ht : 0 ≤ t) (meet : 2^i*(step^[g] y+1)=6*t*3^i) :
    6*t-2^H ≤ y := by
  let w := word g y
  let o := odds w
  have length : w.length=g := word_length _ _
  have split := length_sum w
  have og : o ≤ g := by dsimp [o]; omega
  have eH : evens w ≤ H := by omega
  have cm : (2:ℚ)^(i-g) ≤ 3^(i-g) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have cg : (3:ℚ)^o ≤ 3^g := pow_le_pow_right₀ (by norm_num) og
  have c := mul_le_mul cm cg (by positivity) (by positivity)
  rw [←pow_add, Nat.sub_add_cancel hg] at c
  have inv := displacement w ((step^[g] y:ℤ):ℚ) (-1)
  rw [length,show inverse w ((step^[g] y:ℤ):ℚ)=(y:ℚ) from undo _ _] at inv
  have mm : (2:ℚ)^i*((step^[g] y:ℤ)+1)=6*(t:ℚ)*3^i := by exact_mod_cast meet
  have pi : (2:ℚ)^i=2^(i-g)*2^g := by rw [←pow_add,Nat.sub_add_cancel hg]
  rw [pi] at mm
  have eq : ((2:ℚ)^(i-g)*3^o)*((y:ℚ)-inverse w (-1))=6*(t:ℚ)*3^i := by
    dsimp [o]; linear_combination 2^(i-g)*inv + mm
  have tc : (6*(t:ℚ))*((2:ℚ)^(i-g)*3^o) ≤ 6*(t:ℚ)*3^i :=
    mul_le_mul_of_nonneg_left c (by exact_mod_cast (show 0 ≤ 6*t by omega))
  rw [←eq,mul_comm (6*(t:ℚ))] at tc
  have yy := le_of_mul_le_mul_left tc (by positivity)
  have bound := (signed_bounds w).1
  have e := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) eH
  exact_mod_cast (show 6*(t:ℚ)-2^H ≤ y by linarith)

theorem physical_seeds (B c t y Y : ℤ)
    (ht : 1024 ≤ t) (parent : 27*B=16*t-2) (hc : c ≤ B) (res : c%9=1)
    (arm : y=c ∨ y=9*c-1) (pos : 0<Y) (cong : 81 ∣ Y-y)
    (bound : t*(Y+1) ≤ 17*(y+1)) :
    (y=c ∧ Y=1) ∨ (y=9*c-1 ∧ (Y=8 ∨ Y=89)) := by
  obtain ⟨z,hz⟩ := cong
  rcases arm with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    have cap : Y ≤ 9 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left (show 11 ≤ Y+1 by omega) (by omega : 0 ≤ t)
      omega
    omega
  · right
    refine ⟨rfl,?_⟩
    have cap : Y ≤ 89 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left (show 91 ≤ Y+1 by omega) (by omega : 0 ≤ t)
      omega
    omega

theorem tiny_terminal_excluded (t y Y : ℤ) (B : ℤ) (ht : 1024 ≤ t)
    (parent : 27*B=16*t-2) (cheap : 6*y ≤ B) (pos : 0<Y)
    (bound : t*(Y+1) ≤ 17*(y+1)) : False := by
  have := mul_le_mul_of_nonneg_left (show 2 ≤ Y+1 by omega) (by omega : 0 ≤ t)
  omega

end CollatzConjecture.TriplingSparseSignedPrefix
