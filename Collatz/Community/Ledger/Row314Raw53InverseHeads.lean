import Collatz.Community.Ledger.Row314SignedFloorBuyer

namespace CollatzConjecture.Row314Raw53InverseHeads
open Function
open Row314SignedCarryBuyer (Sign)
set_option autoImplicit false

/-- Affine heads of all inverse words. The input stride is 3^n times b. -/
def heads : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, a, b => [(a,b)]
  | n+1, a, b =>
    heads n (2*a) (6*b) ++
      (if a % 3 = 2 then heads n ((2*a-1)/3) (2*b) else [])

def Contains (fs : List (ℕ × ℕ)) (s x : ℕ) : Prop :=
  ∃ p ∈ fs, x = p.1+p.2*s

private theorem append_iff (l r : List (ℕ × ℕ)) (s x : ℕ) :
    Contains (l++r) s x ↔ Contains l s x ∨ Contains r s x := by
  constructor
  · rintro ⟨p,h,e⟩
    rcases List.mem_append.mp h with a | b
    · exact Or.inl ⟨p,a,e⟩
    · exact Or.inr ⟨p,b,e⟩
  · rintro (⟨p,h,e⟩ | ⟨p,h,e⟩)
    · exact ⟨p,List.mem_append.mpr (Or.inl h),e⟩
    · exact ⟨p,List.mem_append.mpr (Or.inr h),e⟩

private theorem step_iff (x a k : ℕ) :
    shortcutStep x = a+3*k ↔ x = 2*a+6*k ∨
      a % 3 = 2 ∧ x = (2*a-1)/3+2*k := by
  by_cases h : Even x
  · rw [shortcutStep, if_pos h]
    have := Nat.even_iff.mp h
    omega
  · rw [shortcutStep, if_neg h]
    have : ¬ x % 2 = 0 := fun hx => h (Nat.even_iff.mpr hx)
    omega

/-- A single list is valid for all natural parameters, including the first one. -/
theorem complete (n a b s x : ℕ) :
    shortcutStep^[n] x = a+3^n*b*s ↔ Contains (heads n a b) s x := by
  induction n generalizing a b with
  | zero => simp [heads,Contains]
  | succ n ih =>
    rw [iterate_succ_apply', show a+3^(n+1)*b*s = a+3*(3^n*b*s) by rw [pow_succ]; ring,
      step_iff, heads, append_iff]
    have leq : 6*(3^n*b*s) = 3^n*(6*b)*s := by ring
    have req : 2*(3^n*b*s) = 3^n*(2*b)*s := by ring
    rw [leq,req,ih,ih]
    by_cases h : a % 3 = 2 <;> simp [h,Contains]

/-- The signed target of the original H24 upper arm, after the +1 normalization. -/
def target : Sign → ℕ × ℕ
  | .minus => (78039170285,24)
  | .zero => (234117510857,25)
  | .plus => (702352532573,26)

theorem target_agrees (z : Sign) (s : ℕ) :
    let y := (target z).1+3^(target z).2*s
    let x := 234117510857+3^25*s
    match z with
    | .minus => 3*(y+1) = x+1
    | .zero => y=x
    | .plus => y+1=3*(x+1) := by
  cases z <;> simp [target] <;> omega

theorem upper (z : Sign) (n s x : ℕ) (bound : n ≤ 24) :
    shortcutStep^[n] x = (target z).1+3^(target z).2*s ↔
      Contains (heads n (target z).1 (3^((target z).2-n))) s x := by
  have le : n ≤ (target z).2 := by cases z <;> simp [target] <;> omega
  rw [←complete, ←pow_add, Nat.add_sub_of_le le]

#print axioms complete
#print axioms target_agrees
#print axioms upper
end CollatzConjecture.Row314Raw53InverseHeads
