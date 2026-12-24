import Collatz.Community.Ledger.HeightOneRaw53CommonRefinement

namespace CollatzConjecture.HeightOneRaw53Progressions
open Function HeightOneRaw53CommonRefinement

private theorem factor_dyadic (s : ℕ) (hs : 0 < s) :
    ∃ f m : ℕ, Odd m ∧ s = 2^f*m := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases odd : s % 2 = 1
    · exact ⟨0,s,⟨s/2,by omega⟩,by simp⟩
    · have half : 0 < s/2 := by omega
      obtain ⟨f,m,hm,he⟩ := ih (s/2) (by omega) half
      refine ⟨f+1,m,hm,?_⟩
      calc
        s = (s/2)*2 := by omega
        _ = 2^(f+1)*m := by rw [he,pow_succ]; ring

/-- Solve the odd-stride congruence with a nonnegative quotient on the selected ray. -/
private theorem odd_lift (e r m : ℕ) (hm : Odd m) :
    ∃ a b : ℕ, m*a = r+2^e*b := by
  obtain ⟨q,hq⟩ := hm
  induction e with
  | zero =>
    refine ⟨r,(2*q)*r,?_⟩
    rw [hq]; simp only [pow_zero,one_mul]; ring
  | succ e ih =>
    obtain ⟨a,b,h⟩ := ih
    by_cases even : b%2=0
    · refine ⟨a,b/2,?_⟩
      calc
        m*a = r+2^e*b := h
        _ = r+2^(e+1)*(b/2) := by
          rw [pow_succ,mul_assoc,show 2*(b/2)=b by omega]
    · refine ⟨a+2^e,(b+m)/2,?_⟩
      calc
        m*(a+2^e) = r+2^e*(b+m) := by rw [mul_add,h]; ring
        _ = r+2^(e+1)*((b+m)/2) := by
          rw [pow_succ,mul_assoc,show 2*((b+m)/2)=b+m by omega]

private theorem one_on_progression (row : ℕ × ℕ) (u s t d : ℕ) (hs : 0 < s) :
    ∃ r e h : ℕ, ∀ j : ℕ, Sync row h (u+s*(t+2^d*(r+2^e*j))) := by
  obtain ⟨f,m,odd,fac⟩ := factor_dyadic s hs
  obtain ⟨r,e,h,hit⟩ := HeightOneRaw53CommonRefinement.one row (u+s*t) (f+d) 0
  obtain ⟨a,b,sol⟩ := odd_lift e r m odd
  refine ⟨a,e,h,fun j => ?_⟩
  have prod : m*(a+2^e*j) = r+2^e*(b+m*j) := by rw [mul_add,sol]; ring
  have addr : u+s*(t+2^d*(a+2^e*j)) = u+s*t+2^(f+d)*3^0*(r+2^e*(b+m*j)) := by
    rw [fac,pow_add,← prod]; simp only [pow_zero,mul_one]; ring
  rw [addr]; exact hit (b+m*j)

private theorem extend_clock {row : ℕ × ℕ} {i h : ℕ} (k : ℕ) (met : Sync row h i) :
    Sync row (k+h) i := by
  unfold Sync at *
  rw [iterate_add_apply,iterate_add_apply,met]

/-- Each row may start in a different residue and advance by its own positive stride. -/
theorem simultaneous (slots : List (ℕ × ℕ)) (offset stride : ℕ × ℕ → ℕ)
    (positive : ∀ row ∈ slots, 0 < stride row) (t d : ℕ) :
    ∃ r e h : ℕ, ∀ j : ℕ, ∀ row ∈ slots,
      Sync row h (offset row+stride row*(t+2^d*(r+2^e*j))) := by
  induction slots generalizing t d with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons x rest ih =>
    obtain ⟨r,e,h,head⟩ := one_on_progression x (offset x) (stride x) t d
      (positive x (by simp))
    obtain ⟨s,f,k,tail⟩ := ih (fun row mem => positive row (List.mem_cons_of_mem x mem))
      (t+2^d*r) (d+e)
    refine ⟨r+2^e*s,e+f,k+h,?_⟩
    intro j row mem
    rcases List.mem_cons.mp mem with eq | atTail
    · subst row
      rw [show r+2^e*s+2^(e+f)*j=r+2^e*(s+2^f*j) by rw [pow_add]; ring]
      exact extend_clock k (head (s+2^f*j))
    · rw [show t+2^d*(r+2^e*s+2^(e+f)*j)=(t+2^d*r)+2^(d+e)*(s+2^f*j) by
        simp only [pow_add]; ring]
      rw [Nat.add_comm k h]
      exact extend_clock h (tail j row atTail)

private theorem invariant_iterate {P : ℕ → Prop} (inv : ∀ b, P b ↔ P (shortcutStep b)) :
    ∀ h x, P x ↔ P (shortcutStep^[h] x)
  | 0, _ => Iff.rfl
  | h+1, x => by
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (invariant_iterate inv h _)

theorem original (offset stride : ℕ × ℕ → ℕ) (positive : ∀ row ∈ rows, 0 < stride row) :
    ∃ r e h : ℕ, ∀ j : ℕ, ∀ row ∈ rows,
      let i := offset row+stride row*(r+2^e*j)
      Sync row h i ∧ ∀ P : ℕ → Prop, (∀ b, P b ↔ P (shortcutStep b)) →
        (P (degree row i) ↔ P (9*degree row i-1)) := by
  obtain ⟨r,e,h,all⟩ := simultaneous rows offset stride positive 0 0
  refine ⟨r,e,h,?_⟩
  intro j row mem
  have hit := all j row mem
  simp only [pow_zero,one_mul,zero_add] at hit
  refine ⟨hit,?_⟩
  intro P inv
  have left := invariant_iterate inv h (degree row (offset row+stride row*(r+2^e*j)))
  unfold Sync at hit
  rw [hit] at left
  exact left.trans (invariant_iterate inv h _).symm

#print axioms simultaneous
#print axioms original
end CollatzConjecture.HeightOneRaw53Progressions
