import Collatz.Community.Ledger.OneFamilySparseReturnAlphabet

namespace CollatzConjecture.OneFamilySparseReturnReading
open OneFamilySparseReturnAlphabet
open HeightOneSparseJacobiOriginal (Accepts)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)

/-- Verify a whole target progression, stripping one actual return at each letter. -/
def cert : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], x, s => x % 3^91 == 5001829608102353063841358835287658026903423 && s % 3^91 == 0
  | r :: rs, x, s => decide (r ∈ headers) && x % 4782969 == r.2 && s % 4782969 == 0 &&
      cert rs (r.1+4194304*(x/4782969)) (4194304*(s/4782969))

private theorem split_parameter {x s m r : ℕ} (h : x%m = r) (p : s%m = 0)
    (t : ℕ) : x+s*t = r+m*(x/m+s/m*t) := by
  have hx := Nat.mod_add_div x m
  have hs := Nat.mod_add_div s m
  rw [h] at hx
  rw [p,Nat.zero_add] at hs
  calc
    x+s*t = (r+m*(x/m))+(m*(s/m))*t := congrArg₂ Nat.add hx.symm (congrArg (·*t) hs.symm)
    _ = _ := by ring

theorem decodes (letters : List (ℕ × ℕ)) {x s : ℕ} (ok : cert letters x s = true) (t : ℕ) :
    ∃ n, Linked letters.length (seed n) (x+s*t) := by
  induction letters generalizing x s with
  | nil =>
    simp only [cert,Bool.and_eq_true,beq_iff_eq] at ok
    rw [split_parameter ok.1 ok.2 t]
    exact ⟨_,Linked.start _⟩
  | cons r rs ih =>
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨n,path⟩ := ih ok.2
    rw [split_parameter ok.1.1.2 ok.1.2 t]
    refine ⟨n,Linked.snoc r ok.1.1.1 (x/4782969+s/4782969*t) ?_⟩
    convert path using 1 <;> ring

theorem original_of_reading {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (letters : List (ℕ × ℕ)) {B r e : ℕ}
    (ok : cert letters (1459+4096*r) (4096*3^e) = true)
    (hit : Accepts B (154+432*r) (2^4*3^(e+3))) (below : TriplingAgreementBelowWith V P B) :
    Q P B := by
  obtain ⟨t,ht⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ _ _).mp hit
  have hb : B = 154+432*(r+3^e*t) := by rw [ht,pow_add]; ring
  rw [hb] at below ⊢
  obtain ⟨n,path⟩ := decodes letters ok t
  refine original_step inv n letters.length (r+3^e*t) ?_ below
  convert path using 1 <;> ring

def Covered (B : ℕ) : Prop := ∃ letters r e,
  cert letters (1459+4096*r) (4096*3^e) = true ∧ Accepts B (154+432*r) (2^4*3^(e+3))

theorem residual_iff :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ¬ Covered B) := by
  constructor
  · intro step P inv B pos live residual below
    exact step P inv B pos live residual.1 below
  · intro outside P inv B pos live residual below
    by_cases h : Covered B
    · obtain ⟨letters,r,e,ok,hit⟩ := h
      exact original_of_reading inv letters ok hit below
    · exact outside P inv B pos live ⟨residual,h⟩ below

#print axioms residual_iff
#print axioms decodes
#print axioms original_of_reading
end CollatzConjecture.OneFamilySparseReturnReading
