import Collatz.Community.Ledger.Row314CompletionMask

namespace CollatzConjecture.Row314FiniteCoefficientTranscript
open CollatzSequentialRay (event ray29)
open Row314CompletionMask (occupied)
open CollatzCompletionExponent (ones Model)
open Row314RayFirstFailureCriteria (Goals)

def contains (e n : ℕ) : Prop := ∀ i, n.testBit i = true → e.testBit i = true

private theorem split (e n : ℕ) : contains e n ↔
    (n%2=1 → e%2=1) ∧ contains (e/2) (n/2) := by
  constructor
  · intro h
    exact ⟨by simpa only [← Nat.mod_two_eq_one_iff_testBit_zero] using h 0,
      fun i => by simpa only [Nat.testBit_succ] using h (i+1)⟩
  · rintro ⟨h,t⟩ i
    cases i with
    | zero => simpa only [← Nat.mod_two_eq_one_iff_testBit_zero] using h
    | succ i => simpa only [Nat.testBit_succ] using t i

theorem odd_iff (e n : ℕ) : e.choose n % 2 = 1 ↔ contains e n := by
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases z : n=0
    · subst n; simp [contains]
    have luc : e.choose n % 2 = (((e%2).choose (n%2))*((e/2).choose (n/2)))%2 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)
    rw [split,luc,← ih (n/2) (by omega) (e/2)]
    rcases (show e%2=0 ∨ e%2=1 by omega) with he|he <;>
      rcases (show n%2=0 ∨ n%2=1 by omega) with hn|hn <;> simp [he,hn]

private def allowed (B : ℕ → ℕ) : ℕ → Prop
  | 0 => False
  | i+1 => event B i

private theorem supported (B : ℕ → ℕ) (n : ℕ) :
    occupied B n ↔ ∀ i, n.testBit i = true → allowed B i := by
  constructor
  · rintro ⟨base,rest⟩ i hit
    cases i with
    | zero => rw [base] at hit; contradiction
    | succ i =>
      apply rest i _ hit
      by_contra! hi
      have lt := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=n))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show n.log2+1 ≤ i+1 by omega))
      rw [Nat.testBit_lt_two_pow lt] at hit
      contradiction
  · intro h
    exact ⟨Bool.eq_false_iff.mpr (h 0),fun i _ => h (i+1)⟩

/-- Union of all set bits requested by positive answers. -/
def union : List ℕ → ℕ
  | [] => 0
  | n::ns => n ||| union ns

private theorem bit_union (ns : List ℕ) (i : ℕ) :
    (union ns).testBit i = true ↔ ∃ n ∈ ns, n.testBit i = true := by
  induction ns with
  | nil => simp [union]
  | cons n ns ih => simp [union,Nat.testBit_or,ih]

/-- A truthful finite transcript has a least positive-bit mask, including all negative answers. -/
theorem interpolation {B : ℕ → ℕ} (pos neg : List ℕ)
    (yes : ∀ n ∈ pos, occupied B n) (no : ∀ n ∈ neg, ¬occupied B n) :
    occupied B (union pos) ∧
    (∀ n ∈ pos, (union pos).choose n % 2 = 1) ∧
    (∀ n ∈ neg, (union pos).choose n % 2 = 0) ∧
    (∀ E : ℕ, (∀ n ∈ pos, E.choose n % 2 = 1) → contains E (union pos)) := by
  have paid : ∀ i, (union pos).testBit i = true → allowed B i := by
    intro i bit
    obtain ⟨n,mem,b⟩ := (bit_union pos i).mp bit
    exact (supported B n).mp (yes n mem) i b
  refine ⟨(supported B _).mpr paid,?_,?_,?_⟩
  · intro n mem
    exact (odd_iff _ _).mpr (fun i bit => (bit_union pos i).mpr ⟨n,mem,bit⟩)
  · intro n mem
    by_contra! nz
    have odd : (union pos).choose n % 2 = 1 := by omega
    exact no n mem ((supported B n).mpr (fun i bit => paid i ((odd_iff _ _).mp odd i bit)))
  · intro E agreement i bit
    obtain ⟨n,mem,b⟩ := (bit_union pos i).mp bit
    exact (odd_iff _ _).mp (agreement n mem) i b

private theorem count_range {e n : ℕ} (sub : contains e n) (h : ℕ) :
    (List.range h).countP n.testBit ≤ (List.range h).countP e.testBit := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ,List.countP_append,List.countP_append]
    have yes := sub h
    cases a : n.testBit h <;> cases b : e.testBit h <;> simp_all
    omega

private theorem count_increasing (e i j : ℕ) (h : i≤j) :
    (List.range i).countP e.testBit ≤ (List.range j).countP e.testBit := by
  induction h with
  | refl => rfl
  | step h ih => rw [List.range_succ,List.countP_append]; omega

theorem count_le {e n : ℕ} (sub : contains e n) : ones n ≤ ones e := by
  have odd := (odd_iff e n).mpr sub
  have le : n≤e := by
    by_contra! lt
    rw [Nat.choose_eq_zero_of_lt lt] at odd
    contradiction
  have order : n.log2 ≤ e.log2 := by
    by_cases z : n=0
    · simp [z]
    · exact (Nat.le_log2 (by omega : e≠0)).mpr (((Nat.le_log2 z).mp (Nat.le_refl _)).trans le)
  exact (count_range sub (n.log2+1)).trans (count_increasing e _ _ (by omega))

/-- Exact minimum candidate population, even with finitely many genuine zero results. -/
theorem test_iff {B : ℕ → ℕ} (pos neg : List ℕ) (K : ℕ)
    (yes : ∀ n ∈ pos, occupied B n) (no : ∀ n ∈ neg, ¬occupied B n) :
    (∃ E : ℕ, ones E ≤ K ∧ (∀ n ∈ pos, E.choose n % 2 = 1) ∧
      (∀ n ∈ neg, E.choose n % 2 = 0)) ↔ ones (union pos) ≤ K := by
  obtain ⟨_,hp,hn,least⟩ := interpolation pos neg yes no
  constructor
  · rintro ⟨e,h,p,_⟩
    exact (count_le (least e p)).trans h
  · exact fun h => ⟨union pos,h,hp,hn⟩

theorem goals_of_transcript (pos neg : List ℕ)
    (yes : ∀ n ∈ pos, occupied ray29 n) (no : ∀ n ∈ neg, ¬occupied ray29 n)
    (bound : ∀ E, Model ray29 E → ones E < ones (union pos)) : Goals :=
  Row314CompletionMask.by_one_coefficient _ (interpolation pos neg yes no).1 bound

#print axioms interpolation
#print axioms test_iff
#print axioms goals_of_transcript
end CollatzConjecture.Row314FiniteCoefficientTranscript
