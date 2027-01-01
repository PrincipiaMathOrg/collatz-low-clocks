import Collatz.Community.Ledger.HeightOneInverseWordTail

namespace CollatzConjecture.HeightOneInverseWordLengthBound

open HeightOneInverseWordTail

/-- A true tick occurs when at least one of the two inverse words uses O. -/
def ticks : List Bool → List Bool → List Bool
  | a::left, b::right => (a||b)::ticks left right
  | _, _ => []

theorem tick_length (left right : List Bool) (same : left.length=right.length) :
    (ticks left right).length=left.length := by
  induction left generalizing right with
  | nil => cases right <;> simp_all [ticks]
  | cons a left ih =>
    cases right with
    | nil => simp at same
    | cons b right =>
      simp only [List.length_cons,Nat.succ.injEq] at same
      simp [ticks,ih right same]

theorem tick_count (left right : List Bool) :
    (ticks left right).count true ≤ odds left + odds right := by
  induction left generalizing right with
  | nil => cases right <;> simp [ticks]
  | cons a left ih =>
    cases right with
    | nil => simp [ticks]
    | cons b right =>
      have h : (ticks left right).count true ≤ left.count true+right.count true := ih right
      cases a <;> cases b <;> simp [ticks,List.count_cons,odds] <;> omega

/-- Each scanned run retains its number of preceding simultaneous even ticks. -/
def Scan (limit : ℕ) : ℕ → List Bool → Prop
  | _, [] => True
  | n, false::xs => n+1≤limit ∧ Scan limit (n+1) xs
  | _, true::xs => Scan limit 0 xs

theorem scan_of_stretches (limit n : ℕ) (xs : List Bool)
    (bound : ∀ (a : List Bool) (j:ℕ) (b:List Bool),
      List.replicate n false ++ xs = a ++ List.replicate j false ++ b → j≤limit) :
    Scan limit n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons h xs ih =>
    cases h with
    | false =>
      have eq : List.replicate n false ++ false::xs = List.replicate (n+1) false ++ xs := by
        rw [List.replicate_succ',List.append_assoc];rfl
      refine ⟨bound [] (n+1) xs (by simpa using eq), ih (n+1) ?_⟩
      intro a j b term
      exact bound a j b (eq.trans term)
    | true =>
      apply ih 0
      intro a j b term
      apply bound (List.replicate n false ++ true::a) j b
      simp only [List.replicate_zero,List.nil_append] at term
      rw [term]
      simp

theorem scan_length (limit n : ℕ) (start:n≤limit) (xs:List Bool) (ok:Scan limit n xs) :
    n+xs.length≤(xs.count true+1)*limit+xs.count true := by
  induction xs generalizing n with
  | nil => simpa using start
  | cons val xs ih =>
    cases val with
    | false =>
      obtain ⟨a,b⟩ := ok
      have h := ih _ a b
      simpa [List.count_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    | true =>
      have h := ih 0 (Nat.zero_le _) ok
      simp [List.count_cons,Nat.add_mul] at *
      omega

theorem relative_clock (left right:List Bool) (same:left.length=right.length)
    (budget:odds left+odds right≤53)
    (runs : ∀ (a:List Bool) (j:ℕ) (b:List Bool),
      ticks left right = a++List.replicate j false++b → j≤49) :
    left.length≤2699 := by
  let xs:=ticks left right
  have ok := scan_of_stretches 49 0 xs (by simpa [xs] using runs)
  have h := scan_length 49 0 (by decide) xs ok
  have c := (tick_count left right).trans budget
  have len := tick_length left right same
  dsimp [xs] at h
  omega

#print axioms relative_clock
end CollatzConjecture.HeightOneInverseWordLengthBound
