import Collatz.Community.Ledger.CollatzSequentialRay

namespace CollatzConjecture.CollatzCompletionExponent
open CollatzSequentialRay
open CoefficientForms (Hits shortcut)

/-- The bit at h+1 is the completion of the ordinary step numbered h. -/
def Model (B : Nat → Nat) (E : Nat) : Prop :=
  E.testBit 0 = false ∧ ∀ h, E.testBit (h+1) = true ↔ event B h

def eventWord (B : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h+1 =>
    if shortcut (state B h).2 = 1 then eventWord B h ||| 2^(h+1) else eventWord B h

private theorem prefix_bit (B : Nat → Nat) (H i : Nat) :
    (eventWord B H).testBit i = true ↔ ∃ h < H, h+1 = i ∧ event B h := by
  induction H with
  | zero => simp [eventWord]
  | succ H ih =>
    by_cases e : event B H
    · have he : shortcut (state B H).2 = 1 := e
      simp only [eventWord, ite_eq_left he, Nat.testBit_or, Bool.or_eq_true, ih,
        Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨h,lt,eq,ev⟩ | eq)
        · exact ⟨h,by omega,eq,ev⟩
        · exact ⟨H,by omega,eq,e⟩
      · rintro ⟨h,lt,eq,ev⟩
        by_cases same : h = H
        · exact Or.inr (same ▸ eq)
        · exact Or.inl ⟨h,by omega,eq,ev⟩
    · have he : shortcut (state B H).2 ≠ 1 := e
      simp only [eventWord, ite_eq_right he, ih]
      constructor
      · rintro ⟨h,lt,eq,ev⟩
        exact ⟨h,by omega,eq,ev⟩
      · rintro ⟨h,lt,eq,ev⟩
        have ne : h ≠ H := fun same => e (same ▸ ev)
        exact ⟨h,by omega,eq,ev⟩

/-- A finite observation always has an integer extension with an arbitrarily high new bit. -/
theorem prefix_extension (B : Nat → Nat) (H j : Nat) (later : H < j) :
    ∃ E : Nat, E.testBit j = true ∧ E.testBit 0 = false ∧
      ∀ h < H, E.testBit (h+1) = true ↔ event B h := by
  refine ⟨eventWord B H ||| 2^j, ?_, ?_, ?_⟩
  · simp [Nat.testBit_or]
  · have z : (eventWord B H).testBit 0 ≠ true := fun e => by
      obtain ⟨h,_,eq,_⟩ := (prefix_bit B H 0).mp e
      omega
    have ne : j ≠ 0 := by omega
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.eq_false_iff.mpr z]
    simp [ne]
  · intro h lt
    have ne : j ≠ h+1 := by omega
    simp only [Nat.testBit_or,Nat.testBit_two_pow,ne,decide_false,Bool.or_false,prefix_bit]
    constructor
    · rintro ⟨k,_,eq,ev⟩
      have e : k = h := by omega
      exact e ▸ ev
    · exact fun ev => ⟨h,lt,rfl,ev⟩

theorem exists_iff (B : Nat → Nat) (start : ∀ t, B t ≠ 1) :
    (∃ E, Model B E) ↔ ∃ t, ¬ Hits (B t) := by
  constructor
  · rintro ⟨E,_,bits⟩
    apply (stops_iff B start).mp
    refine ⟨E,fun k le ev => ?_⟩
    have lt : E < 2^(k+1) := by have h := Nat.lt_two_pow_self (n:=k+1); omega
    have yes := (bits k).mpr ev
    rw [Nat.testBit_lt_two_pow lt] at yes
    contradiction
  · intro bad
    obtain ⟨H,stop⟩ := (stops_iff B start).mpr bad
    refine ⟨eventWord B H,?_,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨h,_,eq,_⟩ := (prefix_bit B H 0).mp e
      omega
    · intro h
      rw [prefix_bit]
      constructor
      · rintro ⟨k,_,eq,ev⟩
        have e : k=h := by omega
        exact e ▸ ev
      · intro ev
        have lt : h < H := Nat.lt_of_not_ge (fun le => stop h le ev)
        exact ⟨h,lt,rfl,ev⟩

def ones (E : Nat) : Nat := ((List.range (E.log2+1)).countP E.testBit)

private theorem count_state (B : Nat → Nat) {E : Nat} (m : Model B E) (h : Nat) :
    (List.range (h+1)).countP E.testBit = (state B h).1 := by
  induction h with
  | zero => simp [state,m.1]
  | succ h ih =>
    by_cases e : event B h
    · have ce : shortcut (state B h).2 = 1 := e
      rw [List.range_succ,List.countP_append,ih]
      simp [state,ce,(m.2 h).mpr e]
    · have ce : shortcut (state B h).2 ≠ 1 := e
      have digit : E.testBit (h+1) = false := Bool.eq_false_iff.mpr (fun x => e ((m.2 h).mp x))
      rw [List.range_succ,List.countP_append,ih]
      simp [state,ce,digit]

/-- The number of occupied bits is exactly the first nonreaching index. -/
theorem first (B : Nat → Nat) (start : ∀ t, B t ≠ 1) {E : Nat} (m : Model B E) :
    (∀ i < ones E, Hits (B i)) ∧ ¬ Hits (B (ones E)) := by
  have count : ones E = (state B E.log2).1 := count_state B m _
  have stable (d : Nat) : (state B (E.log2+d)).1 = (state B E.log2).1 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have lt : E < 2^((E.log2+d)+1) := by
        have a := Nat.lt_log2_self (n:=E)
        exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
      have no : shortcut (state B (E.log2+d)).2 ≠ 1 := fun ev => by
        have yes := (m.2 _).mpr ev
        rw [Nat.testBit_lt_two_pow lt] at yes
        contradiction
      change (state B ((E.log2+d)+1)).1 = _
      simpa only [state,ite_eq_right no] using ih
  have le : E.log2 ≤ E := Nat.log2_le_self _
  have atE := stable (E-E.log2)
  rw [show E.log2+(E-E.log2)=E by omega] at atE
  constructor
  · intro i lt
    exact passed B E.log2 i (count ▸ lt)
  · rw [count,←atE]
    apply integer_model B start E
    intro h ev
    have yes := (m.2 h).mpr ev
    simpa only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] using yes

theorem unique {B : Nat → Nat} {E F : Nat} (a : Model B E) (b : Model B F) : E = F := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => exact a.1.trans b.1.symm
  | succ h =>
    have eq := (a.2 h).trans (b.2 h).symm
    cases he : E.testBit (h+1) <;> cases hf : F.testBit (h+1) <;> simp_all

/-- Only the count of set bits needs an a priori bound. Their positions may be unbounded. -/
theorem finite_cut (B : Nat → Nat) (start : ∀ t, B t ≠ 1) (M : Nat)
    (verified : ∀ i < M, Hits (B i))
    (bound : ∀ E, Model B E → ones E < M) : ∀ i, Hits (B i) := by
  intro i
  apply Classical.byContradiction
  intro bad
  obtain ⟨E,model⟩ := (exists_iff B start).mpr ⟨i,bad⟩
  exact (first B start model).2 (verified _ (bound E model))

#print axioms prefix_extension
#print axioms exists_iff
#print axioms first
#print axioms unique
#print axioms finite_cut
end CollatzConjecture.CollatzCompletionExponent
