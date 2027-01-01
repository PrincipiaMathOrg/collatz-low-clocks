import Collatz.Community.Ledger.Row314Exact64Coverage
import Collatz.Community.Ledger.Row314Exact64Wallet0
import Collatz.Community.Ledger.Row314Exact64Wallet1
import Collatz.Community.Ledger.Row314Exact64Wallet2
import Collatz.Community.Ledger.Row314Exact64Wallet3

namespace CollatzConjecture.Row314Exact64Finite

open Row314SmallerTransfers (Meets)

private theorem priceAt (t : ℕ) : ∀ i : ℕ, i < 32 → stock (donor i t) < 2^65*source t
  | 0, _ => smaller0 t
  | 1, _ => smaller1 t
  | 2, _ => smaller2 t
  | 3, _ => smaller3 t
  | 4, _ => smaller4 t
  | 5, _ => smaller5 t
  | 6, _ => smaller6 t
  | 7, _ => smaller7 t
  | 8, _ => smaller8 t
  | 9, _ => smaller9 t
  | 10, _ => smaller10 t
  | 11, _ => smaller11 t
  | 12, _ => smaller12 t
  | 13, _ => smaller13 t
  | 14, _ => smaller14 t
  | 15, _ => smaller15 t
  | 16, _ => smaller16 t
  | 17, _ => smaller17 t
  | 18, _ => smaller18 t
  | 19, _ => smaller19 t
  | 20, _ => smaller20 t
  | 21, _ => smaller21 t
  | 22, _ => smaller22 t
  | 23, _ => smaller23 t
  | 24, _ => smaller24 t
  | 25, _ => smaller25 t
  | 26, _ => smaller26 t
  | 27, _ => smaller27 t
  | 28, _ => smaller28 t
  | 29, _ => smaller29 t
  | 30, _ => smaller30 t
  | 31, _ => smaller31 t
  | i+32, h => by omega

private theorem validAt (t : ℕ) : ∀ i : ℕ, i < 32 → 0<donor i t ∧ donor i t%9=1
  | 0, _ => by rw [donorVal0]; omega
  | 1, _ => by rw [donorVal1]; omega
  | 2, _ => by rw [donorVal2]; omega
  | 3, _ => by rw [donorVal3]; omega
  | 4, _ => by rw [donorVal4]; omega
  | 5, _ => by rw [donorVal5]; omega
  | 6, _ => by rw [donorVal6]; omega
  | 7, _ => by rw [donorVal7]; omega
  | 8, _ => by rw [donorVal8]; omega
  | 9, _ => by rw [donorVal9]; omega
  | 10, _ => by rw [donorVal10]; omega
  | 11, _ => by rw [donorVal11]; omega
  | 12, _ => by rw [donorVal12]; omega
  | 13, _ => by rw [donorVal13]; omega
  | 14, _ => by rw [donorVal14]; omega
  | 15, _ => by rw [donorVal15]; omega
  | 16, _ => by rw [donorVal16]; omega
  | 17, _ => by rw [donorVal17]; omega
  | 18, _ => by rw [donorVal18]; omega
  | 19, _ => by rw [donorVal19]; omega
  | 20, _ => by rw [donorVal20]; omega
  | 21, _ => by rw [donorVal21]; omega
  | 22, _ => by rw [donorVal22]; omega
  | 23, _ => by rw [donorVal23]; omega
  | 24, _ => by rw [donorVal24]; omega
  | 25, _ => by rw [donorVal25]; omega
  | 26, _ => by rw [donorVal26]; omega
  | 27, _ => by rw [donorVal27]; omega
  | 28, _ => by rw [donorVal28]; omega
  | 29, _ => by rw [donorVal29]; omega
  | 30, _ => by rw [donorVal30]; omega
  | 31, _ => by rw [donorVal31]; omega
  | i+32, h => by omega

/-- Both original source ports have the same strictly cheaper physical donor. -/
theorem finite (t : ℕ) (phase : t%4=1 ∨ t%8=2) :
    ∃ d : ℕ, 0<d ∧ d%9=1 ∧ stock d < 2^65*source t ∧
      ((Meets (source t) d ∧ Meets (9*source t-1) (9*d-1)) ∨
       (Meets (source t) (9*d-1) ∧ Meets (9*source t-1) d)) := by
  obtain ⟨i,hi,edge⟩ := covered t phase
  obtain ⟨pos,unit⟩ := validAt t i hi
  exact ⟨donor i t,pos,unit,priceAt t i hi,edge⟩

#print axioms finite

end CollatzConjecture.Row314Exact64Finite
