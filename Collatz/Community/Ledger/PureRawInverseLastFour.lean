import Collatz.Community.Ledger.PureRawInversePhase

namespace CollatzConjecture.PureRawInverseLastFour
open Function TriplingNineStackedThree
open PureRawInverseComposition PureRawInversePhase

set_option exponentiation.threshold 20000
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000

def seed : Fin 4 → Block := ![
  ⟨38,20,91454898164,75130358476,true⟩,
  ⟨38,19,185510567924,73662041668,true⟩,
  ⟨39,20,202608721908,168437582540,true⟩,
  ⟨39,21,384081002484,236403220580,true⟩
]

def tail : Fin 4 → Block := ![
  ⟨39,30,353338141684,3145580610444460,true⟩,
  ⟨42,33,422057618420,84929370811942436,true⟩,
  ⟨41,32,1796447153140,28309881896616460,true⟩,
  ⟨38,29,44100496372,1048538323394276,true⟩
]

def gradeClass : Fin 4 → ℕ := ![274,9508,15097,15137]
def word (i : Fin 4) : List Block := [tail i,seed i]

private theorem seedValid (i : Fin 4) : Valid (seed i) := by
  fin_cases i <;> constructor <;> decide +kernel

private theorem tailValid (i : Fin 4) : Valid (tail i) := by
  fin_cases i <;> constructor <;> decide +kernel

private theorem wordValid (i : Fin 4) (b : Block) (h : b ∈ word i) : Valid b := by
  simp only [word,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact tailValid i
  · exact seedValid i

private theorem phase (i : Fin 4) :
    Nat.ModEq (9*3^9) ((2:ℕ)^(812+totalClock (word i)+66*gradeClass i)) (deficit (word i)) := by
  have modular :
      Nat.powMod 2 (812+totalClock (word i)+66*gradeClass i) (9*3^9) = deficit (word i)%(9*3^9) := by
    fin_cases i <;> decide +kernel
  simpa only [Nat.ModEq,Nat.powMod_def] using modular

theorem gradeProgressions (i : Fin 4) :
    ∃ first < scale (word i), ∀ v : ℕ, ∃ C : ℕ,
      let t := first+scale (word i)*v
      let B := 2^(812+66*t)-12
      t%19683=gradeClass i ∧ C%576=244 ∧ 4*C<B ∧
        Paired (totalClock (word i)) C B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  have enough : 9+2≤weightPower (word i) := by fin_cases i <;> decide +kernel
  have dyadic : 64∣deficit (word i)+244*scale (word i) := by fin_cases i <;> decide +kernel
  have bound : deficit (word i)+244*scale (word i)≤2^(812+totalClock (word i)) := by
    fin_cases i <;> decide +kernel
  have gain : 4 * 2 ^ totalClock (word i) ≤ scale (word i) := by fin_cases i <;> decide +kernel
  have offset : 12*2^totalClock (word i)<deficit (word i) := by fin_cases i <;> decide +kernel
  have fits (t : ℕ) (_ : 0≤t) :
      deficit (word i)+244*scale (word i)≤2^(812+totalClock (word i)+66*t) :=
    bound.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  obtain ⟨first,small,progression⟩ :=
    purchasesAlong (word i) (wordValid i) 9 (gradeClass i) 0 4
      enough dyadic (phase i) fits (by decide) gain offset
  have classBound : gradeClass i < 19683 := by fin_cases i <;> decide
  refine ⟨first,small,fun v => ?_⟩
  simpa only [Nat.zero_add,show (3:ℕ)^9=19683 by decide,Nat.mod_eq_of_lt classBound]
    using progression v

theorem bounds (i : Fin 4) : totalClock (word i)≤80 ∧ scale (word i)≤3^52 := by
  fin_cases i <;> decide +kernel

#print axioms gradeProgressions
#print axioms bounds
end CollatzConjecture.PureRawInverseLastFour
