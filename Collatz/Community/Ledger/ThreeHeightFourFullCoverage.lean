import Collatz.Community.Ledger.ThreeHeightFourNewLeaves

namespace CollatzConjecture.ThreeHeightFourFullCoverage

open TriplingNineStackedThree ThreeHeightFourNewLeaves
open ThreeHeightFourGateCertificates (Buyer)

set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

private inductive Partition where
  | leaf (index : ℕ)
  | binary (low high : Partition)
  | ternary (low mid high : Partition)

private def Partition.valid : Partition → ℕ → ℕ → Bool
  | .leaf i, a, p =>
    match book[i]? with
    | some l => decide (l.period ∣ p ∧ a % l.period = l.seed)
    | none => false
  | .binary low high, a, p =>
    low.valid a (2*p) && high.valid (a+p) (2*p)
  | .ternary low mid high, a, p =>
    (low.valid a (3*p) && mid.valid (a+p) (3*p)) && high.valid (a+p*2) (3*p)

private def cover : Partition :=
  .ternary
    (.binary
      (.binary
        (.binary
          (.ternary
            (.ternary
              (.leaf 62)
              (.leaf 13)
              (.leaf 12))
            (.ternary
              (.leaf 81)
              (.leaf 61)
              (.ternary
                (.leaf 31)
                (.leaf 176)
                (.leaf 72)))
            (.ternary
              (.leaf 23)
              (.leaf 22)
              (.leaf 11)))
          (.leaf 1))
        (.binary
          (.binary
            (.binary
              (.leaf 50)
              (.leaf 51))
            (.leaf 20))
          (.binary
            (.leaf 19)
            (.leaf 4))))
      (.binary
        (.leaf 3)
        (.ternary
          (.ternary
            (.leaf 12)
            (.leaf 13)
            (.leaf 60))
          (.ternary
            (.ternary
              (.leaf 37)
              (.leaf 38)
              (.leaf 41))
            (.leaf 11)
            (.binary
              (.binary
                (.binary
                  (.leaf 55)
                  (.binary
                    (.leaf 28)
                    (.binary
                      (.binary
                        (.leaf 113)
                        (.leaf 118))
                      (.binary
                        (.binary
                          (.leaf 162)
                          (.leaf 228))
                        (.leaf 115)))))
                (.leaf 133))
              (.leaf 80)))
          (.binary
            (.ternary
              (.leaf 85)
              (.binary
                (.leaf 135)
                (.ternary
                  (.leaf 42)
                  (.leaf 226)
                  (.leaf 122)))
              (.leaf 87))
            (.binary
              (.leaf 70)
              (.ternary
                (.leaf 136)
                (.leaf 86)
                (.leaf 139)))))))
    (.ternary
      (.ternary
        (.leaf 8)
        (.leaf 9)
        (.leaf 10))
      (.binary
        (.leaf 5)
        (.binary
          (.ternary
            (.ternary
              (.ternary
                (.leaf 96)
                (.leaf 92)
                (.leaf 95))
              (.ternary
                (.leaf 89)
                (.leaf 98)
                (.ternary
                  (.leaf 180)
                  (.leaf 177)
                  (.leaf 182)))
              (.ternary
                (.leaf 141)
                (.leaf 143)
                (.leaf 140)))
            (.ternary
              (.leaf 46)
              (.ternary
                (.leaf 196)
                (.leaf 102)
                (.leaf 91))
              (.leaf 71))
            (.leaf 24))
          (.binary
            (.binary
              (.leaf 21)
              (.binary
                (.leaf 52)
                (.leaf 54)))
            (.leaf 0))))
      (.ternary
        (.ternary
          (.leaf 34)
          (.leaf 30)
          (.leaf 47))
        (.binary
          (.binary
            (.binary
              (.binary
                (.binary
                  (.binary
                    (.binary
                      (.leaf 123)
                      (.leaf 69))
                    (.binary
                      (.leaf 64)
                      (.leaf 125)))
                  (.leaf 191))
                (.binary
                  (.binary
                    (.leaf 76)
                    (.ternary
                      (.leaf 243)
                      (.ternary
                        (.leaf 94)
                        (.leaf 99)
                        (.leaf 97))
                      (.leaf 224)))
                  (.leaf 193)))
              (.leaf 1))
            (.leaf 56))
          (.binary
            (.leaf 16)
            (.ternary
              (.binary
                (.leaf 174)
                (.binary
                  (.leaf 225)
                  (.leaf 227)))
              (.ternary
                (.leaf 147)
                (.leaf 146)
                (.leaf 93))
              (.ternary
                (.leaf 97)
                (.leaf 94)
                (.leaf 99)))))
        (.binary
          (.ternary
            (.ternary
              (.leaf 101)
              (.leaf 144)
              (.leaf 145))
            (.leaf 33)
            (.leaf 39))
          (.binary
            (.binary
              (.leaf 1)
              (.leaf 83))
            (.leaf 63)))))
    (.binary
      (.binary
        (.leaf 2)
        (.binary
          (.ternary
            (.binary
              (.binary
                (.binary
                  (.binary
                    (.leaf 223)
                    (.leaf 67))
                  (.binary
                    (.binary
                      (.binary
                        (.leaf 158)
                        (.leaf 232))
                      (.binary
                        (.leaf 230)
                        (.leaf 165)))
                    (.binary
                      (.binary
                        (.leaf 231)
                        (.binary
                          (.leaf 202)
                          (.leaf 208)))
                      (.leaf 110))))
                (.leaf 120))
              (.binary
                (.binary
                  (.binary
                    (.leaf 69)
                    (.binary
                      (.leaf 103)
                      (.binary
                        (.leaf 152)
                        (.leaf 161))))
                  (.leaf 78))
                (.ternary
                  (.leaf 194)
                  (.leaf 195)
                  (.ternary
                    (.leaf 49)
                    (.leaf 121)
                    (.leaf 32)))))
            (.ternary
              (.leaf 84)
              (.leaf 82)
              (.leaf 59))
            (.leaf 17))
          (.leaf 1)))
      (.binary
        (.binary
          (.binary
            (.leaf 18)
            (.binary
              (.ternary
                (.binary
                  (.binary
                    (.ternary
                      (.ternary
                        (.leaf 44)
                        (.leaf 43)
                        (.leaf 40))
                      (.leaf 57)
                      (.ternary
                        (.leaf 73)
                        (.leaf 247)
                        (.leaf 36)))
                    (.binary
                      (.leaf 106)
                      (.leaf 187)))
                  (.leaf 173))
                (.binary
                  (.ternary
                    (.ternary
                      (.leaf 242)
                      (.leaf 49)
                      (.leaf 32))
                    (.ternary
                      (.ternary
                        (.leaf 100)
                        (.leaf 88)
                        (.ternary
                          (.leaf 181)
                          (.leaf 178)
                          (.leaf 179)))
                      (.leaf 245)
                      (.leaf 246))
                    (.ternary
                      (.leaf 244)
                      (.leaf 35)
                      (.leaf 45)))
                  (.ternary
                    (.leaf 234)
                    (.leaf 235)
                    (.leaf 236)))
                (.ternary
                  (.leaf 58)
                  (.ternary
                    (.leaf 239)
                    (.leaf 240)
                    (.leaf 241))
                  (.leaf 138)))
              (.binary
                (.leaf 28)
                (.leaf 77))))
          (.leaf 7))
        (.binary
          (.leaf 0)
          (.leaf 6))))

private theorem cover_valid : cover.valid 0 1 = true := by
  decide +kernel

private theorem split_index (a p k r : ℕ) :
    a+p*k = (a+p*(k%r))+(r*p)*(k/r) := by
  calc
    _ = a + p * (k % r + r * (k/r)) :=
      congrArg (fun j : ℕ => a+p*j) (Nat.mod_add_div k r).symm
    _ = _ := by ring

private theorem Partition.sound {tree : Partition} {a p k : ℕ}
    (ok : tree.valid a p = true) : accepts (a+p*k) = true := by
  induction tree generalizing a p k with
  | leaf i =>
    unfold Partition.valid at ok
    cases eq : book[i]? with
    | none => simp [eq] at ok
    | some l =>
      rw [eq] at ok
      obtain ⟨⟨w,div⟩,phase⟩ := of_decide_eq_true ok
      apply List.any_eq_true.mpr
      refine ⟨l,List.mem_of_getElem? eq,decide_eq_true ?_⟩
      rw [div,Nat.mul_assoc,Nat.add_mul_mod_self_left,phase]
  | binary lo hi ihLo ihHi =>
    obtain ⟨okLo,okHi⟩ := Bool.and_eq_true_iff.mp ok
    have eq := split_index a p k 2
    have phase : k%2=0 ∨ k%2=1 := by omega
    rcases phase with phase|phase
    · rw [eq,phase,Nat.mul_zero,Nat.add_zero]
      exact ihLo okLo
    · rw [eq,phase,Nat.mul_one]
      exact ihHi okHi
  | ternary lo mid hi ihLo ihMid ihHi =>
    obtain ⟨left,okHi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨okLo,okMid⟩ := Bool.and_eq_true_iff.mp left
    have eq := split_index a p k 3
    have phase : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases phase with phase|phase|phase
    · rw [eq,phase,Nat.mul_zero,Nat.add_zero]
      exact ihLo okLo
    · rw [eq,phase,Nat.mul_one]
      exact ihMid okMid
    · rw [eq,phase]
      exact ihHi okHi

theorem covered_all (q : ℕ) : accepts q = true := by
  simpa only [one_mul,zero_add] using Partition.sound (k:=q) cover_valid

/-- A buyer for the safe helpers settles the whole physical row-303 height-four family. -/
theorem pay_all {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (q : ℕ) (buy : Buyer P (91+288*q)) :
    P (91+288*q) ↔ P (9*(91+288*q)-1) :=
  pay inv (covered_all q) buy

#print axioms covered_all
#print axioms pay_all

end CollatzConjecture.ThreeHeightFourFullCoverage
