import Collatz.Community.Ledger.DeepTowerBinaryBudget

/-!
# Binary comparisons at the physical parent

Each certificate starts at the two physical arms of one entire affine row.
A leaf either joins the arms or sends both to positive labels covered by
the finite binary budget. The checker verifies the price of each binary
comparison against the original parent, including the calls used for a
terminal label. Both directions of a binary comparison may be used.
-/

namespace CollatzConjecture.PhysicalBinaryWindow

open private F Aff atIndex aligns aligns_sound residue residue_sound oddEdge evenEdge freeJump
  from Collatz.Community.Ledger.DeepTowerBinaryBudget

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

/-- The same comparison on every row. Its ternary form has endpoints
`3^(s+2)*w-1` and `3^(s+3)*w-1` when `u=2^s*w`. -/
def Edge (P : ℕ → Prop) (u : ℕ) : Prop := P (4*u-1) ↔ P (8*u-1)

/-- Binary comparisons through a rational bound on the physical parent. -/
def Window (P : ℕ → Prop) (d cap : ℕ) : Prop :=
  ∀ u : ℕ, 0 < u → d*u ≤ cap → Edge P u

private def fits (d : ℕ) (u cap : Aff) : Bool := decide (d*u.1 ≤ cap.1 ∧ d*u.2 ≤ cap.2)

private theorem fits_sound {d : ℕ} {u cap : Aff} (h : fits d u cap = true) (t : ℕ) :
    d*atIndex u t ≤ atIndex cap t := by
  obtain ⟨s,b⟩ := of_decide_eq_true h
  change d*(u.1*t+u.2) ≤ cap.1*t+cap.2
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right t s) b

private inductive Move where
  | halfOdd | invHalfOdd | toThree | toTwo | freeUp | freeDown | binaryUp | binaryDown

private def decode : Char → Option Move
  | 'A' => some .halfOdd
  | 'a' => some .invHalfOdd
  | 'B' => some .toThree
  | 'b' => some .toTwo
  | 'J' => some .freeUp
  | 'j' => some .freeDown
  | 'P' => some .binaryUp
  | 'p' => some .binaryDown
  | _ => none

private def next (m : Move) (x : Aff) : Aff :=
  match m with
  | .halfOdd => (x.1/2,(x.2+1)/2)
  | .invHalfOdd => (2*x.1,2*x.2-1)
  | .toThree => (3*x.1/2,3*x.2/2)
  | .toTwo => (2*x.1/3,2*x.2/3)
  | .freeUp => (3*x.1,3*x.2)
  | .freeDown => (x.1/3,x.2/3)
  | .binaryUp => (2*x.1,2*x.2)
  | .binaryDown => (x.1/2,x.2/2)

private def priced (d : ℕ) (cap smaller larger : Aff) : Bool :=
  let u : Aff := (smaller.1/4,smaller.2/4)
  decide (0<u.2) && aligns 4 u 0 1 smaller && aligns 8 u 0 1 larger && fits d u cap

private def legal (m : Move) (d : ℕ) (cap x y : Aff) : Bool :=
  match m with
  | .halfOdd => aligns 1 x 1 2 y
  | .invHalfOdd => aligns 1 y 1 2 x
  | .toThree => decide (0<x.2) && aligns 3 x 0 2 y
  | .toTwo => decide (0<y.2) && aligns 3 y 0 2 x
  | .freeUp => residue x 4 3 && aligns 3 x 0 1 y
  | .freeDown => residue y 4 3 && aligns 3 y 0 1 x
  | .binaryUp => priced d cap x y
  | .binaryDown => priced d cap y x

private theorem positive_at {x : Aff} (h : 0<x.2) (t : ℕ) : 0<atIndex x t := by
  change 0<x.1*t+x.2
  omega

private theorem priced_sound {P : ℕ → Prop} {d : ℕ} {cap x y : Aff}
    (h : priced d cap x y = true) (t : ℕ) (bank : Window P d (atIndex cap t)) :
    F P (atIndex x t) ↔ F P (atIndex y t) := by
  let u : Aff := (x.1/4,x.2/4)
  obtain ⟨ab,price⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ap,e8⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨p,e4⟩ := Bool.and_eq_true_iff.mp ap
  have h4 : 4*atIndex u t=atIndex x t := by simpa using aligns_sound e4 t
  have h8 : 8*atIndex u t=atIndex y t := by simpa using aligns_sound e8 t
  rw [←h4,←h8]
  exact bank _ (positive_at (x:=u) (of_decide_eq_true p) t) (fits_sound price t)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem legal_sound {d : ℕ} {cap x y : Aff} (m : Move)
    (h : legal m d cap x y = true) (t : ℕ) (bank : Window P d (atIndex cap t)) :
    F P (atIndex x t) ↔ F P (atIndex y t) := by
  cases m with
  | halfOdd => exact oddEdge hp (by simpa using aligns_sound h t)
  | invHalfOdd => exact (oddEdge hp (by simpa using aligns_sound h t)).symm
  | toThree =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp h
    exact evenEdge hp (positive_at (of_decide_eq_true p) t) (by simpa using aligns_sound e t)
  | toTwo =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp h
    exact (evenEdge hp (positive_at (of_decide_eq_true p) t) (by simpa using aligns_sound e t)).symm
  | freeUp =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp h
    have eqn : 3*atIndex x t=atIndex y t := by simpa using aligns_sound e t
    rw [←eqn]
    exact freeJump hp (residue_sound p t)
  | freeDown =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp h
    have eqn : 3*atIndex y t=atIndex x t := by simpa using aligns_sound e t
    rw [←eqn]
    exact (freeJump hp (residue_sound p t)).symm
  | binaryUp => exact priced_sound h t bank
  | binaryDown => exact (priced_sound h t bank).symm

private def walk (d : ℕ) (cap x : Aff) : List Char → Option Aff
  | [] => some x
  | c::w => do
    let m ← decode c
    let y := next m x
    if legal m d cap x y then walk d cap y w else none

private theorem walk_sound (w : List Char) (d : ℕ) (cap x z : Aff)
    (h : walk d cap x w = some z) (t : ℕ) (bank : Window P d (atIndex cap t)) :
    F P (atIndex x t) ↔ F P (atIndex z t) := by
  induction w generalizing x with
  | nil =>
    have e : x=z := Option.some.inj h
    rw [e]
  | cons c w ih =>
    cases m : decode c with
    | none => simp [walk,m] at h
    | some op =>
      by_cases ok : legal op d cap x (next op x) = true
      · have trail : walk d cap (next op x) w = some z := by simpa [walk,m,ok] using h
        exact (legal_sound hp op ok t bank).trans (ih _ trail)
      · simp [walk,m,ok] at h

private inductive Certificate
  | leaf (smallEnds : Bool) (lower upper : String)
  | two (a b : Certificate)
  | three (a b c : Certificate)

private def branch (p : Aff) (s i : ℕ) : Aff := (p.1*s,p.1*i+p.2)

omit hp in
private theorem eval_branch (p : Aff) (s i t : ℕ) :
    atIndex (branch p s i) t=atIndex p (s*t+i) := by
  change p.1*s*t+(p.1*i+p.2)=p.1*(s*t+i)+p.2
  ring

private def scale (d : ℕ) (x : Aff) : Aff := (d*x.1,d*x.2)

omit hp in
private theorem eval_scale (d : ℕ) (x : Aff) (t : ℕ) :
    atIndex (scale d x) t=d*atIndex x t := by
  change d*x.1*t+d*x.2=d*(x.1*t+x.2)
  ring

private def DStatement (P : ℕ → Prop) (root : Aff) : Prop :=
  ∀ t : ℕ, Window P 9 (8*atIndex root t) → ∃ y : ℕ, 2≤y ∧ y < atIndex root t ∧
    (F P y ↔ F P (atIndex root t))

private def decreases (x : Aff) (w : String) : Bool :=
  match walk 9 (scale 8 x) x w.toList with
  | some y => decide (2≤y.2 ∧ y.1≤x.1 ∧ y.2<x.2)
  | none => false

private theorem decreases_sound {x : Aff} {w : String} (ok : decreases x w = true) :
    DStatement P x := by
  cases route : walk 9 (scale 8 x) x w.toList with
  | none => simp [decreases,route] at ok
  | some y =>
    have h : 2≤y.2 ∧ y.1≤x.1 ∧ y.2<x.2 := by simpa [decreases,route] using ok
    intro t cash
    refine ⟨atIndex y t, ?_, ?_, (walk_sound hp _ _ _ _ _ route t (by rwa [eval_scale])).symm⟩
    · change 2≤y.1*t+y.2
      omega
    · change y.1*t+y.2 < x.1*t+x.2
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t h.2.1) h.2.2

private def certifiedDescent (x : Aff) : Certificate → Bool
  | .leaf _ w _ => decreases x w
  | .two a b => certifiedDescent (branch x 2 0) a && certifiedDescent (branch x 2 1) b
  | .three a b c => certifiedDescent (branch x 3 0) a && certifiedDescent (branch x 3 1) b &&
      certifiedDescent (branch x 3 2) c

omit hp in
private theorem descent_branch {x : Aff} {s i t : ℕ} (h : DStatement P (branch x s i))
    (e : t=s*(t/s)+i) (cash : Window P 9 (8*atIndex x t)) :
    ∃ y, 2≤y ∧ y<atIndex x t ∧ (F P y ↔ F P (atIndex x t)) := by
  have hs := h (t/s)
  rw [eval_branch,←e] at hs
  exact hs cash

private theorem dcert_sound (c : Certificate) (x : Aff) (ok : certifiedDescent x c = true) :
    DStatement P x := by
  induction c generalizing x with
  | leaf _ _ _ => exact decreases_sound hp ok
  | two a b ha hb =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    intro t cash
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · exact descent_branch (ha _ l) (by omega) cash
    · exact descent_branch (hb _ r) (by omega) cash
  | three a b c ha hb hc =>
    obtain ⟨lr,s⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp lr
    intro t cash
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
    · exact descent_branch (ha _ l) (by omega) cash
    · exact descent_branch (hb _ r) (by omega) cash
    · exact descent_branch (hc _ s) (by omega) cash

private def descentCert : Certificate :=
  (.two
    (.leaf false "A" "")
    (.two
      (.two
        (.three
          (.two
            (.leaf false "BBj" "")
            (.two
              (.two
                (.three
                  (.leaf false "BBAp" "")
                  (.leaf false "BBAp" "")
                  (.leaf false "BBAp" ""))
                (.two
                  (.three
                    (.three
                      (.two
                        (.leaf false "BBABBABA" "")
                        (.leaf false "PabbPPBBBBABBAABAAAA" ""))
                      (.leaf false "Pabbbp" "")
                      (.two
                        (.leaf false "BBABBABA" "")
                        (.leaf false "PabbPPBBBBABBAABAAAA" "")))
                    (.three
                      (.leaf false "PBPBBBJbbbbbabbbpBBjA" "")
                      (.two
                        (.leaf false "BBABBABA" "")
                        (.two
                          (.three
                            (.leaf false "PaJbbabbbpBBAA" "")
                            (.leaf false "BBAPaJbababbabbbpBBAAp" "")
                            (.two
                              (.two
                                (.three
                                  (.leaf false "aJbabbabbbpBBj" "")
                                  (.two
                                    (.leaf false "BBABBABBAp" "")
                                    (.three
                                      (.leaf false "BBAPaJbababbabbabbbpBBAAp" "")
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" ""))
                                      (.leaf false "PaJbbabbabbbpBBAA" "")))
                                  (.leaf false "PBPBBBJbbbbbabbabbbpBBjA" ""))
                                (.three
                                  (.leaf false "PBPBBBJbbbbbabbabbbpBBjA" "")
                                  (.leaf false "aJbabbabbbpBBj" "")
                                  (.two
                                    (.leaf false "BBABBABBABj" "")
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbpBBBAABABBjA" ""))
                                      (.leaf false "PaJbbabbabbbpBBAA" "")
                                      (.leaf false "BBAPaJbababbabbabbbpBBAAp" "")))))
                              (.leaf false "BBABBABBj" "")))
                          (.leaf false "BBABBAp" "")))
                      (.leaf false "aJbabbbpBBj" ""))
                    (.three
                      (.two
                        (.leaf false "BBABBABA" "")
                        (.two
                          (.leaf false "BBABBAp" "")
                          (.three
                            (.two
                              (.two
                                (.two
                                  (.three
                                    (.three
                                      (.leaf false "PaJbaababbbbbppp" "")
                                      (.two
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbpBBjA" "")
                                        (.leaf false "BBABBABBABABA" ""))
                                      (.leaf false "aJbababababbbpBBAAA" ""))
                                    (.three
                                      (.leaf false "PPaJbabbbabbbpBBAABABA" "")
                                      (.two
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbpBBjA" ""))
                                      (.leaf false "PababababbbpBBAA" ""))
                                    (.two
                                      (.three
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABABA" ""))
                                      (.three
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbpBBjA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbpBBjA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbpBBjA" ""))))
                                  (.three
                                    (.leaf false "BBABBABBABj" "")
                                    (.leaf false "BBABBABBABj" "")
                                    (.leaf false "BBABBABBABj" "")))
                                (.two
                                  (.three
                                    (.three
                                      (.leaf false "PababababbbpBBAA" "")
                                      (.leaf false "PPaJbabbbabbbpBBAABABA" "")
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" "")))
                                    (.two
                                      (.three
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" ""))
                                      (.three
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "BBABBABBABBAA" "")))
                                    (.three
                                      (.leaf false "PaJbaababbbbbppp" "")
                                      (.two
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "BBABBABBABBAA" ""))
                                      (.leaf false "aJbababababbbpBBAAA" "")))
                                  (.three
                                    (.leaf false "BBABBABBAp" "")
                                    (.leaf false "BBABBABBAp" "")
                                    (.leaf false "BBABBABBAp" ""))))
                              (.leaf false "BBABBABBj" ""))
                            (.two
                              (.leaf false "BBABBABBj" "")
                              (.two
                                (.three
                                  (.leaf false "PabababbbpBBj" "")
                                  (.two
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbpBBjA" ""))
                                      (.leaf false "BBABBAPPaJbaabababbbbbbbbppp" "")
                                      (.two
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbpBBjA" "")))
                                    (.leaf false "BBABBABBABj" ""))
                                  (.leaf false "BBAPaJbababbbabbbpBBjA" ""))
                                (.three
                                  (.leaf false "BBAPaJbababbbabbbpBBjA" "")
                                  (.leaf false "PabababbbpBBj" "")
                                  (.two
                                    (.leaf false "BBABBABBAp" "")
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" ""))
                                      (.leaf false "BBABBAPPaJbaabababbbbbbbbppp" "")
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" "")))))))
                            (.leaf false "PPaJbabbbbpBBBAAABj" ""))))
                      (.two
                        (.two
                          (.three
                            (.two
                              (.two
                                (.two
                                  (.three
                                    (.leaf false "BBABBABBAp" "")
                                    (.leaf false "BBABBABBAp" "")
                                    (.leaf false "BBABBABBAp" ""))
                                  (.three
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" ""))
                                      (.two
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "BBABBABBABBAA" ""))
                                      (.leaf false "BaJaababbbbabbbpBBAABj" ""))
                                    (.two
                                      (.three
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" ""))
                                      (.three
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "BBABBABBABBAA" "")))
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" ""))
                                      (.leaf false "Pababbabbbp" "")
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" "")))))
                                (.two
                                  (.three
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbbp" ""))
                                      (.leaf false "Pababbabbbp" "")
                                      (.two
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbbp" "")))
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbbp" "")
                                        (.leaf false "BBABBABBABABA" ""))
                                      (.leaf false "BaJaababbbbabbbpBBAABj" "")
                                      (.two
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbbp" "")
                                        (.leaf false "BBABBABBABABA" "")))
                                    (.two
                                      (.three
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABABA" ""))
                                      (.three
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbbp" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbbp" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbbp" ""))))
                                  (.three
                                    (.leaf false "BBABBABBABj" "")
                                    (.leaf false "BBABBABBABj" "")
                                    (.leaf false "BBABBABBABj" ""))))
                              (.leaf false "BBABBABBj" ""))
                            (.two
                              (.leaf false "BBABBABBj" "")
                              (.two
                                (.two
                                  (.three
                                    (.three
                                      (.two
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "BBABBABBABBAA" ""))
                                      (.leaf false "PababbPabbbpBBAA" "")
                                      (.two
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "BBABBABBABBAA" "")))
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" ""))
                                      (.two
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "BBABBABBABBAA" ""))
                                      (.leaf false "BBAPaJbaaabbbbabbbbpBBBAABAA" ""))
                                    (.three
                                      (.leaf false "PababaababbbpBBAAA" "")
                                      (.two
                                        (.leaf false "BBABBABBABBAA" "")
                                        (.leaf false "PBPBBBABBBAAAppabb" ""))
                                      (.two
                                        (.leaf false "PBPBBBABBBAAAppabb" "")
                                        (.leaf false "BBABBABBABBAA" ""))))
                                  (.three
                                    (.leaf false "BBABBABBAp" "")
                                    (.leaf false "BBABBABBAp" "")
                                    (.leaf false "BBABBABBAp" "")))
                                (.two
                                  (.three
                                    (.leaf false "BBABBABBABj" "")
                                    (.leaf false "BBABBABBABj" "")
                                    (.leaf false "BBABBABBABj" ""))
                                  (.three
                                    (.three
                                      (.leaf false "PababbPabbbpBBAA" "")
                                      (.two
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbpp" "")
                                        (.leaf false "BBABBABBABABA" ""))
                                      (.two
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbpp" "")))
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbpp" "")
                                        (.leaf false "BBABBABBABABA" ""))
                                      (.leaf false "BBAPaJbaaabbbbabbbbpBBBAABAA" "")
                                      (.two
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbpp" "")
                                        (.leaf false "BBABBABBABABA" "")))
                                    (.three
                                      (.two
                                        (.leaf false "BBABBABBABABA" "")
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbpp" ""))
                                      (.two
                                        (.leaf false "BBABBABBABAPaJaabbbabbbbabbbbpp" "")
                                        (.leaf false "BBABBABBABABA" ""))
                                      (.leaf false "PababaababbbpBBAAA" ""))))))
                            (.leaf false "Pababbbp" ""))
                          (.leaf false "BBABBAp" ""))
                        (.leaf false "BBABBABA" ""))
                      (.leaf false "BBAPaJbababbbbpBBBAAj" "")))
                  (.three
                    (.leaf false "BBABBj" "")
                    (.leaf false "BBABBj" "")
                    (.leaf false "BBABBj" ""))))
              (.leaf false "BBABA" "")))
          (.leaf false "b" "")
          (.two
            (.leaf false "BBj" "")
            (.two
              (.leaf false "BBABA" "")
              (.three
                (.leaf false "BBAPPababbbpBBjA" "")
                (.two
                  (.two
                    (.leaf false "BBABBj" "")
                    (.three
                      (.two
                        (.two
                          (.leaf false "BBABBAp" "")
                          (.two
                            (.three
                              (.leaf false "BBABBABBj" "")
                              (.leaf false "BBABBABBj" "")
                              (.leaf false "BBABBABBj" ""))
                            (.three
                              (.leaf false "aJbbPBBBABBBAAApp" "")
                              (.leaf false "aJbbPBBBABBBAAApp" "")
                              (.leaf false "aJbbPBBBABBBAAApp" ""))))
                        (.leaf false "BBABBABA" ""))
                      (.two
                        (.leaf false "BBABBABA" "")
                        (.two
                          (.leaf false "BBABBAp" "")
                          (.three
                            (.leaf false "BBAPPababbabbbpBBAA" "")
                            (.leaf false "aJbbabbbp" "")
                            (.two
                              (.leaf false "aJbbPBBBABBBAAApp" "")
                              (.leaf false "BBABBABBj" "")))))
                      (.leaf false "PPabbbpBBj" "")))
                  (.leaf false "BBAp" ""))
                (.leaf false "abb" "")))))
        (.leaf false "p" ""))
      (.leaf false "BA" "")))

private theorem global_descent : DStatement P (1,3) :=
  dcert_sound hp descentCert _ (by decide +kernel)


/-- Every label up to N is fixed by the two-way binary comparisons at positive
parameters satisfying 9*u ≤ 8*(N+1). The descending paths use both directions. -/
theorem labels_through (N : ℕ) (bank : Window P 9 (8*(N+1))) (n : ℕ) (pos : 0<n) (bound : n≤N) :
    P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases one : n=1
    · rw [one]
    · let t := n-2
      have val : atIndex (1,3) t=n+1 := by change 1*(n-2)+3=n+1; omega
      have cover := global_descent (P:=P) hp t
      rw [val] at cover
      obtain ⟨y,py,lt,edge⟩ := cover (fun u pu fee => bank u pu (by omega))
      have h := ih (y-1) (by omega) (by omega) (by omega)
      simpa only [F,Nat.add_sub_cancel] using edge.symm.trans h

private def small (d : ℕ) (cap x : Aff) : Bool :=
  decide (2 ≤ x.2) && fits (8*d) x (scale 9 cap)

omit hp in
private theorem CalcPrice (d u x c : ℕ) (h : 9*u≤8*x) (p : 8*d*x≤9*c) : d*u≤c := by
  have t := Nat.mul_le_mul_left d h
  rw [show d*(9*u)=9*(d*u) by ring, show d*(8*x)=8*d*x by ring] at t
  omega

private theorem small_sound {d : ℕ} {cap x : Aff} (ok : small d cap x = true)
    (t : ℕ) (bank : Window P d (atIndex cap t)) : F P (atIndex x t) ↔ P 1 := by
  obtain ⟨hx,price⟩ := Bool.and_eq_true_iff.mp ok
  have two : 2≤x.2 := of_decide_eq_true hx
  let n := atIndex x t-1
  have nx : n+1=atIndex x t := by change x.1*t+x.2-1+1=x.1*t+x.2; omega
  have pn : 0<n := by change 0<x.1*t+x.2-1; omega
  apply labels_through hp n _ n pn le_rfl
  intro u pu fee
  rw [nx] at fee
  have h := CalcPrice d u (atIndex x t) (atIndex cap t) fee
  have pr := fits_sound price t
  rw [eval_scale] at pr
  exact bank u pu (h pr)

private def left (b : Aff) : Aff := (b.1,b.2+1)
private def right (b : Aff) : Aff := (4*b.1,4*b.2)
private def pairOK (bothSmall : Bool) (d : ℕ) (b cap : Aff) (l h : String) : Bool :=
  match walk d cap (left b) l.toList, walk d cap (right b) h.toList with
  | some x,some y => if bothSmall then small d cap x && small d cap y else decide (x=y)
  | _,_ => false

private def Statement (P : ℕ → Prop) (d : ℕ) (b cap : Aff) : Prop :=
  ∀ t : ℕ, Window P d (atIndex cap t) → (P (atIndex b t) ↔ P (4*atIndex b t-1))

private theorem pair_sound (smallEnds : Bool) (d : ℕ) (b cap : Aff) (l r : String)
    (ok : pairOK smallEnds d b cap l r = true) : Statement P d b cap := by
  intro t bank
  cases ex : walk d cap (left b) l.toList with
  | none => simp [pairOK,ex] at ok
  | some x =>
    cases ey : walk d cap (right b) r.toList with
    | none => simp [pairOK,ex,ey] at ok
    | some y =>
      have conn : F P (atIndex x t) ↔ F P (atIndex y t) := by
        cases smallEnds with
        | false =>
          have e : x=y := by simpa [pairOK,ex,ey] using ok
          rw [e]
        | true =>
          have h : small d cap x = true ∧ small d cap y = true := by
            simpa [pairOK,ex,ey] using ok
          exact (small_sound hp h.1 t bank).trans (small_sound hp h.2 t bank).symm
      have lx : atIndex (left b) t=atIndex b t+1 := by change b.1*t+(b.2+1)=b.1*t+b.2+1; omega
      have rx : atIndex (right b) t=4*atIndex b t := by change (4*b.1)*t+4*b.2=4*(b.1*t+b.2); ring
      have route := (walk_sound hp _ _ _ _ _ ex t bank).trans
        (conn.trans (walk_sound hp _ _ _ _ _ ey t bank).symm)
      simpa only [lx,rx,F,Nat.add_sub_cancel] using route

private def verify (d : ℕ) (b cap : Aff) : Certificate → Bool
  | .leaf z l r => pairOK z d b cap l r
  | .two x y => verify d (branch b 2 0) (branch cap 2 0) x &&
      verify d (branch b 2 1) (branch cap 2 1) y
  | .three x y z => verify d (branch b 3 0) (branch cap 3 0) x &&
      verify d (branch b 3 1) (branch cap 3 1) y &&
      verify d (branch b 3 2) (branch cap 3 2) z

omit hp in
private theorem from_branch {d : ℕ} {b cap : Aff} {s i t : ℕ}
    (h : Statement P d (branch b s i) (branch cap s i)) (e : t=s*(t/s)+i)
    (cash : Window P d (atIndex cap t)) : P (atIndex b t) ↔ P (4*atIndex b t-1) := by
  have specialize := h (t/s)
  rw [eval_branch,eval_branch,←e] at specialize
  exact specialize cash

private theorem verify_sound (c : Certificate) (d : ℕ) (b cap : Aff)
    (ok : verify d b cap c = true) : Statement P d b cap := by
  induction c generalizing b cap with
  | leaf s l r => exact pair_sound hp s d b cap l r ok
  | two a z ih0 ih1 =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    intro t cash
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · exact from_branch (ih0 _ _ u) (by omega) cash
    · exact from_branch (ih1 _ _ v) (by omega) cash
  | three a z c ih0 ih1 ih2 =>
    obtain ⟨uv,w⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp uv
    intro t cash
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
    · exact from_branch (ih0 _ _ u) (by omega) cash
    · exact from_branch (ih1 _ _ v) (by omega) cash
    · exact from_branch (ih2 _ _ w) (by omega) cash

private def cert214 : Certificate :=
  (.two
    (.leaf true "Ab" "pBBjAp")
    (.two
      (.leaf true "A" "pBBAABAA")
      (.two
        (.two
          (.three
            (.leaf true "A" "pBBAABABj")
            (.leaf true "A" "pBBAABABj")
            (.leaf true "A" "pBBAABABj"))
          (.two
            (.three
              (.leaf true "A" "pBBAABABABA")
              (.leaf true "A" "pBBAABABABA")
              (.leaf true "A" "pBBAABABABA"))
            (.three
              (.three
                (.two
                  (.two
                    (.leaf true "A" "pBBAABABABBj")
                    (.two
                      (.three
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA"))
                      (.three
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa"))))
                  (.leaf true "A" "pBBAABABAp"))
                (.leaf false "ABAAPaababbbpBBja" "pBBjaabababbbpBBAAA")
                (.two
                  (.two
                    (.two
                      (.three
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa"))
                      (.three
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA")))
                    (.leaf true "A" "pBBAABABABBj"))
                  (.leaf true "A" "pBBAABABAp")))
              (.two
                (.three
                  (.leaf true "A" "pBBAABABAp")
                  (.leaf true "A" "pBBAABABAp")
                  (.leaf true "A" "pBBAABABAp"))
                (.two
                  (.three
                    (.leaf true "A" "pBBAABABABBj")
                    (.leaf true "A" "pBBAABABABBj")
                    (.leaf true "A" "pBBAABABABBj"))
                  (.three
                    (.two
                      (.three
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA"))
                      (.three
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")))
                    (.three
                      (.two
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf true "A" "pBBAABABABBABA"))
                      (.leaf true "A" "pabababbbpBBjA")
                      (.two
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf true "A" "pBBAABABABBABA")))
                    (.two
                      (.three
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA"))
                      (.three
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa"))))))
              (.three
                (.leaf false "AbPabaabbPBB" "pBBjAPPaJbbbab")
                (.leaf true "A" "pababbbpBBAA")
                (.two
                  (.two
                    (.leaf true "A" "pBBAABABABBj")
                    (.two
                      (.three
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA")
                        (.leaf true "A" "pBBAABABABBABA"))
                      (.three
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa")
                        (.leaf false "AbPBBBAPBBBAB" "pBBAABABABBAPPa"))))
                  (.leaf true "A" "pBBAABABAp"))))))
        (.two
          (.two
            (.three
              (.three
                (.leaf true "A" "pababbbpBBAA")
                (.two
                  (.two
                    (.two
                      (.three
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa"))
                      (.three
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA")))
                    (.leaf true "A" "pBBAABABBABj"))
                  (.two
                    (.leaf true "A" "pBBAABABBAp")
                    (.two
                      (.three
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb"))
                      (.three
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA")))))
                (.leaf false "AbPabaabbPBB" "pBBjAPPaJbbbab"))
              (.three
                (.two
                  (.two
                    (.leaf true "A" "pBBAABABBABj")
                    (.two
                      (.three
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa"))
                      (.three
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA"))))
                  (.two
                    (.two
                      (.three
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA"))
                      (.three
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb")))
                    (.leaf true "A" "pBBAABABBAp")))
                (.two
                  (.two
                    (.leaf true "A" "pBBAABABBAp")
                    (.two
                      (.three
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb"))
                      (.three
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA"))))
                  (.two
                    (.leaf true "A" "pBBAABABBABj")
                    (.two
                      (.three
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA"))
                      (.three
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")))))
                (.leaf false "ABAAPaababbbpBBja" "pBBjaabababbbpBBAAA"))
              (.two
                (.two
                  (.three
                    (.two
                      (.three
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA"))
                      (.three
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb")))
                    (.two
                      (.three
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb")
                        (.leaf true "A" "BBBABBBAAAppabbabb"))
                      (.three
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "pBBAABABBABBAA")))
                    (.three
                      (.two
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "BBBABBBAAAppabbabb"))
                      (.leaf true "A" "pabababbbpBBjA")
                      (.two
                        (.leaf true "A" "pBBAABABBABBAA")
                        (.leaf true "A" "BBBABBBAAAppabbabb"))))
                  (.three
                    (.leaf true "A" "pBBAABABBAp")
                    (.leaf true "A" "pBBAABABBAp")
                    (.leaf true "A" "pBBAABABBAp")))
                (.two
                  (.three
                    (.leaf true "A" "pBBAABABBABj")
                    (.leaf true "A" "pBBAABABBABj")
                    (.leaf true "A" "pBBAABABBABj"))
                  (.three
                    (.two
                      (.three
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa"))
                      (.three
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA")))
                    (.two
                      (.three
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf true "A" "pBBAABABBABABA"))
                      (.three
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")))
                    (.three
                      (.leaf true "A" "pabababbbpBBjA")
                      (.two
                        (.leaf true "A" "pBBAABABBABABA")
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa"))
                      (.two
                        (.leaf false "AbPPPBBBBBABBB" "pBBAABABBABAPaJaa")
                        (.leaf true "A" "pBBAABABBABABA")))))))
            (.three
              (.leaf true "A" "pBBAABABBAA")
              (.leaf true "A" "pBBAABABBAA")
              (.leaf true "A" "pBBAABABBAA")))
          (.three
            (.leaf true "A" "pBBAABAp")
            (.leaf true "A" "pBBAABAp")
            (.leaf true "A" "pBBAABAp"))))))

private theorem raw214 : Statement P 2 (144,10) (144,10) :=
  verify_sound hp cert214 _ _ _ (by decide +kernel)

private def cert224 : Certificate :=
  (.two
    (.two
      (.two
        (.leaf false "AJbbPBBBABApp" "BBBBjbbbpBBAABA")
        (.three
          (.two
            (.leaf true "AABA" "BBBBjbbbpBBAABABj")
            (.leaf false "AJbbPBBBABApBB" "BBBBjbbbpBBAABABJ"))
          (.leaf true "AABA" "BBBBjbbbpBBjbabbbp")
          (.two
            (.leaf true "AABA" "BBBBjbbbpBBAABABj")
            (.leaf false "AJbbPBBBABApBB" "BBBBjbbbpBBAABABJ"))))
      (.leaf true "AABA" "BBBBjbbbpBBAABAA"))
    (.leaf true "AABA" "BBBBjbbbpBBjAp"))

private theorem raw224 : Statement P 4 (288,244) (288,244) :=
  verify_sound hp cert224 _ _ _ (by decide +kernel)

private def cert303 : Certificate :=
  (.two
    (.two
      (.two
        (.leaf true "" "BBABABBAA")
        (.three
          (.two
            (.two
              (.leaf true "" "BBABABBABj")
              (.leaf false "BBApaJaabbPBBB" "BBABABBABJbbPaba"))
            (.leaf false "BBApaJaabbPB" "BBABABBAPPababb"))
          (.two
            (.leaf false "BBApaJaabbPB" "BBABABBAPPababb")
            (.two
              (.leaf true "" "BBABABBABj")
              (.leaf false "BBApaJaabbPBBB" "BBABABBABJbbPaba")))
          (.leaf false "abaaabb" "aJbabbbp")))
      (.leaf true "" "BBABAp"))
    (.two
      (.two
        (.leaf false "aaabbPBBBABAAJ" "BBABABAPaJbabbbpBB")
        (.leaf true "" "BBABABABA"))
      (.leaf true "" "BBABABj")))

private theorem raw303 : Statement P 1 (144,91) (288,182) :=
  verify_sound hp cert303 _ _ _ (by decide +kernel)

private def cert314 : Certificate :=
  (.leaf true "Ab" "pBBAAj")

private theorem raw314 : Statement P 2 (288,82) (288,82) :=
  verify_sound hp cert314 _ _ _ (by decide +kernel)

private theorem upper_label (B : ℕ) (pB : 0<B) : P (4*B-1) ↔ P (9*B-1) := by
  have a : F P (4*B) ↔ F P (6*B) := evenEdge hp (by omega) (by omega)
  have b : F P (6*B) ↔ F P (9*B) := evenEdge hp (by omega) (by omega)
  exact a.trans b

/-- All parents of the original sparse profile, including every historical
Residual4 parent, use only binary indices u with 2*u ≤ B. -/
theorem row214 (k : ℕ) (bank : Window P 2 (10+144*k)) :
    P (10+144*k) ↔ P (9*(10+144*k)-1) := by
  have h := raw214 hp k
  change Window P 2 (144*k+10) → (P (144*k+10) ↔ P (4*(144*k+10)-1)) at h
  rw [Nat.add_comm (144*k) 10] at h
  exact (h bank).trans (upper_label hp _ (by omega))

/-- All physical Three row 224 parents, including every walled height,
use only indices satisfying 4*u ≤ B. -/
theorem row224 (k : ℕ) (bank : Window P 4 (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  have h := raw224 hp k
  change Window P 4 (288*k+244) → (P (288*k+244) ↔ P (4*(288*k+244)-1)) at h
  rw [Nat.add_comm (288*k) 244] at h
  exact (h bank).trans (upper_label hp _ (by omega))

/-- All physical Three row 303 parents, including every walled height,
use only indices satisfying u ≤ 2*B. -/
theorem row303 (k : ℕ) (bank : Window P 1 (2*(91+144*k))) :
    P (91+144*k) ↔ P (9*(91+144*k)-1) := by
  have h := raw303 hp k
  change Window P 1 (288*k+182) → (P (144*k+91) ↔ P (4*(144*k+91)-1)) at h
  rw [Nat.add_comm (144*k) 91,show 288*k+182=2*(91+144*k) by ring] at h
  exact (h bank).trans (upper_label hp _ (by omega))

/-- All physical Three row 314 parents, including every walled height,
use only indices satisfying 2*u ≤ B. -/
theorem row314 (k : ℕ) (bank : Window P 2 (82+288*k)) :
    P (82+288*k) ↔ P (9*(82+288*k)-1) := by
  have h := raw314 hp k
  change Window P 2 (288*k+82) → (P (288*k+82) ↔ P (4*(288*k+82)-1)) at h
  rw [Nat.add_comm (288*k) 82] at h
  exact (h bank).trans (upper_label hp _ (by omega))

#print axioms row214
#print axioms row224
#print axioms row303
#print axioms row314

#print axioms labels_through

end CollatzConjecture.PhysicalBinaryWindow
