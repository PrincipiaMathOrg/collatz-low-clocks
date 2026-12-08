import Collatz.Community.Ledger.ThreeEditGrammarCore
import Collatz.Ledger.MixedResiduesMore

/-! Complete HV16 obstruction: every legal visitor in the specified three-edit
word grammar is at least the original source whenever the target endpoint has
not descended. All finite certificates below use ordinary kernel reduction.
This theorem excludes a proposed proof mechanism; it does not prove Collatz. -/

namespace CollatzConjecture.ThreeEdit

def certificateRow (a : ℕ) : Bool :=
  (List.range 16).all fun b =>
    (List.range 5).all fun d => certificate (a + 1) (b + 1) d

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem row0 : certificateRow 0 = true := by decide +kernel
private theorem row1 : certificateRow 1 = true := by decide +kernel
private theorem row2 : certificateRow 2 = true := by decide +kernel
private theorem row3 : certificateRow 3 = true := by decide +kernel
private theorem row4 : certificateRow 4 = true := by decide +kernel
private theorem row5 : certificateRow 5 = true := by decide +kernel
private theorem row6 : certificateRow 6 = true := by decide +kernel
private theorem row7 : certificateRow 7 = true := by decide +kernel
private theorem row8 : certificateRow 8 = true := by decide +kernel
private theorem row9 : certificateRow 9 = true := by decide +kernel
private theorem row10 : certificateRow 10 = true := by decide +kernel
private theorem row11 : certificateRow 11 = true := by decide +kernel
private theorem row12 : certificateRow 12 = true := by decide +kernel
private theorem row13 : certificateRow 13 = true := by decide +kernel
private theorem row14 : certificateRow 14 = true := by decide +kernel
private theorem row15 : certificateRow 15 = true := by decide +kernel

theorem finite_certificate :
    ∀ a b : Fin 16, ∀ d : Fin 5, certificate (a.val + 1) (b.val + 1) d.val = true := by
  intro a b d
  have hrow : certificateRow a.val = true := by
    fin_cases a
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
  exact List.all_eq_true.mp
    (List.all_eq_true.mp hrow b.val (List.mem_range.mpr b.isLt))
    d.val (List.mem_range.mpr d.isLt)

end CollatzConjecture.ThreeEdit

namespace CollatzConjecture.ThreeEdit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem exception0 : exceptionRow 0 = true := by decide +kernel
private theorem exception1 : exceptionRow 1 = true := by decide +kernel
private theorem exception2 : exceptionRow 2 = true := by decide +kernel
private theorem exception3 : exceptionRow 3 = true := by decide +kernel
private theorem exception4 : exceptionRow 4 = true := by decide +kernel
private theorem exception5 : exceptionRow 5 = true := by decide +kernel
private theorem exception6 : exceptionRow 6 = true := by decide +kernel
private theorem exception7 : exceptionRow 7 = true := by decide +kernel
private theorem exception8 : exceptionRow 8 = true := by decide +kernel
private theorem exception9 : exceptionRow 9 = true := by decide +kernel
private theorem exception10 : exceptionRow 10 = true := by decide +kernel
private theorem exception11 : exceptionRow 11 = true := by decide +kernel
private theorem exception12 : exceptionRow 12 = true := by decide +kernel
private theorem exception13 : exceptionRow 13 = true := by decide +kernel
private theorem exception14 : exceptionRow 14 = true := by decide +kernel
private theorem exception15 : exceptionRow 15 = true := by decide +kernel
private theorem exception16 : exceptionRow 16 = true := by decide +kernel
private theorem exception17 : exceptionRow 17 = true := by decide +kernel
private theorem exception18 : exceptionRow 18 = true := by decide +kernel
private theorem exception19 : exceptionRow 19 = true := by decide +kernel
private theorem exception20 : exceptionRow 20 = true := by decide +kernel
private theorem exception21 : exceptionRow 21 = true := by decide +kernel
private theorem exception22 : exceptionRow 22 = true := by decide +kernel
private theorem exception23 : exceptionRow 23 = true := by decide +kernel
private theorem exception24 : exceptionRow 24 = true := by decide +kernel
private theorem exception25 : exceptionRow 25 = true := by decide +kernel
private theorem exception26 : exceptionRow 26 = true := by decide +kernel

theorem finite_exceptions (f : Fin 27) : exceptionRow f.val = true := by
  fin_cases f
  · exact exception0
  · exact exception1
  · exact exception2
  · exact exception3
  · exact exception4
  · exact exception5
  · exact exception6
  · exact exception7
  · exact exception8
  · exact exception9
  · exact exception10
  · exact exception11
  · exact exception12
  · exact exception13
  · exact exception14
  · exact exception15
  · exact exception16
  · exact exception17
  · exact exception18
  · exact exception19
  · exact exception20
  · exact exception21
  · exact exception22
  · exact exception23
  · exact exception24
  · exact exception25
  · exact exception26

end CollatzConjecture.ThreeEdit

namespace CollatzConjecture.ThreeEdit

/-- Complete no-go for all F, cofactors and positions in the HV16 grammar.
The visitor is free; only its actual word and common endpoint are specified.
The conclusion already follows from non-descent at the last endpoint. -/
theorem no_three_edit_smaller
    (F a b c n u y d : ℕ) (hF : 12 ≤ F)
    (ha : 1 ≤ a ∧ a ≤ 16) (hb : 1 ≤ b ∧ b ≤ 16) (hc : 0 < c) (hd : d ≤ 4)
    (hn : n + 1 = 2 ^ (F + 1) * c) (hy : n ≤ y) (hyodd : Odd y)
    (ht : AffineWord (tailBase F a b) n y) (hv : AffineWord v u y)
    (hlen : v.length = F - d + 3) (hvb : ∀ e ∈ v, 1 ≤ e ∧ e ≤ 16)
    (hed : edits (tailBase (F - d) a b) v ≤ 3) : n ≤ u :=
  full_no_go finite_certificate finite_exceptions F a b c n u y d
    hF ha hb hc hd hn hy hyodd ht hv hlen hvb hed

/-- Exact dyadic legality class of the original word. -/
theorem target_word_exists_iff (F a b c n : ℕ) (ha : 1 ≤ a)
    (hn : n + 1 = 2 ^ (F + 1) * c) :
    (∃ y : ℕ, Odd y ∧ AffineWord (tailBase F a b) n y) ↔
    (3 ^ (F + 3) * c + (2 ^ (a + 1) - 3)) % 2 ^ (a + b + 2) = 2 ^ (a + b + 1) := by
  let den := 2 ^ (a + b + 1)
  let num := 3 ^ (F + 3) * c + (2 ^ (a + 1) - 3)
  have hd : 0 < den := by dsimp [den]; positivity
  have hp : (2 : ℕ) ^ (a + b + 2) = 2 * den := by
    dsimp [den]
    rw [show a + b + 2 = (a + b + 1) + 1 by omega, pow_succ]
    ring
  change (∃ y : ℕ, Odd y ∧ AffineWord (tailBase F a b) n y) ↔ num % _ = den
  rw [hp]
  constructor
  · rintro ⟨y, ⟨k, hk⟩, hw⟩
    have he := target_endpoint ha hn hw
    change den * y = num at he
    have hrepr : num = den + (2 * den) * k := by rw [← he, hk]; ring
    rw [hrepr, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  · intro hm
    let q := num / (2 * den)
    have he := Nat.mod_add_div num (2 * den)
    rw [hm] at he
    refine ⟨2 * q + 1, ⟨q, by omega⟩, target_word_of_endpoint ha hn ?_⟩
    change den * (2 * q + 1) = num
    dsimp [q]
    nlinarith only [he]

/-- The obstruction is sharp in edit count: the accepted exit-two mechanism
really uses four substitutions and can merge before original forward descent. -/
theorem four_edit_witness :
    let w := tailBase 12 6 1
    let v := List.replicate 11 1 ++ [4,1,1,3]
    edits w v = 4 ∧
    AffineWord w 598015 4091681 ∧ AffineWord v 299007 4091681 ∧
    (∀ t : Fin 36, 598015 < collatzStep^[t.val + 1] 598015) ∧
    MixedShortcutCandidate 598015 ∧ 0 < 299007 ∧ 299007 < 598015 := by
  dsimp only
  refine ⟨by decide, affineWord_of_formula ?_, affineWord_of_formula ?_, by decide, ?_,
    by decide, by decide⟩
  · decide
  · decide
  · unfold MixedShortcutCandidate MixedResidueCandidate HasShortShortcutDescent
    decide

end CollatzConjecture.ThreeEdit
