/- Called sibling dyadic elimination: arithmetic core.
   Part lean-8184576825c5. The T39/T31 orbit identity, Foot(F) fee,
   weight comparison and Guard predicate are explicit hypotheses;
   this file proves the dyadic/residue/margin arithmetic package
   stated in the part goal. It does not identify T, Foot or Guard
   with the project's definitions. -/

namespace CalledSiblingDyadicCore

/-- The two surviving residue classes modulo 8192. -/
def SurvivingClass (q : Nat) : Prop :=
  q % 8192 = 67 ∨ q % 8192 = 6979

/-- The dyadic parameter in the part goal. -/
def tOf (q : Nat) : Nat := 62304 + 65536 * q

/-- The stated margin. -/
def margin (q : Nat) : Nat := 7085518848 + 7453016064 * q

theorem tOf_mod (q : Nat) : tOf q % 65536 = 62304 := by
  unfold tOf
  omega

theorem tOf_ge (q : Nat) : 62304 ≤ tOf q := by
  unfold tOf
  omega

theorem margin_pos (q : Nat) : 0 < margin q := by
  unfold margin
  omega

theorem margin_strictMono {q₁ q₂ : Nat} (h : q₁ < q₂) :
    margin q₁ < margin q₂ := by
  unfold margin
  omega

theorem margin_ge (q : Nat) : 7085518848 ≤ margin q := by
  unfold margin
  omega

/-- Both surviving classes are odd, hence disjoint from every even class. -/
theorem surviving_odd {q : Nat} (h : SurvivingClass q) : q % 2 = 1 := by
  rcases h with h | h <;> omega

/-- The two surviving classes are distinct modulo 8192. -/
theorem classes_distinct {q₁ q₂ : Nat}
    (h₁ : q₁ % 8192 = 67) (h₂ : q₂ % 8192 = 6979) :
    q₁ % 8192 ≠ q₂ % 8192 := by
  omega

/-- Lower clock gap stated in the goal, packaged over integers:
    if the T11/T3 values differ by 13 then the T11 value is larger. -/
theorem lower_gap_pos {t11o t3d : Int} (h : t11o - t3d = 13) :
    t3d < t11o := by
  omega

/-- Assembly: from the part's explicit orbit/fee/weight/guard
    hypotheses, the full arithmetic package holds for every q in a
    surviving class.  `T`, `weight` and `guard` are parameters, so
    no project definition is being assumed. -/
theorem package
    (T : Nat → Nat → Int) (weight : Nat → Nat) (guard : Nat → Prop)
    (q d o b : Nat)
    (hq : SurvivingClass q)
    (horbit : T 39 (9 * o - 1) = T 31 (9 * d - 1))
    (hweight : weight d < weight o)
    (hguard : T 7 d < b → guard b)
    (hlt : T 7 d < b)
    (hlower : T 11 o - T 3 d = 13) :
    SurvivingClass q ∧ q % 2 = 1 ∧ tOf q % 65536 = 62304 ∧
    0 < margin q ∧ T 39 (9 * o - 1) = T 31 (9 * d - 1) ∧
    weight d < weight o ∧ guard b ∧ T 3 d < T 11 o := by
  refine ⟨hq, surviving_odd hq, tOf_mod q, margin_pos q, horbit,
    hweight, hguard hlt, lower_gap_pos hlower⟩

end CalledSiblingDyadicCore
