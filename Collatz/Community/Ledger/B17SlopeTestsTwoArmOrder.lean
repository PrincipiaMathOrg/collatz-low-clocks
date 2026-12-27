import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPersistence

/-!
# B17 slope tests: two-arm phase order constraints

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slices gave the phase
trichotomy, interval structure and persistence.  This slice
records the order constraints between phases at different
clocks, for use when composing clocks: neither-phase at a
later clock forces neither-phase earlier, both-phase at an
earlier clock forces both-phase later, exactly-one can only
persist or advance to both, and the three phases occur in
the order neither, exactly-one, both along the clock.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Neither-phase at a later clock forces neither-phase at
every earlier clock in range. -/
theorem neither_of_le {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S) (hJK : J ≤ K)
    (h : NeitherCertThrough r K) :
    NeitherCertThrough r J := by
  have hcK := (neitherCertThrough_iff_count_eq_zero hr hK hKS).mp h
  have hmono := twoArmCertCount_mono (r := r) (S := S) hJK
  exact (neitherCertThrough_iff_count_eq_zero hr hJ hJS).mpr
    (by omega)

/-- Both-phase at an earlier clock forces both-phase at
every later clock in range. -/
theorem both_of_le {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S) (hJK : J ≤ K)
    (h : BothCertThrough r J) :
    BothCertThrough r K := by
  have hcJ := (bothCertThrough_iff_count_eq_two hr hJ hJS).mp h
  have hmono := twoArmCertCount_mono (r := r) (S := S) hJK
  have hle := twoArmCertCount_le_two r S K
  exact (bothCertThrough_iff_count_eq_two hr hK hKS).mpr
    (by omega)

/-- Either-phase persists to later clocks in range. -/
theorem either_of_le {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S) (hJK : J ≤ K)
    (h : EitherCertThrough r J) :
    EitherCertThrough r K := by
  have hcJ := (eitherCertThrough_iff_count_pos hr hJ hJS).mp h
  have hmono := twoArmCertCount_mono (r := r) (S := S) hJK
  exact (eitherCertThrough_iff_count_pos hr hK hKS).mpr
    (by omega)

/-- Exactly-one at an earlier clock can only persist as
exactly-one or advance to both at a later clock. -/
theorem exactlyOne_or_both_of_le {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S) (hJK : J ≤ K)
    (h : ExactlyOneCertThrough r J) :
    ExactlyOneCertThrough r K ∨ BothCertThrough r K := by
  have hcJ := (exactlyOneCertThrough_iff_count_eq_one hr hJ hJS).mp h
  have hmono := twoArmCertCount_mono (r := r) (S := S) hJK
  have hle := twoArmCertCount_le_two r S K
  rcases twoArmCertCount_trichotomy r S K with h0 | h1 | h2
  · omega
  · exact Or.inl
      ((exactlyOneCertThrough_iff_count_eq_one hr hK hKS).mpr h1)
  · exact Or.inr
      ((bothCertThrough_iff_count_eq_two hr hK hKS).mpr h2)

/-- Equal counts at both endpoints force that count at
every clock between (count sandwich). -/
theorem count_eq_of_between_eq {r S J K L c : ℕ}
    (hJ : twoArmCertCount r S J = c)
    (hK : twoArmCertCount r S K = c)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    twoArmCertCount r S L = c := by
  have h1 := twoArmCertCount_mono (r := r) (S := S) hJL
  have h2 := twoArmCertCount_mono (r := r) (S := S) hLK
  omega

/-- Phase order: exactly-one at `J` and neither at `K`
force `K < J`. -/
theorem lt_of_exactlyOne_neither {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S)
    (h1 : ExactlyOneCertThrough r J)
    (h0 : NeitherCertThrough r K) :
    K < J := by
  by_contra hcon
  push_neg at hcon
  have hcJ := (exactlyOneCertThrough_iff_count_eq_one hr hJ hJS).mp h1
  have hcK := (neitherCertThrough_iff_count_eq_zero hr hK hKS).mp h0
  have hmono := twoArmCertCount_mono (r := r) (S := S) hcon
  omega

/-- Phase order: both at `J` and exactly-one at `K`
force `K < J`. -/
theorem lt_of_both_exactlyOne {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S)
    (h2 : BothCertThrough r J)
    (h1 : ExactlyOneCertThrough r K) :
    K < J := by
  by_contra hcon
  push_neg at hcon
  have hcJ := (bothCertThrough_iff_count_eq_two hr hJ hJS).mp h2
  have hcK := (exactlyOneCertThrough_iff_count_eq_one hr hK hKS).mp h1
  have hmono := twoArmCertCount_mono (r := r) (S := S) hcon
  omega

/-- Phase order: both at `J` and neither at `K`
force `K < J`. -/
theorem lt_of_both_neither {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S)
    (h2 : BothCertThrough r J)
    (h0 : NeitherCertThrough r K) :
    K < J := by
  by_contra hcon
  push_neg at hcon
  have hcJ := (bothCertThrough_iff_count_eq_two hr hJ hJS).mp h2
  have hcK := (neitherCertThrough_iff_count_eq_zero hr hK hKS).mp h0
  have hmono := twoArmCertCount_mono (r := r) (S := S) hcon
  omega

/-- Source parameterization: neither-phase order. -/
theorem neither_of_le_param {low t S J K : ℕ}
    (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) (hK : K ≤ min 48 (11 + S))
    (hJK : J ≤ K)
    (h : NeitherCertThrough (230 + 256 * low + 65536 * t) K) :
    NeitherCertThrough (230 + 256 * low + 65536 * t) J :=
  neither_of_le (by omega)
    (le_trans hJ (min_le_left _ _)) (le_trans hJ (min_le_right _ _))
    (le_trans hK (min_le_left _ _)) (le_trans hK (min_le_right _ _))
    hJK h

/-- Source parameterization: both-phase order. -/
theorem both_of_le_param {low t S J K : ℕ}
    (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) (hK : K ≤ min 48 (11 + S))
    (hJK : J ≤ K)
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    BothCertThrough (230 + 256 * low + 65536 * t) K :=
  both_of_le (by omega)
    (le_trans hJ (min_le_left _ _)) (le_trans hJ (min_le_right _ _))
    (le_trans hK (min_le_left _ _)) (le_trans hK (min_le_right _ _))
    hJK h

end B17SlopeTests

#print axioms B17SlopeTests.neither_of_le
#print axioms B17SlopeTests.both_of_le
#print axioms B17SlopeTests.either_of_le
#print axioms B17SlopeTests.exactlyOne_or_both_of_le
#print axioms B17SlopeTests.count_eq_of_between_eq
#print axioms B17SlopeTests.lt_of_exactlyOne_neither
#print axioms B17SlopeTests.lt_of_both_exactlyOne
#print axioms B17SlopeTests.lt_of_both_neither
#print axioms B17SlopeTests.neither_of_le_param
#print axioms B17SlopeTests.both_of_le_param
