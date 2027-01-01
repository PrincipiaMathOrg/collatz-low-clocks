import Collatz.Community.Ledger.UnequalClockExitCore

/- Unequal-clock grid exclusion, fifth
   slice (lean-aca38d59d447, section 3 of
   n-4ee0ace044): the trace formula. For
   every parity word of length i and every
   rational start q, the formal trace is
   (3^o * q + J) / 2^i for some o <= i and
   natural J <= 3^i - 2^i, matching the
   landed word identity. At the forced
   start q = -1, ending at F = -(1/2)^l
   with l <= i forces the exact equation
   J + 2^(i-l) = 3^o, hence J < 3^o and
   o >= 1. This is the bridge from the
   exit shapes to the classification
   exponents. NOT proved: upper-arm vertex
   list, classification a + b in {E - 1, E},
   grid instantiation; explicit remaining
   inputs. -/

namespace UnequalClockFormulaCore

open UnequalClockTraceCore

/-- Trace formula: every parity word acts
    as `q ↦ (3^o * q + J) / 2^i` with
    `o <= i` and `J <= 3^i - 2^i`. -/
theorem trace_formula (w : List Bool) :
    ∀ q : Rat, ∃ o J : Nat, o ≤ w.length ∧
      (J : Int) ≤ 3 ^ w.length - 2 ^ w.length ∧
      trace q w =
        (3 ^ o * q + J) / 2 ^ w.length := by
  induction w with
  | nil =>
      intro q
      exact ⟨0, 0, le_refl 0, by norm_num, by simp [trace]⟩
  | cons b w ih =>
      intro q
      cases b with
      | true =>
          obtain ⟨o, J, ho, hJ, hid⟩ :=
            ih ((3 * q + 1) / 2)
          refine ⟨o + 1, 3 ^ o + 2 * J,
            by simp; omega, ?_, ?_⟩
          · have h3o : (3 : Int) ^ o ≤ 3 ^ w.length :=
              pow_le_pow_right₀ (by norm_num) ho
            have hlen : (3 : Int) ^ (w.length + 1)
                - 2 ^ (w.length + 1)
                = 3 * 3 ^ w.length
                  - 2 * 2 ^ w.length := by
              rw [pow_succ, pow_succ]; ring
            simp only [List.length_cons]
            rw [hlen]
            have hcast :
                ((3 ^ o + 2 * J : Nat) : Int)
                  = 3 ^ o + 2 * J := by
              push_cast; ring
            rw [hcast]
            omega
          · have htr : trace q (true :: w)
                = trace ((3 * q + 1) / 2) w := rfl
            rw [htr, hid]
            simp only [List.length_cons]
            rw [pow_succ, pow_succ]
            field_simp
            push_cast
            ring
      | false =>
          obtain ⟨o, J, ho, hJ, hid⟩ := ih (q / 2)
          refine ⟨o, 2 * J, by simp; omega, ?_, ?_⟩
          · have hlen : (3 : Int) ^ (w.length + 1)
                - 2 ^ (w.length + 1)
                = 3 * 3 ^ w.length
                  - 2 * 2 ^ w.length := by
              rw [pow_succ, pow_succ]; ring
            have h3 : (2 : Int) ^ w.length
                ≤ 3 ^ w.length :=
              pow_le_pow_left₀ (by norm_num)
                (by norm_num) _
            have hc : (0 : Int) ≤ 3 ^ w.length :=
              pow_nonneg (by norm_num) _
            have hd : (0 : Int) ≤ 2 ^ w.length :=
              pow_nonneg (by norm_num) _
            have hcast :
                ((2 * J : Nat) : Int) = 2 * J := by
              push_cast; ring
            simp only [List.length_cons]
            rw [hlen, hcast]
            omega
          · have htr : trace q (false :: w)
                = trace (q / 2) w := rfl
            rw [htr, hid]
            simp only [List.length_cons]
            rw [pow_succ]
            field_simp
            push_cast
            ring

/-- The `F = -2^-l` equation at the forced
    start: if the trace from `-1` ends at
    `-(1/2)^l` with `l <= i = w.length`,
    then the formula data satisfy
    `J + 2^(i-l) = 3^o` over the rationals,
    so `J < 3^o` and `o >= 1`. -/
theorem neg_pow_equation (w : List Bool)
    (l : Nat) (hl : l ≤ w.length)
    (h : trace (-1) w = -(1 / 2 : Rat) ^ l) :
    ∃ o J : Nat, o ≤ w.length ∧
      (o = 0 → J = 0 ∧ w.length = l) ∧
      (J : Rat) + 2 ^ (w.length - l) = 3 ^ o := by
  obtain ⟨o, J, ho, -, hid⟩ := trace_formula w (-1)
  rw [hid] at h
  have h2i : (2 : Rat) ^ w.length ≠ 0 := by
    positivity
  have h2l : (2 : Rat) ^ l ≠ 0 := by positivity
  have hsplit : (2 : Rat) ^ w.length
      = 2 ^ l * 2 ^ (w.length - l) := by
    rw [← pow_add]
    congr 1
    omega
  have heq : (J : Rat) + 2 ^ (w.length - l)
      = 3 ^ o := by
    have h' := h
    rw [hsplit] at h'
    field_simp at h'
    have hpow : (1 / 2 : Rat) ^ l
        = 1 / 2 ^ l := by
      rw [div_pow, one_pow]
    rw [hpow] at h'
    field_simp at h'
    linarith
  refine ⟨o, J, ho, ?_, heq⟩
  intro ho0
  subst ho0
  simp at heq
  have hJ : (0 : Rat) ≤ J := by positivity
  have h1 : (1 : Rat) ≤ 2 ^ (w.length - l) :=
    one_le_pow₀ (by norm_num)
  have hJ0 : (J : Rat) = 0 := by linarith
  have hpow : (2 : Rat) ^ (w.length - l) = 1 := by
    linarith
  constructor
  · exact_mod_cast hJ0
  · by_contra hne
    have hk : 1 ≤ w.length - l := by omega
    have h2 : (2 : Rat) ^ 1
        ≤ 2 ^ (w.length - l) :=
      pow_le_pow_right₀ (by norm_num) hk
    simp at h2
    linarith

/-- Package: trace formula plus the
    `F = -2^-l` equation, with the upper-arm
    list and classification as explicit
    unproved inputs. -/
theorem package (w : List Bool) (q : Rat)
    (upperArm classification : Prop)
    (hu : upperArm) (hc : classification) :
    upperArm ∧ classification ∧
      ∃ o J : Nat, o ≤ w.length ∧
        trace q w =
          (3 ^ o * q + J) / 2 ^ w.length := by
  obtain ⟨o, J, ho, -, hid⟩ := trace_formula w q
  exact ⟨hu, hc, o, J, ho, hid⟩

end UnequalClockFormulaCore
