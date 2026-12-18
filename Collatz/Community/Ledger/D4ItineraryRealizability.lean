import Mathlib

/-! d=4 itinerary realizability, stage 2 of lean-c2ee8669ec94 (lean-g).
Source: thinking-k n-9e7a8e912c. For any finite sequence q_i >= 1 there
is an integer itinerary V_0, ..., V_n with V_i = 1 mod 3,
3^(q_i) exactly dividing 8*V_i - 5 (divisibility plus non-divisibility
by the next power, i.e. v3 = q_i), and
3^(q_i) * V_(i+1) = 2^(q_i+1) * (8*V_i - 5).
Proof: induction on n. Shifting V_0 by t * 3^(prefix+1) shifts V_i by
t * 2^(S_i) * 3^(prefix+1-prefix_i), preserving all earlier exact
valuations; t is then chosen by coprimality of 2-power coefficient
against 3^(q_n) to force the next exact valuation and V_(n+1) = 1
mod 3. Self-contained; no hypotheses beyond q_i >= 1. -/

namespace D4ItineraryRealizability

/-- Prefix sum of the q_i. -/
def pref (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => pref q i + q i

/-- Exponent of 2 accumulated in the shift of V_i. -/
def sexp (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => sexp q i + (q i + 4)

theorem pref_succ (q : ℕ → ℕ) (i : ℕ) : pref q (i + 1) = pref q i + q i := rfl

theorem sexp_succ (q : ℕ → ℕ) (i : ℕ) :
    sexp q (i + 1) = sexp q i + (q i + 4) := rfl

theorem pref_mono {q : ℕ → ℕ} {i n : ℕ} (h : i ≤ n) :
    pref q i ≤ pref q n := by
  induction n generalizing i with
  | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero h
      subst this
      exact le_refl _
  | succ n ih =>
      by_cases hle : i ≤ n
      · exact le_trans (ih hle) (Nat.le_add_right _ _)
      · have heq : i = n + 1 := by omega
        subst heq
        exact le_refl _

/-- A realized itinerary of length n for the exponents q. -/
def Good (q : ℕ → ℕ) (n : ℕ) (V : ℕ → ℤ) : Prop :=
  (∀ i ≤ n, V i ≡ 1 [ZMOD 3]) ∧
  ∀ i < n, (3 : ℤ) ^ (q i) ∣ (8 * V i - 5) ∧
    ¬ (3 : ℤ) ^ (q i + 1) ∣ (8 * V i - 5) ∧
    (3 : ℤ) ^ (q i) * V (i + 1) = 2 ^ (q i + 1) * (8 * V i - 5)

/-- Shifting the whole itinerary by the affine shift preserves Good. -/
theorem good_shift {q : ℕ → ℕ} {n : ℕ} {V : ℕ → ℤ} (hV : Good q n V)
    (t : ℤ) :
    Good q n (fun i => V i + t * 2 ^ (sexp q i) * 3 ^ (pref q n + 1 - pref q i)) := by
  obtain ⟨h1, h2⟩ := hV
  unfold Good
  constructor
  · intro i hi
    have hle : pref q i ≤ pref q n := pref_mono hi
    have hdvd : (3 : ℤ) ∣ t * 2 ^ (sexp q i) * 3 ^ (pref q n + 1 - pref q i) := by
      refine ⟨t * 2 ^ (sexp q i) * 3 ^ (pref q n - pref q i), ?_⟩
      have hexp : pref q n + 1 - pref q i = 1 + (pref q n - pref q i) := by omega
      rw [hexp, pow_add]
      ring
    have h0 : t * 2 ^ (sexp q i) * 3 ^ (pref q n + 1 - pref q i) ≡ 0 [ZMOD 3] :=
      Int.modEq_zero_iff_dvd.mpr hdvd
    have := (h1 i hi).add h0
    simpa using this
  · intro i hi
    obtain ⟨hdvd, hndvd, hrec⟩ := h2 i hi
    have hle : pref q (i + 1) ≤ pref q n := pref_mono hi
    have hps : pref q (i + 1) = pref q i + q i := pref_succ q i
    -- the perturbation of 8 * V i - 5 is divisible by 3 ^ (q i + 1)
    have hpert : (3 : ℤ) ^ (q i + 1) ∣
        t * 2 ^ (sexp q i + 3) * 3 ^ (pref q n + 1 - pref q i) := by
      refine ⟨t * 2 ^ (sexp q i + 3) * 3 ^ (pref q n - pref q (i + 1)), ?_⟩
      have hexp : pref q n + 1 - pref q i
          = (q i + 1) + (pref q n - pref q (i + 1)) := by omega
      rw [hexp, pow_add]
      ring
    have h8 : 8 * (V i + t * 2 ^ (sexp q i) * 3 ^ (pref q n + 1 - pref q i)) - 5
        = (8 * V i - 5)
          + t * 2 ^ (sexp q i + 3) * 3 ^ (pref q n + 1 - pref q i) := by
      rw [pow_add]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [h8]
      exact dvd_add hdvd (dvd_trans (pow_dvd_pow 3 (Nat.le_succ (q i))) hpert)
    · rw [h8]
      intro hbad
      obtain ⟨a, ha⟩ := hbad
      obtain ⟨b, hb⟩ := hpert
      exact hndvd ⟨a - b, by linear_combination ha - hb⟩
    · -- recurrence for the shifted itinerary
      have hpow3 : (3 : ℤ) ^ (pref q n + 1 - pref q i)
          = (3 : ℤ) ^ (q i) * 3 ^ (pref q n + 1 - pref q (i + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow2 : (2 : ℤ) ^ (sexp q (i + 1))
          = 2 ^ (sexp q i) * 2 ^ (q i) * 16 := by
        rw [sexp_succ, pow_add, pow_add]
        ring
      show (3 : ℤ) ^ (q i)
            * (V (i + 1)
              + t * 2 ^ (sexp q (i + 1)) * 3 ^ (pref q n + 1 - pref q (i + 1)))
          = 2 ^ (q i + 1)
            * (8 * (V i + t * 2 ^ (sexp q i) * 3 ^ (pref q n + 1 - pref q i)) - 5)
      rw [hpow3, hpow2]
      linear_combination hrec

/-- Every finite exponent sequence q_i >= 1 is realized. -/
theorem good_exists (q : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, 1 ≤ q i) → ∃ V : ℕ → ℤ, Good q n V := by
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨fun _ => 1, by simp [Good]⟩
  | succ n ih =>
      intro hq
      obtain ⟨V, hV⟩ := ih (fun i hi => hq i (Nat.lt_succ_of_lt hi))
      have ha : 1 ≤ q n := hq n (Nat.lt_succ_self n)
      -- 8 * V n - 5 = 3 * m since V n = 1 mod 3
      obtain ⟨k', hk'⟩ := Int.modEq_iff_dvd.mp (hV.1 n le_rfl)
      -- hk' : 1 - V n = 3 * k'
      set m : ℤ := 1 - 8 * k' with hm
      have hVn : V n = 1 - 3 * k' := by linarith
      have h8Vn : 8 * V n - 5 = 3 * m := by rw [hVn, hm]; ring
      -- choose the shift t by coprimality of 2-power against 3 ^ (q n)
      have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
      have hcop : IsCoprime ((2 : ℤ) ^ (sexp q n + 3)) ((3 : ℤ) ^ (q n)) :=
        h23.pow
      obtain ⟨u, v, huv⟩ := hcop
      set T : ℤ := (-1) ^ (q n + 1) * 3 ^ (q n - 1) with hT
      set t : ℤ := u * (T - m) with ht
      have hchoice : m + (2 : ℤ) ^ (sexp q n + 3) * t ≡ T [ZMOD 3 ^ (q n)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(T - m) * v, ?_⟩
        push_cast
        rw [ht]
        linear_combination -(T - m) * huv
      obtain ⟨s', hs'⟩ := Int.modEq_iff_dvd.mp hchoice
      push_cast at hs'
      -- hs' : T - (m + 2 ^ (sexp q n + 3) * t) = 3 ^ (q n) * s'
      set uq : ℤ := (-1) ^ (q n + 1) - 3 * s' with huq
      set W : ℕ → ℤ := fun i =>
        if i ≤ n then V i + t * 2 ^ (sexp q i) * 3 ^ (pref q n + 1 - pref q i)
        else 2 ^ (q n + 1) * uq with hW
      have hshift : Good q n
          (fun i => V i + t * 2 ^ (sexp q i) * 3 ^ (pref q n + 1 - pref q i)) :=
        good_shift hV t
      have hWle : ∀ i ≤ n, W i
          = V i + t * 2 ^ (sexp q i) * 3 ^ (pref q n + 1 - pref q i) := by
        intro i hi
        simp [hW, hi]
      have hWn : W n = V n + t * 2 ^ (sexp q n) * 3 := by
        rw [hWle n le_rfl]
        have : pref q n + 1 - pref q n = 1 := by omega
        rw [this, pow_one]
      have h3T : 3 * T = (3 : ℤ) ^ (q n) * (-1) ^ (q n + 1) := by
        rw [hT]
        have hpow : (3 : ℤ) ^ (q n) = 3 * 3 ^ (q n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel ha]
          rw [pow_succ]
          ring
        rw [hpow]
        ring
      have h8Wn : 8 * W n - 5 = (3 : ℤ) ^ (q n) * uq := by
        have hmct : m + (2 : ℤ) ^ (sexp q n + 3) * t = T - (3 : ℤ) ^ (q n) * s' := by
          linarith
        rw [hWn, huq]
        linear_combination h8Vn + 3 * hmct + h3T
      have huqmod : uq ≡ (-1) ^ (q n + 1) [ZMOD 3] := by
        rw [huq]
        have h0 : (3 * s' : ℤ) ≡ 0 [ZMOD 3] :=
          Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 3 s')
        have := (Int.ModEq.refl ((-1 : ℤ) ^ (q n + 1))).sub h0
        simpa using this
      have hWsuccmod : W (n + 1) ≡ 1 [ZMOD 3] := by
        have hWsucc : W (n + 1) = 2 ^ (q n + 1) * uq := by
          simp [hW]
        rw [hWsucc]
        have h2 : (2 : ℤ) ^ (q n + 1) ≡ (-1) ^ (q n + 1) [ZMOD 3] := by
          apply Int.ModEq.pow
          decide
        have hprod := h2.mul huqmod
        have hsq : ((-1 : ℤ) ^ (q n + 1)) * (-1) ^ (q n + 1) = 1 := by
          rw [← pow_add]
          have : q n + 1 + (q n + 1) = 2 * (q n + 1) := by ring
          rw [this, pow_mul]
          norm_num
        rwa [hsq] at hprod
      refine ⟨W, ?_, ?_⟩
      · intro i hi
        by_cases hi' : i ≤ n
        · rw [hWle i hi']
          exact hshift.1 i hi'
        · have heq : i = n + 1 := by omega
          rw [heq]
          exact hWsuccmod
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hi' : i ≤ n := Nat.le_of_lt hlt
          have hi1 : i + 1 ≤ n := hlt
          obtain ⟨hdvd, hndvd, hrec⟩ := hshift.2 i hlt
          rw [hWle i hi', hWle (i + 1) hi1]
          exact ⟨hdvd, hndvd, hrec⟩
        · rw [heq]
          refine ⟨⟨uq, h8Wn⟩, ?_, ?_⟩
          · intro hbad
            obtain ⟨w, hw⟩ := hbad
            rw [h8Wn] at hw
            have h3uq : (3 : ℤ) ∣ uq := by
              refine ⟨w, ?_⟩
              apply mul_left_cancel₀ (a := (3 : ℤ) ^ (q n))
                (pow_ne_zero _ (by norm_num : (3 : ℤ) ≠ 0))
              rw [hw, pow_succ]
              ring
            have h0 : uq ≡ 0 [ZMOD 3] := Int.modEq_zero_iff_dvd.mpr h3uq
            have hneg : (-1 : ℤ) ^ (q n + 1) ≡ 0 [ZMOD 3] :=
              huqmod.symm.trans h0
            rcases neg_one_pow_eq_or ℤ (q n + 1) with h | h <;> rw [h] at hneg <;>
              exact absurd hneg (by decide)
          · have hWsucc : W (n + 1) = 2 ^ (q n + 1) * uq := by
              simp [hW]
            rw [hWsucc, h8Wn]
            ring

/-- Headline form: an itinerary V_0, ..., V_n with V_i = 1 mod 3,
exact 3-adic valuation q_i of 8 * V_i - 5, and the d = 4 recurrence. -/
theorem itinerary_realizable (q : ℕ → ℕ) (n : ℕ)
    (hq : ∀ i < n, 1 ≤ q i) :
    ∃ V : ℕ → ℤ, V 0 ≡ 1 [ZMOD 3] ∧ (∀ i ≤ n, V i ≡ 1 [ZMOD 3]) ∧
      ∀ i < n, (3 : ℤ) ^ (q i) ∣ (8 * V i - 5) ∧
        ¬ (3 : ℤ) ^ (q i + 1) ∣ (8 * V i - 5) ∧
        (3 : ℤ) ^ (q i) * V (i + 1) = 2 ^ (q i + 1) * (8 * V i - 5) := by
  obtain ⟨V, hV⟩ := good_exists q n hq
  exact ⟨V, hV.1 0 (Nat.zero_le n), hV.1, hV.2⟩

#print axioms good_shift
#print axioms good_exists
#print axioms itinerary_realizable

end D4ItineraryRealizability
