import Mathlib

/-!
# Heavy Shield/Mark tariff (standalone conditional formalization)

Part `lean-34998dede2d6`, from think118 ("Heavy in light Source class
exclusion"), §§1 and 3.

This file is deliberately standalone: the landed ledger inputs are taken as
explicit hypotheses, not reproved here.  Concretely, the hypotheses below are
the abstractions of

* the fee dichotomy on `H = {x | x % 576 = 82}` (`Row314FlexiblePrice`
  `at_low`/`at_grade` with the `Row314FootCore` factor
  `2 ^ (96 + 32 * min 15 k) ≥ 2 ^ 96`),
* `Mark c → W c = c` (`Thin43Transport.marked`) and the retained
  `¬ Mark c → W c = K * stock c`,
* the `2 ^ 35` sibling threshold (`sibling_unit`), and
* the translation-family enumeration at clocks `m ≤ 24`
  (800 covered classes out of `262144 = 2 ^ 18` classes of `H` mod `9 * 2 ^ 24`,
  straight and swapped families; the enumeration itself is computational
  input, only its arithmetic and the rescue consequence are proved here).

What is proved: on `H`, `fee b = 2 ^ 30 ↔ Shield b`; heavy
(`W b = K * 2 ^ 30 * b`) is equivalent to `Shield b ∧ ¬ Mark b`; light
(`W b = b`) forces `Mark b`; an unmarked heavy point has every residual
terminal caller `h` with `b < 2 ^ 35 * parent h`; and a translation partner
`c = b + γ`, `0 < γ < 576`, lies strictly between `b` and any `B ≥ b + 576`,
so such a class allows no light-Source trap with no non-thin partner in
`(b, B)` (modulo the tariff/pairing hypotheses, stated explicitly).

## Why this does not discharge `noDivergentOrbit` / `noNontrivialCycle`

Everything here concerns the `¬ Live b` trap configuration, which already
presupposes a light Source `B`; excluding or localising that trap does not
decide whether Sources exist.  The Row314 callbacks quantify over Live
buyers under `Below rank ReachesOne`.  This file only localises the
purchase witness (fee/Mark characterisation and translation rescue classes).
No callback is claimed.
-/

namespace CollatzConjecture.HeavyShieldMark

/-- The heavy/light slice `H`. -/
def InH (b : ℕ) : Prop := b % 576 = 82

/-- The unshielded fee factor from `Row314FootCore`. -/
def factor (k : ℕ) : ℕ := 2 ^ (96 + 32 * min 15 k)

lemma factor_ge (k : ℕ) : 2 ^ 96 ≤ factor k :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

lemma two30_lt_factor (k : ℕ) : 2 ^ 30 < factor k :=
  lt_of_lt_of_le (by norm_num) (factor_ge k)

/-- `stock b = fee b * b`. -/
def stock (fee : ℕ → ℕ) (b : ℕ) : ℕ := fee b * b

/-- Heavy: `W b = K * 2 ^ 30 * b`. -/
def Heavy (K : ℕ) (W : ℕ → ℕ) (b : ℕ) : Prop := W b = K * 2 ^ 30 * b

/-- Light: `W b = b`. -/
def Light (W : ℕ → ℕ) (b : ℕ) : Prop := W b = b

section FeeEquivalence

variable {Shield Mark : ℕ → Prop} {fee grade W : ℕ → ℕ} {K b : ℕ}

/-- Fee equivalence on `H`: the minimum fee `2 ^ 30` is attained exactly at
Shield points, since every unshielded fee is a `factor ≥ 2 ^ 96`. -/
theorem fee_eq_iff_shield
    (hb : InH b)
    (hS : ∀ x, InH x → Shield x → fee x = 2 ^ 30)
    (hU : ∀ x, InH x → ¬ Shield x → fee x = factor (grade x)) :
    fee b = 2 ^ 30 ↔ Shield b := by
  constructor
  · intro h
    by_contra hs
    rw [hU b hb hs] at h
    have hlt := two30_lt_factor (grade b)
    omega
  · intro hs
    exact hS b hb hs

/-- On `H` every fee is at least `2 ^ 30`. -/
theorem fee_ge
    (hb : InH b)
    (hS : ∀ x, InH x → Shield x → fee x = 2 ^ 30)
    (hU : ∀ x, InH x → ¬ Shield x → fee x = factor (grade x)) :
    2 ^ 30 ≤ fee b := by
  by_cases hs : Shield b
  · rw [hS b hb hs]
  · rw [hU b hb hs]
    exact le_trans (by norm_num) (factor_ge (grade b))

/-- The OwnOne stock floor on `H`: `2 ^ 30 * b ≤ stock b`. -/
theorem stock_ge
    (hb : InH b)
    (hS : ∀ x, InH x → Shield x → fee x = 2 ^ 30)
    (hU : ∀ x, InH x → ¬ Shield x → fee x = factor (grade x)) :
    2 ^ 30 * b ≤ stock fee b :=
  Nat.mul_le_mul_right b (fee_ge hb hS hU)

/-- Shield stock is exactly `2 ^ 30 * b`. -/
theorem shield_stock
    (hb : InH b)
    (hS : ∀ x, InH x → Shield x → fee x = 2 ^ 30)
    (hs : Shield b) :
    stock fee b = 2 ^ 30 * b := by
  unfold stock
  rw [hS b hb hs]

private lemma lt_two30_mul (hbpos : 0 < b) : b < 2 ^ 30 * b := by
  calc b = 1 * b := (one_mul b).symm
    _ < 2 ^ 30 * b := by
        gcongr
        norm_num

/-- Heavy characterisation on `H`: heavy `↔ Shield ∧ ¬ Mark`, given the
marked/retained weight laws as explicit hypotheses. -/
theorem heavy_iff
    (hb : InH b) (hbpos : 0 < b) (hK : 0 < K)
    (hS : ∀ x, InH x → Shield x → fee x = 2 ^ 30)
    (hU : ∀ x, InH x → ¬ Shield x → fee x = factor (grade x))
    (hMarkW : Mark b → W b = b)
    (hUnmarkedW : ¬ Mark b → W b = K * stock fee b) :
    Heavy K W b ↔ Shield b ∧ ¬ Mark b := by
  constructor
  · intro hheavy
    have hnotmark : ¬ Mark b := by
      intro hm
      unfold Heavy at hheavy
      rw [hMarkW hm] at hheavy
      have hge : 2 ^ 30 * b ≤ K * (2 ^ 30 * b) :=
        Nat.le_mul_of_pos_left _ hK
      have hassoc : K * 2 ^ 30 * b = K * (2 ^ 30 * b) := by ring
      have hlt := lt_two30_mul hbpos
      omega
    refine ⟨?_, hnotmark⟩
    -- From `K * (fee b * b) = K * 2 ^ 30 * b` cancel `K * b > 0`.
    have heq : K * (fee b * b) = K * (2 ^ 30 * b) := by
      have h1 : W b = K * (fee b * b) := hUnmarkedW hnotmark
      have h2 : W b = K * (2 ^ 30 * b) := by
        unfold Heavy at hheavy
        rw [hheavy]; ring
      rw [← h1, h2]
    have hfee : fee b = 2 ^ 30 := by
      have hKb : 0 < K * b := Nat.mul_pos hK hbpos
      have heq' : (K * b) * fee b = (K * b) * 2 ^ 30 := by
        have := heq
        ring_nf at this ⊢
        exact this
      exact Nat.mul_left_cancel hKb heq'
    exact (fee_eq_iff_shield hb hS hU).mp hfee
  · rintro ⟨hs, hm⟩
    unfold Heavy
    rw [hUnmarkedW hm, shield_stock hb hS hs]
    ring

/-- Light forces Mark on `H`: otherwise
`W b = K * stock b ≥ 2 ^ 30 * b > b`.  Shield status is not forced. -/
theorem light_imp_mark
    (hb : InH b) (hbpos : 0 < b) (hK : 0 < K)
    (hS : ∀ x, InH x → Shield x → fee x = 2 ^ 30)
    (hU : ∀ x, InH x → ¬ Shield x → fee x = factor (grade x))
    (hUnmarkedW : ¬ Mark b → W b = K * stock fee b)
    (hlight : Light W b) :
    Mark b := by
  by_contra hm
  unfold Light at hlight
  rw [hUnmarkedW hm] at hlight
  have hge : 2 ^ 30 * b ≤ K * stock fee b :=
    le_trans (stock_ge hb hS hU) (Nat.le_mul_of_pos_left _ hK)
  have hlt := lt_two30_mul hbpos
  omega

end FeeEquivalence

section Threshold

variable {fee parent : ℕ → ℕ} {b p : ℕ}

/-- The stock inequality behind the `2 ^ 35` sibling threshold: if
`stock (parent h) ≤ 2 ^ 65 * parent h`, `2 ^ 30 * b ≤ stock b`, and
`2 ^ 35 * parent h ≤ b`, then `stock (parent h) ≤ stock b`. -/
theorem threshold_stock
    (hparent : stock fee p ≤ 2 ^ 65 * p)
    (hb_stock : 2 ^ 30 * b ≤ stock fee b)
    (hge : 2 ^ 35 * p ≤ b) :
    stock fee p ≤ stock fee b := by
  calc stock fee p ≤ 2 ^ 65 * p := hparent
    _ = 2 ^ 30 * (2 ^ 35 * p) := by
          rw [show (65 : ℕ) = 30 + 35 from rfl, pow_add]; ring
    _ ≤ 2 ^ 30 * b := by gcongr
    _ ≤ stock fee b := hb_stock

/-- Consequence of the sibling threshold for an unmarked point: every
Guard+Residual terminal caller `h` (with `h % 8 = 7`) satisfies
`b < 2 ^ 35 * parent h`.  The threshold itself is an explicit hypothesis. -/
theorem unmarked_caller_bound
    {Guard Residual terminal : ℕ → Prop} {Mark : ℕ → Prop}
    (hsibling : ∀ h, Guard h → Residual h → h % 8 = 7 → terminal h →
      2 ^ 35 * parent h ≤ b → Mark b)
    (hm : ¬ Mark b) :
    ∀ h, Guard h → Residual h → h % 8 = 7 → terminal h →
      b < 2 ^ 35 * parent h := by
  intro h hg hr h8 ht
  by_contra hle
  exact hm (hsibling h hg hr h8 ht (le_of_not_gt hle))

end Threshold

section TranslationClasses

/-- Straight translation family at clock `m`: the two orbits and their odd
counts agree after translation by `γ`.  `T m` is the `m`-fold iterate and
`a m` the odd count, both abstract. -/
def StraightFamily (T a : ℕ → ℕ → ℕ) (m b γ : ℕ) : Prop :=
  T m (b + γ) = T m b ∧ T m (9 * b + 9 * γ - 1) = T m (9 * b - 1) ∧
  a m (b + γ) = a m b ∧ a m (9 * b + 9 * γ - 1) = a m (9 * b - 1)

/-- Swapped translation family at clock `m` (the families missed before
think118): the two orbits are interchanged, with odd-count slopes shifted
by `2`: `a (b + γ) = a (9 * b - 1) + 2` and
`a b = a (9 * b + 9 * γ - 1) + 2`. -/
def SwappedFamily (T a : ℕ → ℕ → ℕ) (m b γ : ℕ) : Prop :=
  T m (b + γ) = T m (9 * b - 1) ∧ T m (9 * b + 9 * γ - 1) = T m b ∧
  a m (b + γ) = a m (9 * b - 1) + 2 ∧ a m b = a m (9 * b + 9 * γ - 1) + 2

/-- The `T`-equalities of a straight family persist from clock `m` to
`m + 1` when `T` iterates a fixed step `f` (coverage is monotone in `m`). -/
theorem straight_T_succ {T a : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {m b γ : ℕ}
    (hstep : ∀ x, T (m + 1) x = f (T m x))
    (h : StraightFamily T a m b γ) :
    T (m + 1) (b + γ) = T (m + 1) b ∧
    T (m + 1) (9 * b + 9 * γ - 1) = T (m + 1) (9 * b - 1) := by
  obtain ⟨h1, h2, -, -⟩ := h
  exact ⟨by rw [hstep, hstep, h1], by rw [hstep, hstep, h2]⟩

/-- The `T`-equalities of a swapped family likewise persist to `m + 1`. -/
theorem swapped_T_succ {T a : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {m b γ : ℕ}
    (hstep : ∀ x, T (m + 1) x = f (T m x))
    (h : SwappedFamily T a m b γ) :
    T (m + 1) (b + γ) = T (m + 1) (9 * b - 1) ∧
    T (m + 1) (9 * b + 9 * γ - 1) = T (m + 1) b := by
  obtain ⟨h1, h2, -, -⟩ := h
  exact ⟨by rw [hstep, hstep, h1], by rw [hstep, hstep, h2]⟩

/-- Translation rescue: a partner `c = b + γ` with `0 < γ < 576` lies
strictly inside `(b, B)` for every `B ≥ b + 576`.  Pairing and the
non-thin tariff bound for `c` are explicit hypotheses. -/
theorem translation_rescue {Pair : ℕ → ℕ → Prop} {NonThin : ℕ → Prop}
    {b B γ : ℕ} (hγ0 : 0 < γ) (hγ : γ < 576) (hgap : b + 576 ≤ B)
    (hpair : Pair (b + γ) b) (hnonthin : NonThin (b + γ)) :
    ∃ c, b < c ∧ c < B ∧ Pair c b ∧ NonThin c :=
  ⟨b + γ, by omega, by omega, hpair, hnonthin⟩

/-- Hence a covered class allows no trap: there is no `B ≥ b + 576` with
no non-thin partner of `b` in `(b, B)`, under the same hypotheses. -/
theorem no_trap_of_translation {Pair : ℕ → ℕ → Prop} {NonThin : ℕ → Prop}
    {b B γ : ℕ} (hγ0 : 0 < γ) (hγ : γ < 576) (hgap : b + 576 ≤ B)
    (hpair : Pair (b + γ) b) (hnonthin : NonThin (b + γ))
    (hno : ∀ c, b < c → c < B → Pair c b → ¬ NonThin c) : False := by
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
    translation_rescue hγ0 hγ hgap hpair hnonthin
  exact hno c hc1 hc2 hc3 hc4

/-- An `H`–`H` translation gap `γ = 576 * k`, `k ≥ 1`, can never be a
sub-`576` rescue gap (independently of the computational fact that no such
family exists at clock `m ≤ 24`). -/
theorem hh_gap_not_rescue {γ k : ℕ} (hγ : γ = 576 * k) (hk : 0 < k) :
    ¬ γ < 576 := by
  subst hγ
  have : 576 * 1 ≤ 576 * k := Nat.mul_le_mul_left 576 hk
  omega

/-- Coverage arithmetic for the `m ≤ 24` enumeration (computational input:
800 covered classes of `H` mod `9 * 2 ^ 24`, straight ∪ swapped, out of
`262144` classes): the covered fraction is `25 / 8192 ≈ 0.305% < 0.31%`.
In particular translation rescue at clock `≤ 24` covers only a thin slice
of `H`; it does not cover every heavy point. -/
theorem covered_fraction :
    (800 : ℚ) / 262144 = 25 / 8192 ∧ (800 : ℚ) / 262144 < 31 / 10000 := by
  norm_num

/-- The number of `H` classes mod `9 * 2 ^ 24` is `2 ^ 18 = 262144`. -/
theorem h_classes_24 : (2 : ℕ) ^ 18 = 262144 := by norm_num

end TranslationClasses

#print axioms fee_eq_iff_shield
#print axioms heavy_iff
#print axioms light_imp_mark
#print axioms threshold_stock
#print axioms unmarked_caller_bound
#print axioms translation_rescue
#print axioms no_trap_of_translation
#print axioms covered_fraction

end CollatzConjecture.HeavyShieldMark
