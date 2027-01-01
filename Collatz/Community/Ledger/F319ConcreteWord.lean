import Mathlib
import Collatz.Community.Ledger.F319CashInvisibility

/-!
[lean-h] f319 concrete ancestor-word identification,
lean-ba6322e3f027 (paper n-66f51c50c0, n-50d3e12fe0,
n-b580c0e259), consuming landed F319CashInvisibility.

A backward word is a `List Bool` (`true` = odd letter,
`false` = even letter, in backward-traversal order).
`evenPositions W` lists, for each even letter, the number
`b` of odd letters before it.  The required residue mod 243
is the sum of `term 5 b` over those positions, and the
intermediate constraint at odd count `b < 4` is the partial
sum over positions `<= b` in `ZMod (3^(b+1))` (the paper's
mod `3^min(b+1,5)` for `b <= 3`, plus the final mod 243).

Proved here: position count/bounds; deleting late evens
(`b >= 5`) preserves residue and all partial constraints
and leaves positions `<= 4` with no more evens, so `gmin`
is a finite check over position lists in `{0,1,2,3,4}`
(`gmin_lower_bound`); the word slope
`alpha = 2^(E-d) * 2^g * (2/3)^(u-n)` cashes iff the exact
rational inequality holds, with no equality case
(`word_cash_iff`, `word_cash_dichotomy`); padding odd
letters preserves positions/residue/feasibility and
eventually cashes (`exists_pad_cash_feasible`).

Caller obligations remaining: that a concrete ancestor of
`T^n(U_d)` is represented by such a word with the stated
slope/residue targets (cell value `zcell = 68 * 2^-d` and
its partial targets), and the finite `gmin(d)` table
itself.  Step-on-S and Gamma are NOT established here.
-/

namespace CollatzConjecture.F319ConcreteWord

open CollatzConjecture.F319CashInvisibility

/-- Number of odd letters. -/
def odds : List Bool → ℕ
  | [] => 0
  | true :: W => odds W + 1
  | false :: W => odds W

/-- Number of even letters. -/
def evens : List Bool → ℕ
  | [] => 0
  | true :: W => evens W
  | false :: W => evens W + 1

/-- Even-letter positions (odd count before each even),
starting the odd count at `b`. -/
def evenPosFrom : ℕ → List Bool → List ℕ
  | _, [] => []
  | b, true :: W => evenPosFrom (b + 1) W
  | b, false :: W => b :: evenPosFrom b W

/-- Even-letter positions of a word. -/
def evenPositions (W : List Bool) : List ℕ :=
  evenPosFrom 0 W

theorem length_evenPosFrom (b : ℕ) (W : List Bool) :
    (evenPosFrom b W).length = evens W := by
  induction W generalizing b with
  | nil => rfl
  | cons a W ih =>
    cases a <;> simp [evenPosFrom, evens, ih]

theorem length_evenPositions (W : List Bool) :
    (evenPositions W).length = evens W :=
  length_evenPosFrom 0 W

theorem mem_evenPosFrom_bounds {b b₀ : ℕ} {W : List Bool}
    (h : b ∈ evenPosFrom b₀ W) : b₀ ≤ b ∧ b ≤ b₀ + odds W := by
  induction W generalizing b₀ with
  | nil => simp [evenPosFrom] at h
  | cons a W ih =>
    cases a with
    | false =>
      simp only [evenPosFrom, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨le_rfl, Nat.le_add_right _ _⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨h1, by simpa [odds] using h2⟩
    | true =>
      simp only [evenPosFrom] at h
      obtain ⟨h1, h2⟩ := ih h
      have hodd : odds (true :: W) = odds W + 1 := rfl
      omega

theorem mem_evenPositions_le {b : ℕ} {W : List Bool}
    (h : b ∈ evenPositions W) : b ≤ odds W := by
  have := (mem_evenPosFrom_bounds h).2
  simpa using this

/-- Required residue mod 243 of a position list. -/
def residueOf (L : List ℕ) : ZMod (3 ^ 5) :=
  (L.map (term 5)).sum

/-- Partial residue at odd count `b`, mod `3^(b+1)`. -/
def partialOf (b : ℕ) (L : List ℕ) : ZMod (3 ^ (b + 1)) :=
  ((L.filter (· ≤ b)).map (term (b + 1))).sum

/-- Feasibility of a position list against a final cell
residue and partial targets at `b = 0,1,2,3`. -/
def FeasibleList (zcell : ZMod (3 ^ 5))
    (target : (b : ℕ) → ZMod (3 ^ (b + 1))) (L : List ℕ) : Prop :=
  residueOf L = zcell ∧ ∀ b < 4, partialOf b L = target b

/-- Feasibility of a word, via its even positions. -/
def FeasibleWord (zcell : ZMod (3 ^ 5))
    (target : (b : ℕ) → ZMod (3 ^ (b + 1)))
    (W : List Bool) : Prop :=
  FeasibleList zcell target (evenPositions W)

/-- Deleting late evens (`b >= 5`) preserves feasibility,
leaves positions `<= 4`, and does not increase the count.
This is the `gmin` finite reduction. -/
theorem feasible_filter_lt_five {zcell : ZMod (3 ^ 5)}
    {target : (b : ℕ) → ZMod (3 ^ (b + 1))} {L : List ℕ}
    (h : FeasibleList zcell target L) :
    FeasibleList zcell target (L.filter (· < 5))
      ∧ (∀ b ∈ L.filter (· < 5), b ≤ 4)
      ∧ (L.filter (· < 5)).length ≤ L.length := by
  obtain ⟨hres, hpart⟩ := h
  have hfeas := feasibility_mod243 L zcell hres
  refine ⟨⟨?_, ?_⟩, hfeas.2.1, hfeas.2.2⟩
  · exact hfeas.1
  · intro b hb
    have hfilter : (L.filter (· < 5)).filter (· ≤ b)
        = L.filter (· ≤ b) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hx : x ≤ b
      · have hx5 : x < 5 := lt_of_le_of_lt hx (by omega)
        simp [hx, hx5]
      · simp [hx]
    unfold partialOf
    rw [hfilter]
    exact hpart b hb

/-- `gmin` lower bound form: if no position list in
`{0,1,2,3,4}` of length `< g` is feasible, then no word
with fewer than `g` evens is feasible. -/
theorem gmin_lower_bound {zcell : ZMod (3 ^ 5)}
    {target : (b : ℕ) → ZMod (3 ^ (b + 1))} {g : ℕ}
    (hfin : ∀ L : List ℕ, (∀ b ∈ L, b ≤ 4) → L.length < g →
      ¬ FeasibleList zcell target L)
    {W : List Bool} (hW : evens W < g) :
    ¬ FeasibleWord zcell target W := by
  intro hfeas
  obtain ⟨hfeas', hle, hlen⟩ :=
    feasible_filter_lt_five hfeas
  apply hfin _ hle _ hfeas'
  rw [length_evenPositions] at hlen
  omega

/-- Slope of a word ancestor, per unit `w`. -/
def slope (E d n : ℤ) (W : List Bool) : ℚ :=
  (2 : ℚ) ^ (E - d) * 2 ^ (evens W : ℤ)
    * (2 / 3) ^ ((odds W : ℤ) - n)

/-- Cash for an actual word, exact rational form. -/
theorem word_cash_iff (E d n : ℤ) (W : List Bool)
    (w : ℚ) (hw : 0 < w) :
    196609 * (slope E d n W * w) < (2 : ℚ) ^ (E + 2) / 27 * w
      ↔ 27 * 196609
        < (2 : ℚ) ^ (d + 2 - (evens W : ℤ))
          * (3 / 2) ^ ((odds W : ℤ) - n) := by
  unfold slope
  have e : (2 : ℚ) ^ (E - d) * 2 ^ (evens W : ℤ)
        * (2 / 3) ^ ((odds W : ℤ) - n) * w
      = (2 : ℚ) ^ (E - d) * 2 ^ (evens W : ℤ)
        * (2 / 3) ^ ((odds W : ℤ) - n) * w := rfl
  rw [e]
  exact cash_iff E d (evens W : ℤ) (odds W : ℤ) n w hw

/-- Cash for an actual word is a strict dichotomy. -/
theorem word_cash_dichotomy (d n : ℤ) (W : List Bool) :
    27 * 196609
        < (2 : ℚ) ^ (d + 2 - (evens W : ℤ))
          * (3 / 2) ^ ((odds W : ℤ) - n)
      ∨ (2 : ℚ) ^ (d + 2 - (evens W : ℤ))
          * (3 / 2) ^ ((odds W : ℤ) - n)
        < 27 * 196609 :=
  cash_dichotomy d (evens W : ℤ) (odds W : ℤ) n

/-- Cash threshold at integer exponents. -/
def cashHolds (d g t : ℤ) : Prop :=
  27 * 196609 < (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ t

theorem cashHolds_succ_t {d g t : ℤ} (h : cashHolds d g t) :
    cashHolds d g (t + 1) := by
  unfold cashHolds at h ⊢
  have hpos : 0 < (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ t :=
    mul_pos (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _)
  have e : (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ (t + 1)
      = ((2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ t) * (3 / 2) := by
    rw [zpow_add₀ (by norm_num : (3 / 2 : ℚ) ≠ 0)]
    ring
  rw [e]
  nlinarith [h, hpos]

theorem cashHolds_mono_t {d g t t' : ℤ} (h : cashHolds d g t)
    (hle : t ≤ t') : cashHolds d g t' := by
  have key : ∀ m : ℕ, cashHolds d g (t + (m : ℤ)) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have hsucc := cashHolds_succ_t ih
      have e : t + ((m + 1 : ℕ) : ℤ) = t + (m : ℤ) + 1 := by
        push_cast
        ring
      rwa [e]
  have hm := key (t' - t).toNat
  have hcast : (((t' - t).toNat : ℕ) : ℤ) = t' - t :=
    Int.toNat_of_nonneg (by omega)
  rw [hcast] at hm
  have e : t + (t' - t) = t' := by ring
  rwa [e] at hm

theorem exists_cashHolds (d g : ℤ) :
    ∃ k : ℕ, cashHolds d g k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    ((27 * 196609 : ℚ) / (2 : ℚ) ^ (d + 2 - g))
    (show (1 : ℚ) < 3 / 2 by norm_num)
  refine ⟨k, ?_⟩
  unfold cashHolds
  have hpos : 0 < (2 : ℚ) ^ (d + 2 - g) :=
    zpow_pos (by norm_num) _
  have hk2 : (27 * 196609 : ℚ)
      < (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ k := by
    have hmul := mul_lt_mul_of_pos_left hk hpos
    rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at hmul
  rwa [zpow_natCast]

theorem odds_append_replicate_true (W : List Bool) (k : ℕ) :
    odds (W ++ List.replicate k true) = odds W + k := by
  induction W with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      simp [odds, ih]
  | cons a W ih =>
    cases a <;> simp [odds, ih] <;> omega

theorem evens_append_replicate_true (W : List Bool) (k : ℕ) :
    evens (W ++ List.replicate k true) = evens W := by
  induction W with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      simp [evens, ih]
  | cons a W ih =>
    cases a <;> simp [evens, ih]

theorem evenPosFrom_append_replicate_true (b : ℕ)
    (W : List Bool) (k : ℕ) :
    evenPosFrom b (W ++ List.replicate k true)
      = evenPosFrom b W := by
  induction W generalizing b with
  | nil =>
    simp only [List.nil_append]
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      simp [evenPosFrom, ih]
  | cons a W ih =>
    cases a <;> simp [evenPosFrom, ih]

theorem evenPositions_append_replicate_true
    (W : List Bool) (k : ℕ) :
    evenPositions (W ++ List.replicate k true)
      = evenPositions W :=
  evenPosFrom_append_replicate_true 0 W k

/-- Padding odd letters preserves feasibility and
eventually cashes: a feasible word has a feasible,
cashing odd-padding with the same evens/positions. -/
theorem exists_pad_cash_feasible
    {zcell : ZMod (3 ^ 5)}
    {target : (b : ℕ) → ZMod (3 ^ (b + 1))}
    (d n : ℤ) (W : List Bool)
    (hfeas : FeasibleWord zcell target W) :
    ∃ k : ℕ,
      FeasibleWord zcell target (W ++ List.replicate k true)
        ∧ evens (W ++ List.replicate k true) = evens W
        ∧ cashHolds d (evens W : ℤ)
            ((odds (W ++ List.replicate k true) : ℤ) - n) := by
  obtain ⟨k, hk⟩ := exists_cashHolds d (evens W : ℤ)
  refine ⟨k + n.natAbs, ?_, evens_append_replicate_true W _, ?_⟩
  · unfold FeasibleWord
    rw [evenPositions_append_replicate_true]
    exact hfeas
  · rw [odds_append_replicate_true]
    apply cashHolds_mono_t hk
    push_cast
    have h1 : (n : ℤ) ≤ |n| := le_abs_self n
    have h2 : (0 : ℤ) ≤ (odds W : ℤ) := by positivity
    omega

end CollatzConjecture.F319ConcreteWord
