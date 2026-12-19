import Collatz.Community.Ledger.Row314TwoSidedMatching

/-! # Matched two-helper contacts at four exact H=6 complement representatives (n-e4694788c5)

At `B = 10 + 104976 l₀` (`k = 729 l₀`, `l₀ ∈ {4, 46, 53, 59}`) two helpers `c₁, c₂ < B`, both
`≡ 10 (mod 144)` (so `≡ 1 (mod 9)`), give actual shortcut meetings

* lower `T^i c₁ = T^j B`, middle `T^r (9c₁ − 1) = T^s c₂`, upper `T^p (9c₂ − 1) = T^q (9B − 1)`,

with the clocks of n-e4694788c5 (each checked by `decide +kernel`). Hence the path
`B ~ c₁ | 9c₁ − 1 ~ c₂ | 9c₂ − 1 ~ 9B − 1` and `Matched W B` at any rank `W` with
`W c₁ < W B` and `W c₂ < W B` (explicit hypotheses: no price, splice or Paid is proved).
Census arithmetic: the complement `1 ≤ l₀ ≤ 120`, `3 ∤ l₀` has 80 members, and the census counts
20 / 52 / 79 (CLK 32 / 48 / 96, taken as given) are the stated fractions of it.
As n-e4694788c5 says, these are descent contacts at single representatives, not affine classes.
-/

namespace CollatzConjecture.Row314MatchedH6Examples
open Row314TwoSidedMatching (Meet Helper Path Matched)

set_option maxRecDepth 100000

/-- The caller at `l₀`. -/
def B (l : ℕ) : ℕ := 10 + 104976 * l

/-- One example: `l₀`, helpers, and clocks `(i,j)` lower, `(r,s)` middle, `(p,q)` upper. -/
structure Example where
  l : ℕ
  c₁ : ℕ
  c₂ : ℕ
  i : ℕ
  j : ℕ
  r : ℕ
  s : ℕ
  p : ℕ
  q : ℕ

def Example.Valid (e : Example) : Prop :=
  0 < e.c₁ ∧ 0 < e.c₂ ∧ e.c₁ < B e.l ∧ e.c₂ < B e.l ∧ e.c₁ % 144 = 10 ∧ e.c₂ % 144 = 10 ∧
    shortcutStep^[e.i] e.c₁ = shortcutStep^[e.j] (B e.l) ∧
    shortcutStep^[e.r] (9 * e.c₁ - 1) = shortcutStep^[e.s] e.c₂ ∧
    shortcutStep^[e.p] (9 * e.c₂ - 1) = shortcutStep^[e.q] (9 * B e.l - 1)

instance (e : Example) : Decidable e.Valid := by unfold Example.Valid; infer_instance

def ex4 : Example := ⟨4, 21034, 177130, 30, 47, 37, 48, 36, 42⟩
def ex46 : Example := ⟨46, 2890, 1289242, 4, 48, 28, 40, 29, 42⟩
def ex53 : Example := ⟨53, 139258, 521578, 15, 33, 48, 26, 43, 48⟩
def ex59 : Example := ⟨59, 65386, 163306, 9, 33, 24, 38, 34, 44⟩

def examples : List Example := [ex4, ex46, ex53, ex59]

theorem valid : ∀ e ∈ examples, e.Valid := by decide +kernel

/-- The three meetings give the two-helper path. -/
theorem path {e : Example} (v : e.Valid) :
    Path (B e.l) [⟨e.c₁, false⟩, ⟨e.c₂, false⟩] (9 * B e.l - 1) := by
  obtain ⟨_, _, _, _, _, _, lo, mid, up⟩ := v
  exact ⟨⟨e.j, e.i, lo.symm⟩, ⟨e.r, e.s, mid⟩, ⟨e.p, e.q, up⟩⟩

/-- **Matched at any rank** where both helpers are cheaper than `B`. -/
theorem matched (W : ℕ → ℕ) {e : Example} (mem : e ∈ examples)
    (h₁ : W e.c₁ < W (B e.l)) (h₂ : W e.c₂ < W (B e.l)) : Matched W (B e.l) := by
  have v := valid e mem
  refine ⟨_, path v, ?_⟩
  obtain ⟨p₁, p₂, _, _, m₁, m₂, _⟩ := v
  intro h hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨p₁, by show e.c₁ % 9 = 1; omega, h₁⟩
  · exact ⟨p₂, by show e.c₂ % 9 = 1; omega, h₂⟩

/-- Any shortcut-invariant `P`: `B`'s comparison from the two helpers' (via `Matched.pay`). -/
theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {e : Example}
    (mem : e ∈ examples) (h₁ : W e.c₁ < W (B e.l)) (h₂ : W e.c₂ < W (B e.l))
    (below : TriplingAgreementBelowWith W P (B e.l)) : P (B e.l) ↔ P (9 * B e.l - 1) :=
  (matched W mem h₁ h₂).pay inv below

/-! ## Census arithmetic (enumeration counts as hypotheses) -/

/-- The complement representatives `1 ≤ l₀ ≤ 120`, `3 ∤ l₀`. -/
def complement : Finset ℕ := (Finset.Icc 1 120).filter (fun l => l % 3 ≠ 0)

theorem complement_card : complement.card = 80 := by decide

/-- Given matched sets with the census counts, their fractions of the complement are
`1/4`, `13/20` (still below the class density `2/3`) and `79/80`. -/
theorem census {M32 M48 M96 : Finset ℕ} (s32 : M32 ⊆ complement) (s48 : M48 ⊆ complement)
    (s96 : M96 ⊆ complement) (c32 : M32.card = 20) (c48 : M48.card = 52) (c96 : M96.card = 79) :
    (M32.card : ℚ) / complement.card = 1 / 4 ∧ (M48.card : ℚ) / complement.card = 13 / 20 ∧
      (M48.card : ℚ) / complement.card < 2 / 3 ∧ (M96.card : ℚ) / complement.card = 79 / 80 ∧
      (complement \ M96).card = 1 := by
  have _ := s32; have _ := s48
  rw [c32, c48, c96, complement_card]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr s96, complement_card, c96]

end CollatzConjecture.Row314MatchedH6Examples
