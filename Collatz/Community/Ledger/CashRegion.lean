namespace CashRegion

/-- Cash-receiver region from tcejvan19 n-241173e53e: variables `b` (buyer),
`tau` (valuation clock), `f`; `a0 = b - tau >= 0`. -/
def Region (b tau f : Nat) : Prop :=
  200 * b + 4714 < 351 * tau ∧
  3042 * tau ≤ 1800 * b + 42075 ∧
  200 * b + 4129 + 351 * f < 351 * tau ∧
  tau ≤ b

/-- The `a0 >= 1` variant: `tau + 1 ≤ b`. -/
def Region1 (b tau f : Nat) : Prop :=
  Region b tau f ∧ tau + 1 ≤ b

/-- Witness clock `ceil ((200b + 4715) / 351)`. -/
def tauOf (b : Nat) : Nat :=
  (200 * b + 5065) / 351

theorem tauOf_spec (b : Nat) :
    200 * b + 4714 < 351 * tauOf b ∧ 351 * tauOf b ≤ 200 * b + 5065 := by
  unfold tauOf
  omega

theorem region_tauOf {b : Nat} (hb : 32 ≤ b) : Region b (tauOf b) 1 := by
  unfold Region tauOf
  omega

theorem region1_tauOf {b : Nat} (hb : 34 ≤ b) : Region1 b (tauOf b) 1 := by
  unfold Region1 Region tauOf
  omega

theorem exists_region_iff (b : Nat) :
    (∃ tau f, Region b tau f) ↔ 32 ≤ b := by
  constructor
  · rintro ⟨tau, f, h⟩
    obtain ⟨h1, -, -, h4⟩ := h
    omega
  · intro hb
    exact ⟨tauOf b, 1, region_tauOf hb⟩

theorem exists_region1_iff (b : Nat) :
    (∃ tau f, Region1 b tau f) ↔ 34 ≤ b := by
  constructor
  · rintro ⟨tau, f, h, hle⟩
    obtain ⟨h1, -, -, -⟩ := h
    omega
  · intro hb
    exact ⟨tauOf b, 1, region1_tauOf hb⟩

/-- Exact `f` bound from the third inequality and `tau ≤ b`
(no asymptotic `tau/b` ratio is claimed). -/
theorem f_bound {b tau f : Nat} (h : Region b tau f) :
    351 * f + 4129 < 151 * b := by
  obtain ⟨-, -, h3, h4⟩ := h
  omega

theorem ex_32 : Region 32 32 2 := by unfold Region; omega

theorem ex_100 : Region 100 73 4 := by unfold Region; omega

theorem ex_1000 : Region 1000 605 23 := by unfold Region; omega

end CashRegion
