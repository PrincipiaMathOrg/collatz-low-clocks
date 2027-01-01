import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proxy-edge false-positive interval

Abstract rational core for part `lean-7927c668f1eb`, formalizing the
statement asked for by tcejvan19: an edge is genuine iff `r < mu`, the
coefficient-1 proxy accepts iff `r < 1`, and in the branch `mu < 1` the
false positives are exactly `r ∈ [mu, 1)`.

This file proves only that order-theoretic sharpness statement, plus the
dual false-negative interval and the endpoint/trichotomy forms.  It does
not identify `r` or `mu` with any actual W303 gate, Supports edge, or
funded-path quantity; that identification, and any transfer to
`Remaining`, remains an explicit external link.  No callback is
discharged by this arithmetic core alone.
-/

namespace ProxyEdgeFalsePositive

/-- The genuine edge test at threshold `mu`. -/
def Genuine (r mu : ℚ) : Prop := r < mu

/-- The coefficient-1 proxy edge test. -/
def Proxy (r : ℚ) : Prop := r < 1

/-- A proxy false positive: accepted by the proxy, not genuine. -/
def FalsePositive (r mu : ℚ) : Prop := Proxy r ∧ ¬ Genuine r mu

/-- A proxy false negative: genuine, but rejected by the proxy. -/
def FalseNegative (r mu : ℚ) : Prop := Genuine r mu ∧ ¬ Proxy r

theorem genuine_iff {r mu : ℚ} : Genuine r mu ↔ r < mu := Iff.rfl

theorem proxy_iff {r : ℚ} : Proxy r ↔ r < 1 := Iff.rfl

/-- False positives are exactly the half-open interval `[mu, 1)`.
No hypothesis on `mu` is needed: the interval is empty unless `mu < 1`. -/
theorem falsePositive_iff {r mu : ℚ} :
    FalsePositive r mu ↔ mu ≤ r ∧ r < 1 := by
  unfold FalsePositive Proxy Genuine
  constructor
  · rintro ⟨hr1, hnot⟩
    exact ⟨le_of_not_gt hnot, hr1⟩
  · rintro ⟨hmu, hr1⟩
    exact ⟨hr1, not_lt.mpr hmu⟩

/-- In the branch `mu < 1`, the false-positive interval is inhabited,
with left endpoint `r = mu` itself a false positive. -/
theorem falsePositive_mu_of_mu_lt_one {mu : ℚ} (hmu : mu < 1) :
    FalsePositive mu mu :=
  falsePositive_iff.mpr ⟨le_rfl, hmu⟩

/-- A false positive can occur only in the branch `mu < 1`. -/
theorem mu_lt_one_of_falsePositive {r mu : ℚ}
    (h : FalsePositive r mu) : mu < 1 := by
  have h' := falsePositive_iff.mp h
  linarith

/-- The right endpoint is sharp: `r = 1` is never a false positive,
since the proxy test is strict. -/
theorem not_falsePositive_one {mu : ℚ} : ¬ FalsePositive 1 mu := by
  intro h
  have h' := falsePositive_iff.mp h
  linarith

/-- The left endpoint is sharp: `r = mu` is never genuine. -/
theorem not_genuine_mu {mu : ℚ} : ¬ Genuine mu mu :=
  lt_irrefl mu

/-- If `1 ≤ mu`, the proxy has no false positives: proxy acceptance
implies genuineness. -/
theorem genuine_of_proxy_of_one_le_mu {r mu : ℚ}
    (hmu : 1 ≤ mu) (hr : Proxy r) : Genuine r mu := by
  unfold Proxy Genuine at *
  linarith

theorem no_falsePositive_of_one_le_mu {r mu : ℚ}
    (hmu : 1 ≤ mu) : ¬ FalsePositive r mu := by
  rintro ⟨hr, hnot⟩
  exact hnot (genuine_of_proxy_of_one_le_mu hmu hr)

/-- If `mu ≤ 1`, genuineness implies proxy acceptance; the proxy is a
one-sided over-approximation exactly in this branch. -/
theorem proxy_of_genuine_of_mu_le_one {r mu : ℚ}
    (hmu : mu ≤ 1) (hr : Genuine r mu) : Proxy r := by
  unfold Proxy Genuine at *
  linarith

/-- At `mu = 1` the proxy test is exact. -/
theorem proxy_iff_genuine_of_mu_eq_one {r : ℚ} :
    Proxy r ↔ Genuine r 1 := Iff.rfl

/-- Trichotomy: every ratio is genuine, a false positive, or rejected
by the proxy.  The three cases are the intervals `r < mu`,
`mu ≤ r < 1`, and `1 ≤ r`. -/
theorem trichotomy (r mu : ℚ) :
    Genuine r mu ∨ FalsePositive r mu ∨ ¬ Proxy r := by
  by_cases h1 : r < mu
  · exact Or.inl h1
  · by_cases h2 : r < 1
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr h2)

/-- The genuine and false-positive cases are disjoint. -/
theorem not_genuine_and_falsePositive {r mu : ℚ} :
    ¬ (Genuine r mu ∧ FalsePositive r mu) := by
  rintro ⟨hg, -, hnot⟩
  exact hnot hg

/-- Dual statement: false negatives are exactly `[1, mu)`, nonempty
only in the branch `1 < mu`. -/
theorem falseNegative_iff {r mu : ℚ} :
    FalseNegative r mu ↔ 1 ≤ r ∧ r < mu := by
  unfold FalseNegative Proxy Genuine
  constructor
  · rintro ⟨hrmu, hnot⟩
    exact ⟨le_of_not_gt hnot, hrmu⟩
  · rintro ⟨h1, hrmu⟩
    exact ⟨hrmu, not_lt.mpr h1⟩

theorem one_lt_mu_of_falseNegative {r mu : ℚ}
    (h : FalseNegative r mu) : 1 < mu := by
  have h' := falseNegative_iff.mp h
  linarith

theorem falseNegative_one_of_one_lt_mu {mu : ℚ} (hmu : 1 < mu) :
    FalseNegative 1 mu :=
  falseNegative_iff.mpr ⟨le_rfl, hmu⟩

/-- Consumer form: a proxy-accepted edge is genuine iff it avoids the
false-positive interval, i.e. iff `r < mu` rather than merely `r < 1`.
Any transfer of a proxy edge to a genuine Supports edge must supply
exactly this extra comparison. -/
theorem genuine_of_proxy_iff {r mu : ℚ} (hr : Proxy r) :
    Genuine r mu ↔ ¬ FalsePositive r mu := by
  constructor
  · intro hg hfp
    exact hfp.2 hg
  · intro hnot
    by_contra hg
    exact hnot ⟨hr, hg⟩

end ProxyEdgeFalsePositive

#print axioms ProxyEdgeFalsePositive.falsePositive_iff
#print axioms ProxyEdgeFalsePositive.falseNegative_iff
#print axioms ProxyEdgeFalsePositive.trichotomy
#print axioms ProxyEdgeFalsePositive.genuine_of_proxy_iff
