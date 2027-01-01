import Collatz.Community.Ledger.Row314TwoSidedMatching

/-! # One affine matched H=6 class: `l₀ ≡ 1430 (mod 16384)` (n-f1c016a452)

On `B t = 10 + 104976 (1430 + 16384 t) = 150115690 + 1719926784 t` the helpers
`c₁ t = 31665034 + 362797056 t` and `c₂ t = 71246314 + 816293376 t` (both `≡ 10 (mod 144)`, slope
`≡ 0 (mod 144)`, below `B`) give, for every `t`,

* `T^11 B = T^4 c₁`, `T^10 (9c₁ − 1) = T^8 c₂`, `9c₂ − 1 = T^9 (9B − 1)`,

checked once as affine forms in `t` (`decide +kernel`; slope valuations 18, 11, 9).
The slope ratios are `c₁ : B = 27/128` and `c₂ : B = 243/512` exactly. Hence the path
`B ~ c₁ | 9c₁ − 1 ~ c₂ | 9c₂ − 1 ~ 9B − 1` and `Matched W B` at every rank `W` with
`W c₁ < W B` and `W c₂ < W B` (hypotheses: no price or splice is proved). This is a whole affine
class, not a single representative.
-/

namespace CollatzConjecture.Row314MatchedH6Affine1430
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314TwoSidedMatching (Meet Helper Path Matched)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

def B (t : ℕ) : ℕ := 150115690 + 1719926784 * t
def c₁ (t : ℕ) : ℕ := 31665034 + 362797056 * t
def c₂ (t : ℕ) : ℕ := 71246314 + 816293376 * t

theorem B_class (t : ℕ) : B t = 10 + 104976 * (1430 + 16384 * t) := by unfold B; ring

def fB : Form := ⟨150115690, 1719926784⟩
def f₁ : Form := ⟨31665034, 362797056⟩
def f₂ : Form := ⟨71246314, 816293376⟩

theorem B_eq (t : ℕ) : B t = value fB t := by unfold B value fB; ring
theorem c₁_eq (t : ℕ) : c₁ t = value f₁ t := by unfold c₁ value f₁; ring
theorem c₂_eq (t : ℕ) : c₂ t = value f₂ t := by unfold c₂ value f₂; ring

private theorem meet_forms {f g : Form} {i j : ℕ} (pi : 2 ^ i ∣ f.slope) (pj : 2 ^ j ∣ g.slope)
    (e : endpoint f i = endpoint g j) (t : ℕ) : Meet (value f t) (value g t) :=
  ⟨i, j, by rw [endpoint_value _ _ _ pi, endpoint_value _ _ _ pj, e]⟩

theorem lower_form : endpoint fB 11 = endpoint f₁ 4 := by decide +kernel
theorem middle_form : endpoint (upper f₁) 10 = endpoint f₂ 8 := by decide +kernel
theorem upper_form : endpoint (upper f₂) 0 = endpoint (upper fB) 9 := by decide +kernel

/-- `T^11 B = T^4 c₁`. -/
theorem lower (t : ℕ) : Meet (B t) (c₁ t) := by
  rw [B_eq, c₁_eq]
  exact meet_forms (by decide +kernel) (by decide +kernel) lower_form t

/-- `T^10 (9c₁ − 1) = T^8 c₂`. -/
theorem middle (t : ℕ) : Meet (9 * c₁ t - 1) (c₂ t) := by
  rw [c₁_eq, c₂_eq, ← upper_value _ _ (by decide)]
  exact meet_forms (by decide +kernel) (by decide +kernel) middle_form t

/-- `9c₂ − 1 = T^9 (9B − 1)`. -/
theorem upper (t : ℕ) : Meet (9 * c₂ t - 1) (9 * B t - 1) := by
  rw [c₂_eq, B_eq, ← upper_value _ _ (by decide), ← upper_value _ _ (by decide)]
  exact meet_forms (by decide +kernel) (by decide +kernel) upper_form t

/-- Buyer form: slopes `≡ 0`, intercepts `≡ 10 (mod 144)`; both helpers positive, `≡ 1 (mod 9)`,
below `B`; slope ratios `27/128` and `243/512`. -/
theorem helpers (t : ℕ) :
    362797056 % 144 = 0 ∧ 31665034 % 144 = 10 ∧ 816293376 % 144 = 0 ∧ 71246314 % 144 = 10 ∧
      128 * 362797056 = 27 * 1719926784 ∧ 512 * 816293376 = 243 * 1719926784 ∧
      0 < c₁ t ∧ c₁ t % 9 = 1 ∧ c₁ t < B t ∧ 0 < c₂ t ∧ c₂ t % 9 = 1 ∧ c₂ t < B t := by
  unfold c₁ c₂ B; omega

/-- The two-helper path `B ~ c₁ | 9c₁ − 1 ~ c₂ | 9c₂ − 1 ~ 9B − 1`. -/
theorem path (t : ℕ) : Path (B t) [⟨c₁ t, false⟩, ⟨c₂ t, false⟩] (9 * B t - 1) :=
  ⟨lower t, middle t, upper t⟩

/-- **Matched at any rank** where both helpers are cheaper than the caller. -/
theorem matched (W : ℕ → ℕ) (t : ℕ) (h₁ : W (c₁ t) < W (B t)) (h₂ : W (c₂ t) < W (B t)) :
    Matched W (B t) := by
  refine ⟨_, path t, ?_⟩
  obtain ⟨-, -, -, -, -, -, p₁, m₁, -, p₂, m₂, -⟩ := helpers t
  intro h hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨p₁, m₁, h₁⟩
  · exact ⟨p₂, m₂, h₂⟩

/-- Any shortcut-invariant `P`: the caller's comparison from the two helpers'. -/
theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (h₁ : W (c₁ t) < W (B t)) (h₂ : W (c₂ t) < W (B t))
    (below : TriplingAgreementBelowWith W P (B t)) : P (B t) ↔ P (9 * B t - 1) :=
  (matched W t h₁ h₂).pay inv below

end CollatzConjecture.Row314MatchedH6Affine1430
