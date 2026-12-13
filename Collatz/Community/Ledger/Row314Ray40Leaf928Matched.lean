import Collatz.Community.Ledger.Row314TwoSidedMatching

/-! # Ray-40 leaf `t ≡ 928 (mod 1024)`: Matched contacts at any rank

On the ray-40 caller `B = 27023769890578 + 21134460321792 t` with `t = 928 + 1024 m`, the helpers
`D = 901809459730 + 705277476864 t` and `E = 6005282197906 + 4696546738176 t` give, for every `m`,
the exact shortcut meetings

* `T^14 D = T^30 B`, `T^24 (9D − 1) = T^41 E`, `T^31 (9E − 1) = T^30 (9B − 1)`,

checked once as affine forms in `m` (`decide +kernel`). Both helpers are positive and `≡ 1 (mod 9)`.
So `Matched W B` holds at every rank `W` with `W D < W B` and `W E < W B` (`matched`), and such
callers drop out of any callback criterion by `Row314TwoSidedMatching.filter`. No price is proved:
the two comparisons `W D < W B`, `W E < W B` are hypotheses.
-/

namespace CollatzConjecture.Row314Ray40Leaf928Matched
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314TwoSidedMatching (Meet Helper Path Matched arm)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

/-- `t ↦ 928 + 1024 m` on the ray. -/
def leaf (m : ℕ) : ℕ := 928 + 1024 * m

def B (t : ℕ) : ℕ := 27023769890578 + 21134460321792 * t
def D (t : ℕ) : ℕ := 901809459730 + 705277476864 * t
def E (t : ℕ) : ℕ := 6005282197906 + 4696546738176 * t

/-- The three forms in `m`. -/
def fB : Form := ⟨27023769890578 + 21134460321792 * 928, 21134460321792 * 1024⟩
def fD : Form := ⟨901809459730 + 705277476864 * 928, 705277476864 * 1024⟩
def fE : Form := ⟨6005282197906 + 4696546738176 * 928, 4696546738176 * 1024⟩

theorem B_eq (m : ℕ) : B (leaf m) = value fB m := by
  unfold B leaf value fB; ring
theorem D_eq (m : ℕ) : D (leaf m) = value fD m := by
  unfold D leaf value fD; ring
theorem E_eq (m : ℕ) : E (leaf m) = value fE m := by
  unfold E leaf value fE; ring

private theorem meet_forms {f g : Form} {i j : ℕ} (pi : 2 ^ i ∣ f.slope) (pj : 2 ^ j ∣ g.slope)
    (e : endpoint f i = endpoint g j) (m : ℕ) : Meet (value f m) (value g m) :=
  ⟨i, j, by rw [endpoint_value _ _ _ pi, endpoint_value _ _ _ pj, e]⟩

theorem first_form : endpoint fB 30 = endpoint fD 14 := by decide +kernel
theorem second_form : endpoint (upper fD) 24 = endpoint fE 41 := by decide +kernel
theorem third_form : endpoint (upper fE) 31 = endpoint (upper fB) 30 := by decide +kernel

/-- `T^30 B = T^14 D` on the leaf. -/
theorem first (m : ℕ) : Meet (B (leaf m)) (D (leaf m)) := by
  rw [B_eq, D_eq]
  exact meet_forms (by decide +kernel) (by decide +kernel) first_form m

/-- `T^24 (9D − 1) = T^41 E` on the leaf. -/
theorem second (m : ℕ) : Meet (9 * D (leaf m) - 1) (E (leaf m)) := by
  rw [D_eq, E_eq, ← upper_value _ _ (by decide)]
  exact meet_forms (by decide +kernel) (by decide +kernel) second_form m

/-- `T^31 (9E − 1) = T^30 (9B − 1)` on the leaf. -/
theorem third (m : ℕ) : Meet (9 * E (leaf m) - 1) (9 * B (leaf m) - 1) := by
  rw [E_eq, B_eq, ← upper_value _ _ (by decide), ← upper_value _ _ (by decide)]
  exact meet_forms (by decide +kernel) (by decide +kernel) third_form m

theorem D_unit (t : ℕ) (h : t % 1024 = 928) : 0 < D t ∧ D t % 9 = 1 ∧ D t < B t := by
  unfold D B; omega
theorem E_unit (t : ℕ) (h : t % 1024 = 928) : 0 < E t ∧ E t % 9 = 1 ∧ E t < B t := by
  unfold E B; omega

/-- The two-helper path `B ~ D | 9D − 1 ~ E | 9E − 1 ~ 9B − 1`. -/
theorem path (m : ℕ) :
    Path (B (leaf m)) [⟨D (leaf m), false⟩, ⟨E (leaf m), false⟩] (9 * B (leaf m) - 1) :=
  ⟨first m, second m, third m⟩

/-- **Matched at any rank** where both helpers are cheaper than the caller. -/
theorem matched (W : ℕ → ℕ) (m : ℕ) (hD : W (D (leaf m)) < W (B (leaf m)))
    (hE : W (E (leaf m)) < W (B (leaf m))) : Matched W (B (leaf m)) := by
  refine ⟨_, path m, ?_⟩
  have du := D_unit (leaf m) (by unfold leaf; omega)
  have eu := E_unit (leaf m) (by unfold leaf; omega)
  intro h hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨du.1, du.2.1, hD⟩
  · exact ⟨eu.1, eu.2.1, hE⟩

/-- The same in the ray parameter `t`. -/
theorem matched_t (W : ℕ → ℕ) (t : ℕ) (leaf928 : t % 1024 = 928)
    (hD : W (D t) < W (B t)) (hE : W (E t) < W (B t)) : Matched W (B t) := by
  have e : t = leaf (t / 1024) := by unfold leaf; omega
  rw [e] at hD hE ⊢
  exact matched W _ hD hE

/-- Any shortcut-invariant `P`: the caller's comparison from the two helpers' comparisons. -/
theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (leaf928 : t % 1024 = 928) (hD : W (D t) < W (B t)) (hE : W (E t) < W (B t))
    (below : TriplingAgreementBelowWith W P (B t)) : P (B t) ↔ P (9 * B t - 1) :=
  (matched_t W t leaf928 hD hE).pay inv below

end CollatzConjecture.Row314Ray40Leaf928Matched
