import Collatz.Community.Ledger.Row314TwoSidedMatching

/-! # Ray-40 leaf `t ≡ 147 (mod 2048)` with helper `D2`: Matched contacts at any rank

On the ray-40 caller `B t = 27023769890578 + 21134460321792 t` take `t = 147 + 2048 m`. With
`D2 y = 54317554026130 + 50779978334208 y` at `y = 36 + 512 m` and
`E t = 6005282197906 + 4696546738176 t`, for every `m` there are exact shortcut meetings

* `T^17 D2 = T^32 B`, `T^26 (9 D2 − 1) = T^42 E`, `T^31 (9E − 1) = T^30 (9B − 1)`,

checked once as affine forms in `m` (`decide +kernel`; the slopes have 2-adic valuation 41, 26
and 42). `B, D2, E ≡ 82 (mod 576)`, `D2, E < B`, and both helpers lie on the whole-leaf gates
`⟨820882, 663552⟩` (b81_19) and `⟨36754051474, 24461180928⟩` (b6561_3297) (`D2_gate`, `E_gate`).
So `Matched W B` holds at every rank `W` with `W D2 < W B` and `W E < W B` (`matched`, `matched_t`).
No price, Shield or Foot membership is proved: the two comparisons are hypotheses.
-/

namespace CollatzConjecture.Row314Ray40D2Leaf147Matched
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314TwoSidedMatching (Meet Helper Path Matched arm)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

/-- `m ↦ t = 147 + 2048 m` on the ray. -/
def leaf (m : ℕ) : ℕ := 147 + 2048 * m
/-- `m ↦ y = 36 + 512 m`, the helper parameter (`y = (t − 3) / 4`). -/
def leafY (m : ℕ) : ℕ := 36 + 512 * m

def B (t : ℕ) : ℕ := 27023769890578 + 21134460321792 * t
def D2 (y : ℕ) : ℕ := 54317554026130 + 50779978334208 * y
def E (t : ℕ) : ℕ := 6005282197906 + 4696546738176 * t

def fB : Form := ⟨27023769890578 + 21134460321792 * 147, 21134460321792 * 2048⟩
def fD : Form := ⟨54317554026130 + 50779978334208 * 36, 50779978334208 * 512⟩
def fE : Form := ⟨6005282197906 + 4696546738176 * 147, 4696546738176 * 2048⟩

theorem B_eq (m : ℕ) : B (leaf m) = value fB m := by
  unfold B leaf value fB; ring
theorem D_eq (m : ℕ) : D2 (leafY m) = value fD m := by
  unfold D2 leafY value fD; ring
theorem E_eq (m : ℕ) : E (leaf m) = value fE m := by
  unfold E leaf value fE; ring

private theorem meet_forms {f g : Form} {i j : ℕ} (pi : 2 ^ i ∣ f.slope) (pj : 2 ^ j ∣ g.slope)
    (e : endpoint f i = endpoint g j) (m : ℕ) : Meet (value f m) (value g m) :=
  ⟨i, j, by rw [endpoint_value _ _ _ pi, endpoint_value _ _ _ pj, e]⟩

theorem first_form : endpoint fB 32 = endpoint fD 17 := by decide +kernel
theorem second_form : endpoint (upper fD) 26 = endpoint fE 42 := by decide +kernel
theorem third_form : endpoint (upper fE) 31 = endpoint (upper fB) 30 := by decide +kernel

/-- `T^32 B = T^17 D2` on the leaf. -/
theorem first (m : ℕ) : Meet (B (leaf m)) (D2 (leafY m)) := by
  rw [B_eq, D_eq]
  exact meet_forms (by decide +kernel) (by decide +kernel) first_form m

/-- `T^26 (9 D2 − 1) = T^42 E` on the leaf. -/
theorem second (m : ℕ) : Meet (9 * D2 (leafY m) - 1) (E (leaf m)) := by
  rw [D_eq, E_eq, ← upper_value _ _ (by decide)]
  exact meet_forms (by decide +kernel) (by decide +kernel) second_form m

/-- `T^31 (9E − 1) = T^30 (9B − 1)` on the leaf. -/
theorem third (m : ℕ) : Meet (9 * E (leaf m) - 1) (9 * B (leaf m) - 1) := by
  rw [E_eq, B_eq, ← upper_value _ _ (by decide), ← upper_value _ _ (by decide)]
  exact meet_forms (by decide +kernel) (by decide +kernel) third_form m

/-- All three are `82 (mod 576)`; both helpers are positive, `≡ 1 (mod 9)` and below `B`. -/
theorem residues (m : ℕ) :
    B (leaf m) % 576 = 82 ∧ D2 (leafY m) % 576 = 82 ∧ E (leaf m) % 576 = 82 := by
  unfold B D2 E leaf leafY; omega

theorem D_unit (m : ℕ) : 0 < D2 (leafY m) ∧ D2 (leafY m) % 9 = 1 ∧ D2 (leafY m) < B (leaf m) := by
  unfold D2 B leaf leafY; omega
theorem E_unit (m : ℕ) : 0 < E (leaf m) ∧ E (leaf m) % 9 = 1 ∧ E (leaf m) < B (leaf m) := by
  unfold E B leaf; omega

/-- `D2` on the b81_19 gate `⟨820882, 663552⟩`, whole leaf. -/
theorem D2_gate (m : ℕ) : D2 (leafY m) = 820882 + 663552 * (2836848918 + 39182082048 * m) := by
  unfold D2 leafY; ring
/-- `E` on the b6561_3297 gate `⟨36754051474, 24461180928⟩`, whole leaf. -/
theorem E_gate (m : ℕ) : E (leaf m) = 36754051474 + 24461180928 * (28468 + 393216 * m) := by
  unfold E leaf; ring

/-- The two-helper path `B ~ D2 | 9 D2 − 1 ~ E | 9E − 1 ~ 9B − 1`. -/
theorem path (m : ℕ) :
    Path (B (leaf m)) [⟨D2 (leafY m), false⟩, ⟨E (leaf m), false⟩] (9 * B (leaf m) - 1) :=
  ⟨first m, second m, third m⟩

/-- **Matched at any rank** where both helpers are cheaper than the caller. -/
theorem matched (W : ℕ → ℕ) (m : ℕ) (hD : W (D2 (leafY m)) < W (B (leaf m)))
    (hE : W (E (leaf m)) < W (B (leaf m))) : Matched W (B (leaf m)) := by
  refine ⟨_, path m, ?_⟩
  have du := D_unit m
  have eu := E_unit m
  intro h hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨du.1, du.2.1, hD⟩
  · exact ⟨eu.1, eu.2.1, hE⟩

/-- The same in the ray parameter `t ≡ 147 (mod 2048)`, helper at `y = (t − 3) / 4`. -/
theorem matched_t (W : ℕ → ℕ) (t : ℕ) (leaf147 : t % 2048 = 147)
    (hD : W (D2 ((t - 3) / 4)) < W (B t)) (hE : W (E t) < W (B t)) : Matched W (B t) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = leaf m := ⟨t / 2048, by unfold leaf; omega⟩
  have ey : (leaf m - 3) / 4 = leafY m := by unfold leaf leafY; omega
  rw [ey] at hD
  exact matched W m hD hE

/-- Any shortcut-invariant `P`: the caller's comparison from the two helpers' comparisons. -/
theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (leaf147 : t % 2048 = 147) (hD : W (D2 ((t - 3) / 4)) < W (B t)) (hE : W (E t) < W (B t))
    (below : TriplingAgreementBelowWith W P (B t)) : P (B t) ↔ P (9 * B t - 1) :=
  (matched_t W t leaf147 hD hE).pay inv below

end CollatzConjecture.Row314Ray40D2Leaf147Matched
