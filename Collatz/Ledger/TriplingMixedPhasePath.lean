import Collatz.Ledger.TriplingShortUpperAdjacentReturn

namespace CollatzConjecture

open Function

/-- The two labels obtained after a positive replay, indexed by one ternary power. -/
def triplingMixedPhaseLabel (u i e : ℕ) : ℕ :=
  if e = 0 then 3 ^ i * u else 2 + 3 ^ (i + 2) * u

private theorem mixedPhaseIterateLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (h : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem mixedPhasePositiveReplay {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k x : ℕ) : P (1 + 4 ^ k * x) ↔ P (1 + 3 ^ k * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h : shortcutStep^[2] (1 + 4 * (4 ^ k * x)) = 1 + 3 * (4 ^ k * x) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow,
        show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    rw [show 4 ^ (k + 1) * x = 4 * (4 ^ k * x) by rw [pow_succ]; ring,
      show 3 ^ (k + 1) * x = 3 ^ k * (3 * x) by rw [pow_succ]; ring]
    rw [show 3 * (4 ^ k * x) = 4 ^ k * (3 * x) by ring] at h
    exact (mixedPhaseIterateLabel hp h).trans (ih (3 * x))

private theorem mixedPhase_fromOne {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {u i k o e : ℕ} (hu : Odd u) (he : e ≤ 1) (hindex : k + o = i + 1) :
    P (1 + 2 ^ (2 * k + e) * (3 ^ o * u)) ↔ P (triplingMixedPhaseLabel u i e) := by
  have hpow : (2 : ℕ) ^ (2 * k + e) = 4 ^ k * 2 ^ e := by
    rw [pow_add, pow_mul]
    rfl
  rw [hpow, mul_assoc]
  have hreplay := mixedPhasePositiveReplay hp k (2 ^ e * (3 ^ o * u))
  refine hreplay.trans ?_
  have hscale : 3 ^ k * (2 ^ e * (3 ^ o * u)) = 2 ^ e * (3 ^ (i + 1) * u) := by
    rw [← hindex, pow_add]
    ring
  rw [hscale]
  have hx : Odd (3 ^ i * u) := ((by decide : Odd (3 : ℕ)).pow).mul hu
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · have hn : shortcutStep^[1] (1 + 3 ^ (i + 1) * u) = shortcutStep (3 ^ i * u) := by
      rw [pow_succ, show 3 ^ i * 3 * u = 3 * (3 ^ i * u) by ring, add_comm 1]
      simp [shortcutStep, Nat.not_even_iff_odd.mpr hx, Nat.even_iff,
        show (3 * (3 ^ i * u) + 1) % 2 = 0 by have := Nat.odd_iff.mp hx; omega]
    simp only [triplingMixedPhaseLabel, ite_true, pow_zero, one_mul]
    exact (mixedPhaseIterateLabel hp hn).trans (hp _).symm
  · have hn : shortcutStep^[1] (1 + 2 ^ 1 * (3 ^ (i + 1) * u)) = 2 + 3 ^ (i + 2) * u := by
      rw [shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide,
        show shortcutSlope 1 1 = 3 by decide, show i + 2 = i + 1 + 1 by omega, pow_succ]
      ring
    simpa [triplingMixedPhaseLabel] using mixedPhaseIterateLabel hp hn

/-- Exact reference clocks and odd counts give a paid bridge between either pair of positive phases. -/
theorem triplingPositive_mixedAnchorBridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b A H m u l r ol or kl kr el er il ir : ℕ}
    (hA : 0 < A) (hu : Odd u) (hel : el ≤ 1) (her : er ≤ 1)
    (hleft : shortcutStep^[l] A = 1) (hright : shortcutStep^[r] (9 * A - 1) = 1)
    (hsl : shortcutSlope l A = 3 ^ ol) (hsr : shortcutSlope r (9 * A - 1) = 3 ^ or)
    (hL : H = l + (2 * kl + el)) (hR : H = r + (2 * kr + er))
    (hil : kl + (ol + m) = il + 1) (hir : kr + (or + (m + 2)) = ir + 1)
    (hc9 : (A + 2 ^ H * (3 ^ m * u)) % 9 = 1)
    (hcost : W (A + 2 ^ H * (3 ^ m * u)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel u il el) ↔ P (triplingMixedPhaseLabel u ir er) := by
  let c := A + 2 ^ H * (3 ^ m * u)
  have hpaid := hbelow c (by dsimp [c]; omega) hc9 hcost
  have hlift : shortcutStep^[l] c = 1 + 2 ^ (2 * kl + el) * (3 ^ (ol + m) * u) := by
    dsimp [c]
    rw [hL, pow_add 2 l, mul_assoc, shortcutIterate_add_pow, hleft, hsl, pow_add 3 ol]
    ring
  have hshape : 9 * c - 1 = (9 * A - 1) + 2 ^ r * (2 ^ (2 * kr + er) * (3 ^ (m + 2) * u)) := by
    dsimp [c]
    rw [hR, pow_add 2 r, pow_add 3 m]
    have heq : 9 * (A + 2 ^ r * 2 ^ (2 * kr + er) * (3 ^ m * u)) =
        9 * A + 2 ^ r * (2 ^ (2 * kr + er) * (3 ^ m * 3 ^ 2 * u)) := by ring
    rw [heq]
    omega
  have hrlift : shortcutStep^[r] (9 * c - 1) = 1 + 2 ^ (2 * kr + er) * (3 ^ (or + (m + 2)) * u) := by
    rw [hshape, shortcutIterate_add_pow, hright, hsr, pow_add 3 or]
    ring
  have hLlabel := (mixedPhaseIterateLabel hp hlift).trans (mixedPhase_fromOne hp hu hel hil)
  have hRlabel := (mixedPhaseIterateLabel hp hrlift).trans (mixedPhase_fromOne hp hu her hir)
  exact hLlabel.symm.trans (hpaid.trans hRlabel)

#print axioms triplingPositive_mixedAnchorBridge

end CollatzConjecture
