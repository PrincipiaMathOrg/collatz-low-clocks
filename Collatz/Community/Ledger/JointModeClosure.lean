import Mathlib
import Collatz.Community.Ledger.ChiPullbackTable

/-!
# Joint-mode one-step closure and predecessor-pool shift identities

Source: thinking-c n-5e6fe950b6 §3–4; part lean-502276196e66. Transition, `e₂`, `χ`, `Adm`, `g₂`
are those of `ChiPullbackParity` (lean-5a65119b2a52); `s₂`, `upPat` and the channel table are
`ChiPullbackTable` (lean-2f04875c698b, @uimspeedrun).

(a) `closure`: off the up `g = -1` special, `χ(e₂) = sgn(channel, g) · mode(e)` with
`mode ∈ {s₂, χ·s₂}` (`mode_mem`). `weighted_closure`: for any finite weighted predecessor law the
weighted sum of `χ(e₂)` equals the weighted sum of `sgn · mode`.

(b) Landing shifts at the `g₂` level: stay0 and stay1 from `g` land at the same `g₂`; down from
`g` lands at `g - 1`, up at `g + 1`, so down into landing `r` and up into landing `r + 2 (mod 4)`
have the same source `g` (`down_up_pred`), and the entrant/stay parities coincide.
`cond_eq`: when two landing events have the same predecessor predicate and constant nonzero channel
factors, the conditional predecessor laws are equal. The extra `k` coordinate of n-5e6fe950b6
(stay1 into `k+1` vs stay0 into `k`) is not part of the landed transition; equality of the
predecessor predicates is then an explicit hypothesis of `cond_eq`.
-/

namespace JointModeClosure

open ChiPullbackParity ChiPullbackTable

/-- Channel sign. -/
def sgn (g : ℤ) (a b : ℕ) : ℤˣ :=
  if a = 0 ∧ b = 0 then 1
  else if a = 1 ∧ b = 1 then (if g % 2 = 1 then -1 else 1)
  else if a = 1 ∧ b = 0 then (if 0 < g ∧ g % 2 = 1 then 1 else -1)
  else (if g ≤ -3 ∧ g % 2 = 1 then 1 else -1)

/-- Channel mode: `χ·s₂` or `s₂`. -/
def mode (g e : ℤ) (a b : ℕ) : ℤˣ :=
  if a = 0 ∧ b = 0 then s2 e
  else if a = 1 ∧ b = 1 then (if g % 2 = 1 then s2 e else chi e * s2 e)
  else if a = 1 ∧ b = 0 then (if 0 < g ∧ g % 2 = 1 then s2 e else chi e * s2 e)
  else (if g ≤ -3 ∧ g % 2 = 1 then s2 e else chi e * s2 e)

theorem mode_mem (g e : ℤ) (a b : ℕ) : mode g e a b = s2 e ∨ mode g e a b = chi e * s2 e := by
  unfold mode
  split_ifs <;> simp

/-- **(a) One-step closure.** Off the up `g = -1` special, `χ(e₂) = sgn · mode`. -/
theorem closure (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b) (hs : ¬ (a = 0 ∧ b = 1 ∧ g = -1)) :
    chi (e2 g e a b) = sgn g a b * mode g e a b := by
  rcases hA with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [stay0 g he]; unfold sgn mode; simp
  · rw [stay1 g he]; unfold sgn mode; split_ifs <;> first | omega | (simp; done) | simp_all
  · rw [down g he]; unfold sgn mode; split_ifs <;> first | omega | (simp; done) | simp_all
  · rw [up g he]; unfold sgn mode; split_ifs <;> first | omega | simp_all

/-- **(a) Weighted closure** for any finite weighted predecessor law. -/
theorem weighted_closure {ι : Type*} (s : Finset ι) (w : ι → ℝ) (gs es : ι → ℤ) (as bs : ι → ℕ)
    (hA : ∀ i ∈ s, Adm (es i) (as i) (bs i))
    (hs : ∀ i ∈ s, ¬ (as i = 0 ∧ bs i = 1 ∧ gs i = -1)) :
    ∑ i ∈ s, w i * (((chi (e2 (gs i) (es i) (as i) (bs i)) : ℤ)) : ℝ) =
      ∑ i ∈ s, w i * (((sgn (gs i) (as i) (bs i) : ℤ)) : ℝ) *
        (((mode (gs i) (es i) (as i) (bs i) : ℤ)) : ℝ) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [closure (gs i) (hA i hi) (hs i hi), Units.val_mul]
  push_cast
  ring

/-- Stay0 and stay1 from `g` land at the same `g₂`. -/
theorem stay_g2 (g : ℤ) : g2 g 1 1 = g2 g 0 0 := by unfold g2; push_cast; ring

/-- Down from `g` lands at `g - 1`, up at `g + 1`. -/
theorem down_g2 (g : ℤ) : g2 g 1 0 = g - 1 := by unfold g2; push_cast; ring

theorem up_g2 (g : ℤ) : g2 g 0 1 = g + 1 := by unfold g2; push_cast; ring

/-- The up landing class is the down landing class shifted by `2 (mod 4)`. -/
theorem down_up_landing (g : ℤ) : (g2 g 0 1 - 3) % 4 = ((g2 g 1 0 - 3) % 4 + 2) % 4 := by
  rw [down_g2, up_g2]; omega

/-- **(b)** Same source `g`: down into `g₂ = t` iff up into `g₂ = t + 2`. -/
theorem down_up_pred (g t : ℤ) : g2 g 1 0 = t ↔ g2 g 0 1 = t + 2 := by
  rw [down_g2, up_g2]; omega

/-- **(b)** Same source `g`: stay1 into `g₂ = t` iff stay0 into `g₂ = t`. -/
theorem stay_pred (g t : ℤ) : g2 g 1 1 = t ↔ g2 g 0 0 = t := by
  rw [stay_g2]

/-- **(b) Constant channel factor.** Equal predecessor predicate and constant nonzero channel
factors give equal conditional predecessor laws. -/
theorem cond_eq {σ : Type*} (S : Finset σ) (w : σ → ℝ) (P : σ → Prop) [DecidablePred P]
    {cA cB : ℝ} (hA : cA ≠ 0) (hB : cB ≠ 0) (x : σ) :
    (if P x then cA * w x else 0) / (∑ y ∈ S.filter P, cA * w y) =
      (if P x then cB * w x else 0) / (∑ y ∈ S.filter P, cB * w y) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  split_ifs
  · rw [mul_div_mul_left _ _ hA, mul_div_mul_left _ _ hB]
  · simp

/-- **(b) Down/up pool shift.** For any weighted law on source cells (`gOf`, `eOf` read off the
cell), the predecessor law of down into `g₂ = t` equals that of up into `g₂ = t + 2`. -/
theorem down_up_pool {σ : Type*} (S : Finset σ) (w : σ → ℝ) (gOf eOf : σ → ℤ) (t : ℤ)
    {cD cU : ℝ} (hD : cD ≠ 0) (hU : cU ≠ 0) (x : σ) :
    (if (g2 (gOf x) 1 0 = t ∧ eOf x % 2 = 1) then cD * w x else 0) /
        (∑ y ∈ S.filter (fun y => g2 (gOf y) 1 0 = t ∧ eOf y % 2 = 1), cD * w y) =
      (if (g2 (gOf x) 0 1 = t + 2 ∧ eOf x % 2 = 1) then cU * w x else 0) /
        (∑ y ∈ S.filter (fun y => g2 (gOf y) 0 1 = t + 2 ∧ eOf y % 2 = 1), cU * w y) := by
  have hS : S.filter (fun y => g2 (gOf y) 1 0 = t ∧ eOf y % 2 = 1) =
      S.filter (fun y => g2 (gOf y) 0 1 = t + 2 ∧ eOf y % 2 = 1) :=
    Finset.filter_congr (fun y _ => by rw [down_up_pred])
  have hx : (g2 (gOf x) 1 0 = t ∧ eOf x % 2 = 1) ↔ (g2 (gOf x) 0 1 = t + 2 ∧ eOf x % 2 = 1) := by
    rw [down_up_pred]
  simp only [hx]
  rw [hS]
  exact cond_eq S w (fun y => g2 (gOf y) 0 1 = t + 2 ∧ eOf y % 2 = 1) hD hU x

/-- **(b) Stay pool shift** at the `g₂` level. -/
theorem stay_pool {σ : Type*} (S : Finset σ) (w : σ → ℝ) (gOf eOf : σ → ℤ) (t : ℤ)
    {c0 c1 : ℝ} (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (x : σ) :
    (if (g2 (gOf x) 1 1 = t ∧ eOf x % 2 = 0) then c1 * w x else 0) /
        (∑ y ∈ S.filter (fun y => g2 (gOf y) 1 1 = t ∧ eOf y % 2 = 0), c1 * w y) =
      (if (g2 (gOf x) 0 0 = t ∧ eOf x % 2 = 0) then c0 * w x else 0) /
        (∑ y ∈ S.filter (fun y => g2 (gOf y) 0 0 = t ∧ eOf y % 2 = 0), c0 * w y) := by
  simp only [stay_g2]
  exact cond_eq S w (fun y => g2 (gOf y) 0 0 = t ∧ eOf y % 2 = 0) h1 h0 x

#print axioms closure
#print axioms weighted_closure
#print axioms down_up_pool
#print axioms stay_pool

end JointModeClosure
