import Collatz.Ledger.TriplingResonantPhaseThree

namespace CollatzConjecture

open Function

private theorem shortPhaseLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A short phase-three return gives a gap between an integer and three
times that integer plus two, independently of the comparison budget. -/
theorem triplingResonantShortPhase_gap {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d : ℕ} (hd : d = 0 ∨ d = 1) (k : ℕ) :
    let b := 2 ^ d * (3 + 1024 * (1 + 2 * k))
    let x := 122 + 243 * k
    (P b ↔ P (9 * b - 1)) ↔ (P x ↔ P (3 * x + 2)) := by
  let q := 1 + 2 * k
  have hL : shortcutStep^[4] (1 + 216 * q) = 3 * (122 + 243 * k) + 2 := by
    rw [show 1 + 216 * q = 217 + 2 ^ 4 * (27 * k) by dsimp [q]; ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 217 = 368 by decide,
      show shortcutSlope 4 217 = 27 by decide]
    ring
  have hR : shortcutStep^[4] (9 * (1 + 216 * q) - 1) = 122 + 243 * k := by
    rw [show 9 * (1 + 216 * q) - 1 = 1952 + 2 ^ 4 * (243 * k) by dsimp [q]; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 1952 = 122 by decide,
      show shortcutSlope 4 1952 = 1 by decide, one_mul]
  obtain ⟨hl, hr⟩ := triplingResonantPhaseThree_labels hp hd (32 * q)
  obtain ⟨hsl, hsr⟩ := triplingResonantPhaseThree_shorten hp (r := 3) (by decide) 1 (9 * q)
  have hshape : 1 + 9 * (32 * q) = 1 + 2 ^ (2 * 1 + 3) * (9 * q) := by ring
  have ha : 1 + 2 ^ 3 * (3 ^ 1 * (9 * q)) = 1 + 216 * q := by ring
  rw [← hshape, ha] at hsl hsr
  have hlt := hl.trans (hsl.trans (shortPhaseLabel hp hL))
  have hrt := hr.trans (hsr.trans (shortPhaseLabel hp hR))
  have hb : 2 ^ d * (3 + 32 * (32 * q)) = 2 ^ d * (3 + 1024 * (1 + 2 * k)) := by
    dsimp [q]
    ring
  rw [hb] at hlt hrt
  dsimp only
  exact ⟨fun h => hrt.symm.trans (h.symm.trans hlt),
    fun h => hlt.trans (h.symm.trans hrt.symm)⟩

theorem triplingShortPhaseRun {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x g v : ℕ} (hv : 0 < v) (hx : x + 1 = 2 ^ g * v) :
    let y := 3 ^ g * v - 1
    (P x ↔ P (3 * x + 2)) ↔ (P y ↔ P (3 * y + 2)) := by
  dsimp only
  have hx' : x = 2 ^ g * v - 1 := by omega
  have hA : shortcutStep^[g] x = 3 ^ g * v - 1 := by
    rw [hx', adaptive_odd_shift _ _ hv]
  have hB : shortcutStep^[g] (3 * x + 2) = 3 * (3 ^ g * v - 1) + 2 := by
    have hp' : 0 < 3 ^ g * v := by positivity
    rw [show 3 * x + 2 = 2 ^ g * (3 * v) - 1 by
      rw [show 2 ^ g * (3 * v) = 3 * (2 ^ g * v) by ring]; omega,
      adaptive_odd_shift _ _ (by positivity),
      show 3 ^ g * (3 * v) = 3 * (3 ^ g * v) by ring]
    omega
  have hl := shortPhaseLabel hp hA
  have hr := shortPhaseLabel hp hB
  exact ⟨fun h => hl.symm.trans (h.trans hr), fun h => hl.trans (h.trans hr.symm)⟩

/-- Every odd run whose endpoint has one halving gives a free merger. -/
theorem triplingAgreement_of_resonantShortPhaseFree {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d k g v : ℕ} (hd : d = 0 ∨ d = 1)
    (hv : 0 < v) (hx : 123 + 243 * k = 2 ^ g * v) (hmod : (3 ^ g * v) % 4 = 3) :
    let b := 2 ^ d * (3 + 1024 * (1 + 2 * k))
    P b ↔ P (9 * b - 1) := by
  apply (triplingResonantShortPhase_gap hp hd k).mpr
  apply (triplingShortPhaseRun hp hv (x := 122 + 243 * k) (by omega : 122 + 243 * k + 1 = 2 ^ g * v)).mpr
  let y := 3 ^ g * v - 1
  let w := y / 4
  have hy : y = 2 + 4 * w := by have := Nat.mod_add_div (3 ^ g * v) 4; dsimp [y, w]; omega
  have hl : shortcutStep^[2] y = 3 * w + 2 := by
    rw [hy, show 2 + 4 * w = 2 + 2 ^ 2 * w by norm_num, shortcutIterate_add_pow,
      show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    omega
  have hr : shortcutStep^[2] (3 * y + 2) = 3 * w + 2 := by
    rw [show 3 * y + 2 = 2 ^ 2 * (3 * w + 2) by rw [hy]; ring]
    exact shortcutFork_halvings 2 _
  exact (shortPhaseLabel hp hl).trans (shortPhaseLabel hp hr).symm

/-- This short phase-three family has a certified free exit at an arbitrary odd clock. -/
def TriplingResonantShortPhaseCovered (b : ℕ) : Prop :=
  ∃ d k g v : ℕ, (d = 0 ∨ d = 1) ∧ b = 2 ^ d * (3 + 1024 * (1 + 2 * k)) ∧
    0 < v ∧ 123 + 243 * k = 2 ^ g * v ∧ (3 ^ g * v) % 4 = 3

theorem triplingAgreement_of_resonantShortPhaseCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hc : TriplingResonantShortPhaseCovered b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, k, g, v, hd, rfl, hv, hx, hmod⟩ := hc
  exact triplingAgreement_of_resonantShortPhaseFree hp hd hv hx hmod

#print axioms triplingResonantShortPhase_gap
#print axioms triplingAgreement_of_resonantShortPhaseFree
#print axioms triplingAgreement_of_resonantShortPhaseCovered

end CollatzConjecture
