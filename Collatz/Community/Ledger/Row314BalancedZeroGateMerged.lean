import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.SingleHeightTowerElimination
import Collatz.Community.Ledger.TriplingRankWall

/-! # Universal `λ`-Balance Equal-Clock Zero-Gate `Merged` Towers on Row 314

Proves that for EVERY positive anchor `b₀ ≥ 1` whose lower arm `b₀` and upper arm `9*b₀ - 1`
reach `1` with balanced shortcut invariant `λ(9*b₀ - 1) = λ(b₀) + 4` (i.e.
`A₁ + 2*o₂ + 4 = A₂ + 2*o₁`), EVERY `b = b₀ + 9 * 2^g * w` (`g ≥ max A₁ A₂`, both parities,
all `w : ℕ`) satisfies `OriginalPaidRayResidual.Merged b` — an **equal-clock zero-gate merger**
that discharges `Row314CommonRank.Paid W h` (clause 1) and `TriplingRankWall.Uniform W (parent h)`
on **EVERY rank `W : ℕ → ℕ` simultaneously**, including `Row314TwoFamilyFootprints.weight L` and
`Row314TwoFamilyIndependentFootprints.weight L` even at minimum Floor fee `1`.

Instantiated via kernel-checked `runFast` on **160 infinite balanced Row 314 anchor towers**:
- **80 companion-five anchor towers** (`comp5BalancedAnchors`, `h₀ ≡ 7 mod 8`, starting at
  `h₀ = 335` mod `2^29` and `h₀ = 7` mod `2^38`, the very first companion-five index), and
- **80 own-height-one anchor towers** (`own1BalancedAnchors`, `h₀` even, starting at
  `h₀ = 178` mod `2^33` and `h₀ = 530` mod `2^36`).
-/

namespace CollatzConjecture.Row314BalancedZeroGateMerged

open Function
open OriginalPaidRayResidual (Merged)
open Row314CommonRank (parent Paid)
open SingleHeightTowerElimination (spin12_even spin12_odd)
open TriplingRankWall (Uniform uniform_of_meets)

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

def fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def runFast : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, 0)
  | k + 1, n =>
      let r := runFast k (fastStep n)
      (r.1, (if n % 2 = 1 then 1 else 0) + r.2)

theorem runFast_spec : ∀ (k a m : ℕ),
    shortcutStep^[k] (a + 2 ^ k * m) = (runFast k a).1 + 3 ^ (runFast k a).2 * m
  | 0, a, m => by simp [runFast]
  | k + 1, a, m => by
      rw [iterate_succ_apply]
      rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
      · have hstep : shortcutStep (2 * q + 2 ^ (k + 1) * m) = q + 2 ^ k * m := by
          rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by rw [pow_succ]; ring,
              step_even (by omega)]
          omega
        have h0 : (2 * q) % 2 = 0 := by omega
        have hf : fastStep (2 * q) = q := by
          simp only [fastStep, h0, ↓reduceIte]; omega
        have h1 : ¬ (2 * q) % 2 = 1 := by omega
        simp only [runFast, hf, h1, ↓reduceIte, Nat.zero_add]
        rw [hstep, runFast_spec k q m]
      · have hstep : shortcutStep (2 * q + 1 + 2 ^ (k + 1) * m) =
            (3 * q + 2) + 2 ^ k * (3 * m) := by
          rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by rw [pow_succ]; ring,
              show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring,
              step_odd (by omega)]
          omega
        have h0 : ¬ (2 * q + 1) % 2 = 0 := by omega
        have hf : fastStep (2 * q + 1) = 3 * q + 2 := by
          simp only [fastStep, h0, ↓reduceIte]; omega
        have h1 : (2 * q + 1) % 2 = 1 := by omega
        simp only [runFast, hf, h1, ↓reduceIte]
        rw [hstep, runFast_spec k (3 * q + 2) (3 * m), pow_add, pow_one]
        ring

/-! ## Section 1: Universal `λ`-Balance Equal-Clock `Merged` Theorem -/

/-- **Universal `λ`-balance equal-clock merger theorem**: for ANY `b₀ ≥ 1` whose arms reach `1`
in `A₁, A₂` steps with odd counts `o₁, o₂` satisfying `A₁ + 2*o₂ + 4 = A₂ + 2*o₁`, EVERY
`b = b₀ + 9 * 2^g * w` (`g ≥ max A₁ A₂`, both parities, ALL `w : ℕ`) merges at exact clock `g`. -/
theorem balanced_merged {b0 A1 A2 o1 o2 g w : ℕ} (hb0 : 1 ≤ b0)
    (h1 : ∀ m, shortcutStep^[A1] (b0 + 2 ^ A1 * m) = 1 + 3 ^ o1 * m)
    (h2 : ∀ m, shortcutStep^[A2] ((9 * b0 - 1) + 2 ^ A2 * m) = 1 + 3 ^ o2 * m)
    (hbal : A1 + 2 * o2 + 4 = A2 + 2 * o1) (hg : max A1 A2 ≤ g) :
    Merged (b0 + 9 * 2 ^ g * w) := by
  have hpar : (g - A1) % 2 = (g - A2) % 2 := by omega
  have hl_A1 : shortcutStep^[A1] (b0 + 9 * 2 ^ g * w) =
      1 + 2 ^ (g - A1) * (3 ^ (o1 + 2) * w) := by
    have hsplit : b0 + 9 * 2 ^ g * w = b0 + 2 ^ A1 * (2 ^ (g - A1) * (9 * w)) := by
      have hpow : 2 ^ A1 * 2 ^ (g - A1) = 2 ^ g := by rw [← pow_add, show A1 + (g - A1) = g by omega]
      calc b0 + 9 * 2 ^ g * w = b0 + 9 * (2 ^ A1 * 2 ^ (g - A1)) * w := by rw [hpow]
        _ = b0 + 2 ^ A1 * (2 ^ (g - A1) * (9 * w)) := by ring
    rw [hsplit, h1, pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
    ring
  have hr_A2 : shortcutStep^[A2] (9 * (b0 + 9 * 2 ^ g * w) - 1) =
      1 + 2 ^ (g - A2) * (3 ^ (o2 + 4) * w) := by
    have hpow : 2 ^ A2 * 2 ^ (g - A2) = 2 ^ g := by rw [← pow_add, show A2 + (g - A2) = g by omega]
    have hmul : 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) = 81 * 2 ^ g * w := by
      calc 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) = (2 ^ A2 * 2 ^ (g - A2)) * (81 * w) := by ring
        _ = 2 ^ g * (81 * w) := by rw [hpow]
        _ = 81 * 2 ^ g * w := by ring
    have hsplit : 9 * (b0 + 9 * 2 ^ g * w) - 1 =
        (9 * b0 - 1) + 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) := by
      rw [hmul, show 81 * 2 ^ g * w = 9 * (9 * 2 ^ g * w) by ring]; omega
    rw [hsplit, h2, pow_add, show (3 : ℕ) ^ 4 = 81 by decide]
    ring
  have hl_end : shortcutStep^[g] (b0 + 9 * 2 ^ g * w) =
      shortcutStep^[g - A1] (1 + 2 ^ (g - A1) * (3 ^ (o1 + 2) * w)) := by
    calc shortcutStep^[g] (b0 + 9 * 2 ^ g * w)
        = shortcutStep^[(g - A1) + A1] (b0 + 9 * 2 ^ g * w) :=
            congrArg (fun n => shortcutStep^[n] _) (by omega)
      _ = shortcutStep^[g - A1] (shortcutStep^[A1] (b0 + 9 * 2 ^ g * w)) :=
            iterate_add_apply shortcutStep (g - A1) A1 _
      _ = shortcutStep^[g - A1] (1 + 2 ^ (g - A1) * (3 ^ (o1 + 2) * w)) := by rw [hl_A1]
  have hr_end : shortcutStep^[g] (9 * (b0 + 9 * 2 ^ g * w) - 1) =
      shortcutStep^[g - A2] (1 + 2 ^ (g - A2) * (3 ^ (o2 + 4) * w)) := by
    calc shortcutStep^[g] (9 * (b0 + 9 * 2 ^ g * w) - 1)
        = shortcutStep^[(g - A2) + A2] (9 * (b0 + 9 * 2 ^ g * w) - 1) :=
            congrArg (fun n => shortcutStep^[n] _) (by omega)
      _ = shortcutStep^[g - A2] (shortcutStep^[A2] (9 * (b0 + 9 * 2 ^ g * w) - 1)) :=
            iterate_add_apply shortcutStep (g - A2) A2 _
      _ = shortcutStep^[g - A2] (1 + 2 ^ (g - A2) * (3 ^ (o2 + 4) * w)) := by rw [hr_A2]
  refine ⟨g, ?_⟩
  rw [hl_end, hr_end]
  by_cases hev : (g - A1) % 2 = 0
  · let q1 := (g - A1) / 2
    let q2 := (g - A2) / 2
    have hq1 : g - A1 = 2 * q1 := by omega
    have hq2 : g - A2 = 2 * q2 := by omega
    have h2_1 : 2 ^ (g - A1) = 4 ^ q1 := by
      rw [hq1, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    have h2_2 : 2 ^ (g - A2) = 4 ^ q2 := by
      rw [hq2, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    rw [h2_1, h2_2, hq1, hq2, spin12_even, spin12_even]
    have hexp : q1 + (o1 + 2) = q2 + (o2 + 4) := by omega
    calc 1 + 3 ^ q1 * (3 ^ (o1 + 2) * w) = 1 + 3 ^ (q1 + (o1 + 2)) * w := by rw [pow_add]; ring
      _ = 1 + 3 ^ (q2 + (o2 + 4)) * w := by rw [hexp]
      _ = 1 + 3 ^ q2 * (3 ^ (o2 + 4) * w) := by rw [pow_add]; ring
  · let q1 := (g - A1) / 2
    let q2 := (g - A2) / 2
    have hq1 : g - A1 = 2 * q1 + 1 := by omega
    have hq2 : g - A2 = 2 * q2 + 1 := by omega
    have h2_1 : 2 ^ (g - A1) = 2 * 4 ^ q1 := by
      rw [hq1, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]; ring
    have h2_2 : 2 ^ (g - A2) = 2 * 4 ^ q2 := by
      rw [hq2, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]; ring
    rw [h2_1, h2_2, hq1, hq2, spin12_odd, spin12_odd]
    have hexp : (q1 + 1) + (o1 + 2) = (q2 + 1) + (o2 + 4) := by omega
    calc 2 + 3 ^ (q1 + 1) * (3 ^ (o1 + 2) * w) = 2 + 3 ^ ((q1 + 1) + (o1 + 2)) * w := by rw [pow_add]; ring
      _ = 2 + 3 ^ ((q2 + 1) + (o2 + 4)) * w := by rw [hexp]
      _ = 2 + 3 ^ (q2 + 1) * (3 ^ (o2 + 4) * w) := by rw [pow_add]; ring

/-! ## Section 2: Row 314 Kernel Checker & 160 Certified Infinite Anchor Towers -/

def AnchorValid (t : ℕ × ℕ × ℕ) : Bool :=
  let h0 := t.1
  let A1 := t.2.1
  let A2 := t.2.2
  let b0 := 82 + 288 * h0
  let r1 := runFast A1 b0
  let r2 := runFast A2 (9 * b0 - 1)
  decide (r1.1 = 1 ∧ r2.1 = 1 ∧ A1 + 2 * r2.2 + 4 = A2 + 2 * r1.2)

theorem balanced_row314_merged {h0 A1 A2 d w : ℕ}
    (ok : AnchorValid (h0, A1, A2) = true) (hd : max A1 A2 ≤ d + 5) :
    Merged (parent (h0 + 2 ^ d * w)) := by
  unfold AnchorValid at ok
  dsimp only at ok
  have hspec := of_decide_eq_true ok
  obtain ⟨he1, he2, hbal⟩ := hspec
  have h1 : ∀ m, shortcutStep^[A1] (parent h0 + 2 ^ A1 * m) =
      1 + 3 ^ (runFast A1 (82 + 288 * h0)).2 * m := fun m => by
    unfold parent
    rw [runFast_spec A1 (82 + 288 * h0) m, he1]
  have h2 : ∀ m, shortcutStep^[A2] ((9 * parent h0 - 1) + 2 ^ A2 * m) =
      1 + 3 ^ (runFast A2 (9 * (82 + 288 * h0) - 1)).2 * m := fun m => by
    unfold parent
    rw [runFast_spec A2 (9 * (82 + 288 * h0) - 1) m, he2]
  have hp : parent (h0 + 2 ^ d * w) = parent h0 + 9 * 2 ^ (d + 5) * w := by
    unfold parent
    rw [pow_add, show (2 : ℕ) ^ 5 = 32 by decide]
    ring
  rw [hp]
  exact balanced_merged (by unfold parent; omega) h1 h2 hbal hd

/-- **Rank-independent Row 314 `Paid` theorem**: every balanced anchor tower discharges
`Row314CommonRank.Paid W (h0 + 2 ^ d * w)` on EVERY rank `W : ℕ → ℕ`, zero gates, even at
minimum Floor fee `1`. -/
theorem balanced_row314_paid (W : ℕ → ℕ) {h0 A1 A2 d w : ℕ}
    (ok : AnchorValid (h0, A1, A2) = true) (hd : max A1 A2 ≤ d + 5) :
    Paid W (h0 + 2 ^ d * w) :=
  Or.inl (balanced_row314_merged ok hd)

theorem balanced_row314_uniform (W : ℕ → ℕ) {h0 A1 A2 d w : ℕ}
    (ok : AnchorValid (h0, A1, A2) = true) (hd : max A1 A2 ≤ d + 5) :
    Uniform W (parent (h0 + 2 ^ d * w)) := by
  obtain ⟨k, hk⟩ := balanced_row314_merged ok hd
  exact uniform_of_meets ⟨k, k, hk⟩

/-- 80 shallowest balanced companion-five anchors (`h₀ ≡ 7 mod 8`, starting at `h₀ = 335`
mod `2^29` and `h₀ = 7` mod `2^38`). -/
def comp5BalancedAnchors : List (ℕ × ℕ × ℕ) := [
  (335, 34, 34), (7, 43, 43), (95, 45, 45), (14111, 46, 46), (10639, 47, 47),
  (11351, 47, 47), (101775, 47, 47), (719, 48, 48), (751, 48, 48), (2255, 48, 48),
  (5023, 49, 49), (37711, 49, 49), (41895, 49, 49), (45159, 49, 49), (136223, 49, 49),
  (927, 50, 50), (959, 50, 50), (8527, 50, 50), (9455, 50, 50), (30095, 50, 50),
  (90591, 50, 50), (207, 51, 51), (247, 51, 51), (54775, 51, 51), (56719, 51, 51),
  (60063, 51, 51), (181623, 51, 51), (415, 52, 52), (1375, 52, 52), (12015, 52, 52),
  (33519, 52, 52), (36591, 52, 52), (37215, 52, 52), (111439, 52, 52), (2671, 53, 53),
  (7519, 53, 53), (7791, 53, 53), (80719, 53, 53), (1975, 54, 54), (17863, 54, 54),
  (144719, 54, 54), (160847, 54, 54), (3967, 55, 55), (9823, 55, 55), (11911, 55, 55),
  (33015, 55, 55), (87119, 55, 55), (107087, 55, 55), (791, 56, 56), (6815, 56, 56),
  (19855, 56, 56), (23823, 56, 56), (58959, 56, 56), (65183, 56, 56), (71751, 56, 56),
  (1615, 57, 57), (5263, 57, 57), (15815, 57, 57), (47503, 57, 57), (115791, 57, 57),
  (124783, 57, 57), (128375, 57, 57), (142223, 57, 57), (983, 58, 58), (3215, 58, 58),
  (8607, 58, 58), (25839, 58, 58), (25935, 58, 58), (26111, 58, 58), (79183, 58, 58),
  (82255, 58, 58), (94815, 58, 58), (94911, 58, 58), (95263, 58, 58), (95671, 58, 58),
  (5791, 59, 59), (6639, 59, 59), (21071, 59, 59), (57823, 59, 59), (190031, 59, 59)
]

/-- 80 shallowest balanced own-height-one anchors (`h₀` even, `Live314`, starting at
`h₀ = 178` mod `2^33` and `h₀ = 530` mod `2^36`). -/
def own1BalancedAnchors : List (ℕ × ℕ × ℕ) := [
  (178, 38, 38), (530, 41, 41), (2364, 48, 48), (1576, 49, 49), (13818, 49, 49),
  (370, 50, 50), (930, 50, 50), (964, 50, 50), (22, 51, 51), (668, 51, 51),
  (19986, 51, 51), (3666, 52, 52), (4018, 52, 52), (12294, 52, 52), (12604, 52, 52),
  (12610, 52, 52), (13396, 52, 52), (2802, 53, 53), (7674, 53, 53), (7714, 53, 53),
  (8930, 53, 53), (658, 54, 54), (1714, 54, 54), (1986, 54, 54), (5426, 54, 54),
  (16284, 54, 54), (17866, 54, 54), (126, 55, 55), (1154, 55, 55), (11206, 55, 55),
  (11852, 55, 55), (32146, 55, 55), (33090, 55, 55), (35698, 55, 55), (35722, 55, 55),
  (724, 56, 56), (738, 56, 56), (2236, 56, 56), (2644, 56, 56), (21426, 56, 56),
  (21830, 56, 56), (23892, 56, 56), (480, 57, 57), (1474, 57, 57), (4478, 57, 57),
  (4890, 57, 57), (4892, 57, 57), (4948, 57, 57), (13874, 57, 57), (14242, 57, 57),
  (14246, 57, 57), (14406, 57, 57), (15890, 57, 57), (43410, 57, 57), (44534, 57, 57),
  (47398, 57, 57), (982, 58, 58), (1170, 58, 58), (1172, 58, 58), (1176, 58, 58),
  (2930, 58, 58), (3518, 58, 58), (9706, 58, 58), (10556, 58, 58), (27418, 58, 58),
  (28536, 58, 58), (28970, 58, 58), (29350, 58, 58), (31760, 58, 58), (31762, 58, 58),
  (31764, 58, 58), (218, 59, 59), (1912, 59, 59), (6406, 59, 59), (17372, 59, 59),
  (17596, 59, 59), (17722, 59, 59), (18196, 59, 59), (19922, 59, 59), (21174, 59, 59)
]

private theorem checked_comp5_anchors :
    comp5BalancedAnchors.all AnchorValid = true := by decide +kernel

private theorem checked_own1_anchors :
    own1BalancedAnchors.all AnchorValid = true := by decide +kernel

theorem comp5_anchor_paid (W : ℕ → ℕ) {h0 A1 A2 d w : ℕ}
    (mem : (h0, A1, A2) ∈ comp5BalancedAnchors) (hd : max A1 A2 ≤ d + 5) :
    Paid W (h0 + 2 ^ d * w) :=
  balanced_row314_paid W (List.all_eq_true.mp checked_comp5_anchors _ mem) hd

theorem own1_anchor_paid (W : ℕ → ℕ) {h0 A1 A2 d w : ℕ}
    (mem : (h0, A1, A2) ∈ own1BalancedAnchors) (hd : max A1 A2 ≤ d + 5) :
    Paid W (h0 + 2 ^ d * w) :=
  balanced_row314_paid W (List.all_eq_true.mp checked_own1_anchors _ mem) hd

/-- Concrete highlight: the shallowest companion-five tower `h = 335 + 2^29 * w` is `Paid W`
on EVERY rank `W : ℕ → ℕ` unconditionally. -/
theorem comp5_tower_335_paid (W : ℕ → ℕ) (w : ℕ) : Paid W (335 + 2 ^ 29 * w) :=
  comp5_anchor_paid W (h0 := 335) (A1 := 34) (A2 := 34) (d := 29) (w := w) (by decide) (by omega)

/-- Concrete highlight: the very first companion-five index tower `h = 7 + 2^38 * w` is
`Paid W` on EVERY rank `W : ℕ → ℕ` unconditionally. -/
theorem comp5_tower_7_paid (W : ℕ → ℕ) (w : ℕ) : Paid W (7 + 2 ^ 38 * w) :=
  comp5_anchor_paid W (h0 := 7) (A1 := 43) (A2 := 43) (d := 38) (w := w) (by decide) (by omega)

/-- Concrete highlight: the shallowest own-height-one tower `h = 178 + 2^33 * w` is
`Paid W` on EVERY rank `W : ℕ → ℕ` unconditionally. -/
theorem own1_tower_178_paid (W : ℕ → ℕ) (w : ℕ) : Paid W (178 + 2 ^ 33 * w) :=
  own1_anchor_paid W (h0 := 178) (A1 := 38) (A2 := 38) (d := 33) (w := w) (by decide) (by omega)

#print axioms balanced_merged
#print axioms balanced_row314_paid
#print axioms balanced_row314_uniform
#print axioms comp5_anchor_paid
#print axioms own1_anchor_paid
#print axioms comp5_tower_335_paid
#print axioms comp5_tower_7_paid
#print axioms own1_tower_178_paid

end CollatzConjecture.Row314BalancedZeroGateMerged
