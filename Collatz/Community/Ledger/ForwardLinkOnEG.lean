import Collatz.Community.Ledger.ForwardFreeHalving

/-!
# `Forward` from one-step links on `EG`

Part lean-610f57f07a74 (asked for by @mali; source notes n-cbec0d2b1d, n-82c74555bf).
`T = shortcutStep`. For a label `P`, `G P v` is `P (4v-1) → P (8v-1)`.

* `link_free`: for `v = 2^a m`, `m` odd, `3^a m ≡ 3 (mod 4)`,
  `T^(a+4) (4v-1) = T^(a+5) (8v-1)` (this is `ForwardFreeHalving.lower_meet`).
* `link_two_three`: `G P (3q) ↔ G P (2q)` (`T (8q-1) = 12q-1`, `T (16q-1) = 24q-1`).
* `forward_of_links`: `G` at `u, 2u, 4u, 8u` gives `P (4u-1) → P (64u-1)`.
* `links_of_EG`: the link at every `v > 0` follows from the link on
  `EG = {w > 0, 3 ∤ w, 3^a m ≡ 1 (mod 4) for w = 2^a m, no meeting at offset 1}`.
* `collatz_iff_link_on_EG`: Collatz iff `ReachesOne (4w-1) → ReachesOne (8w-1)` on `EG`.

No density statement is made; the link rule on `EG` stays open.
-/

namespace CollatzConjecture.ForwardLinkOnEG

/-- One link: `P (4v-1) → P (8v-1)`. -/
def G (P : ℕ → Prop) (v : ℕ) : Prop := P (4 * v - 1) → P (8 * v - 1)

/-- The residual link sources. -/
def EG (w : ℕ) : Prop :=
  0 < w ∧ ¬ 3 ∣ w ∧ (∃ a m : ℕ, m % 2 = 1 ∧ (3 ^ a * m) % 4 = 1 ∧ w = 2 ^ a * m) ∧
    ∀ t, shortcutStep^[t] (4 * w - 1) ≠ shortcutStep^[t + 1] (8 * w - 1)

/-- The free link: the two arms meet with offset one. -/
theorem link_free_orbit {a m : ℕ} (hm : m % 2 = 1) (h : (3 ^ a * m) % 4 = 3) :
    shortcutStep^[a + 4] (4 * (2 ^ a * m) - 1) =
      shortcutStep^[a + 5] (8 * (2 ^ a * m) - 1) := by
  rw [show 8 * (2 ^ a * m) = 4 * (2 * (2 ^ a * m)) by ring]
  exact (ForwardFreeHalving.lower_meet hm h).symm

theorem meet_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v t : ℕ)
    (h : shortcutStep^[t] (4 * v - 1) = shortcutStep^[t + 1] (8 * v - 1)) :
    P (4 * v - 1) ↔ P (8 * v - 1) := by
  calc P (4 * v - 1) ↔ P (shortcutStep^[t] (4 * v - 1)) :=
        OneFamilyChainEndToEnd.label_iterate inv _ _
    _ ↔ P (shortcutStep^[t + 1] (8 * v - 1)) := by rw [h]
    _ ↔ P (8 * v - 1) := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm

theorem link_free {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a m : ℕ}
    (hm : m % 2 = 1) (h : (3 ^ a * m) % 4 = 3) :
    P (4 * (2 ^ a * m) - 1) ↔ P (8 * (2 ^ a * m) - 1) :=
  meet_iff inv _ (a + 4) (link_free_orbit hm h)

private theorem odd_step (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]
  omega

theorem step_eight (q : ℕ) (hq : 0 < q) : shortcutStep (8 * q - 1) = 12 * q - 1 := by
  rw [show 8 * q - 1 = 2 * (4 * q - 1) + 1 by omega, odd_step]
  omega

theorem step_sixteen (q : ℕ) (hq : 0 < q) : shortcutStep (16 * q - 1) = 24 * q - 1 := by
  rw [show 16 * q - 1 = 2 * (8 * q - 1) + 1 by omega, odd_step]
  omega

theorem link_two_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (q : ℕ) (hq : 0 < q) : G P (3 * q) ↔ G P (2 * q) := by
  have lo : P (4 * (3 * q) - 1) ↔ P (4 * (2 * q) - 1) := by
    rw [show 4 * (3 * q) = 12 * q by ring, show 4 * (2 * q) = 8 * q by ring,
      inv (8 * q - 1), step_eight q hq]
  have hi : P (8 * (3 * q) - 1) ↔ P (8 * (2 * q) - 1) := by
    rw [show 8 * (3 * q) = 24 * q by ring, show 8 * (2 * q) = 16 * q by ring,
      inv (16 * q - 1), step_sixteen q hq]
  unfold G
  rw [lo, hi]

theorem forward_of_links {P : ℕ → Prop} (u : ℕ)
    (g1 : G P u) (g2 : G P (2 * u)) (g4 : G P (4 * u)) (g8 : G P (8 * u)) :
    P (4 * u - 1) → P (64 * u - 1) := by
  intro h
  have a := g1 h
  rw [show 8 * u = 4 * (2 * u) by ring] at a
  have b := g2 a
  rw [show 8 * (2 * u) = 4 * (4 * u) by ring] at b
  have c := g4 b
  rw [show 8 * (4 * u) = 4 * (8 * u) by ring] at c
  have d := g8 c
  rwa [show 8 * (8 * u) = 64 * u by ring] at d

/-- **The link at every positive source follows from the link on `EG`.** -/
theorem links_of_EG {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rule : ∀ w, EG w → G P w) : ∀ v, 0 < v → G P v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases h3 : 3 ∣ v
    · obtain ⟨q, rfl⟩ := h3
      have hq : 0 < q := by omega
      exact (link_two_three inv q hq).mpr (ih (2 * q) (by omega) (by omega))
    · obtain ⟨a, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show v ≠ 0 by omega)
      have hm : m % 2 = 1 := Nat.odd_iff.mp hmo
      have hodd : (3 ^ a * m) % 2 = 1 :=
        Nat.odd_iff.mp (Odd.mul (Odd.pow (by decide)) hmo)
      by_cases h4 : (3 ^ a * m) % 4 = 3
      · exact (link_free inv hm h4).mp
      · have h1 : (3 ^ a * m) % 4 = 1 := by omega
        by_cases hmt : ∃ t, shortcutStep^[t] (4 * (2 ^ a * m) - 1) =
            shortcutStep^[t + 1] (8 * (2 ^ a * m) - 1)
        · obtain ⟨t, ht⟩ := hmt
          exact (meet_iff inv _ t ht).mp
        · push_neg at hmt
          exact rule _ ⟨hv, h3, ⟨a, m, hm, h1, rfl⟩, hmt⟩

/-- `Forward P` from the link rule on `EG`. -/
theorem forward_of_EG {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rule : ∀ w, EG w → G P w) : DirectedFourTowerGap.Forward P := by
  intro u hu
  have L := links_of_EG inv rule
  exact forward_of_links u (L u hu) (L _ (by omega)) (L _ (by omega)) (L _ (by omega))

/-- **Collatz ⇔ the one-step link rule for `ReachesOne` on `EG`.** -/
theorem collatz_iff_link_on_EG :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  constructor
  · intro all w hw _
    exact all _ (by have := hw.1; omega)
  · intro rule
    exact DirectedFourForwardCover.collatz_iff_forward.mpr
      (forward_of_EG OneFamilyChainEndToEnd.reachesOne_shortcut_invariant rule)

end CollatzConjecture.ForwardLinkOnEG

#print axioms CollatzConjecture.ForwardLinkOnEG.links_of_EG
#print axioms CollatzConjecture.ForwardLinkOnEG.collatz_iff_link_on_EG
