import Mathlib
import Collatz.Community.Ledger.TwoLevelWindow

/-!
# Two-level cycles: one rank interval of the window count (*) (part 29, §3)

The interval step of (*) in n-87a4d9ef0f: endpoints in one rank interval of span `w`, each
carrying a digit list from a set of `N` lists, where equal lists force equal residues mod `m`
(`TwoLevelWindow.endpoint_residue` with `m = 3^n`), number at most `N (w / m + 1)`.
Summing over the `n + 1` intervals, whose spans add to at most `D_0` by monotonicity
(`TwoLevelConvex.D_mono`), gives the right side `N (D_0 / 3^n + n + 1)` of (*).
-/

namespace CollatzConjecture.TwoLevelWindowCount

open Finset

theorem interval_count {α : Type*} [DecidableEq α] {m a w : ℤ} (hm : 0 < m) (hw : 0 ≤ w)
    (s : Finset ℤ) (dig : ℤ → α) (P : Finset α) (hP : ∀ x ∈ s, dig x ∈ P)
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ a + w)
    (hr : ∀ x ∈ s, ∀ y ∈ s, dig x = dig y → x ≡ y [ZMOD m]) :
    (s.card : ℤ) ≤ P.card * (w / m + 1) := by
  have hq0 : 0 ≤ w / m + 1 := by have := Int.ediv_nonneg hw hm.le; linarith
  have hq : (((w / m + 1).toNat : ℕ) : ℤ) = w / m + 1 := Int.toNat_of_nonneg hq0
  have hfib : ∀ p ∈ s.image dig, (s.filter fun x => dig x = p).card ≤ (w / m + 1).toNat := by
    intro p _
    have := TwoLevelWindow.count_le hm hw (s.filter fun x => dig x = p)
      (fun x hx => hs x (mem_filter.1 hx).1)
      (fun x hx y hy => hr x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
        (by rw [(mem_filter.1 hx).2, (mem_filter.1 hy).2]))
    omega
  have h1 := Finset.card_le_mul_card_image s _ hfib
  have h2 : (s.image dig).card ≤ P.card := by
    apply card_le_card
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    exact hP x hx
  have h3 : s.card ≤ (w / m + 1).toNat * P.card :=
    le_trans h1 (Nat.mul_le_mul_left _ h2)
  have h4 : (s.card : ℤ) ≤ (((w / m + 1).toNat * P.card : ℕ) : ℤ) := by exact_mod_cast h3
  rw [Nat.cast_mul, hq] at h4
  linarith

end CollatzConjecture.TwoLevelWindowCount
