import Mathlib
import Collatz.Community.Ledger.FirstTieParity
import Collatz.Community.Ledger.TowerMeetingTie

/-!
# Tower-scale meetings are binomially rare

This combines `TowerMeetingTie.exists_tie_of_meeting` (a synchronized meeting at tower scale
forces a first tie) with `FirstTieParity.tie_count` (the first-tie injection), as asked in
n-d07d756e16 and lean-6f5101681368 / lean-17fa81c2cbce.

`meeting_count`: take `d > 0` and `n ≥ (J+2) 2^J`. Let `𝒱` be a finite set of starts, pairwise
incongruent mod `2^J`, each with `s` odd steps among its first `J`. Suppose each `V ∈ 𝒱` has a
donor partner `U > 0` with `3^d U ≤ V` and `3^d (U+1) ≡ V+1 (mod 2^J)` (for example
`V + 1 = 3^d (U+1)`) that meets it synchronously, `T^i V = T^i U ≥ n` with `i ≤ J`. Then
`|𝒱| ≤ Nat.choose J (s + d)`.
-/

namespace CollatzConjecture.TowerMeetingCount

open Finset CollatzConjecture.FirstTieTriangularInjection CollatzConjecture.FirstTieParity

theorem oddCount_eq_sum (k n : ℕ) :
    shortcutOddCount k n = ∑ j ∈ range k, shortcutStep^[j] n % 2 := by
  have h := eq_shortcutOddCount_of_rec'
    (c := fun k n => ∑ j ∈ range k, shortcutStep^[j] n % 2)
    (fun n => by simp)
    (fun k n => by
      show ∑ j ∈ range (k + 1), shortcutStep^[j] n % 2
        = n % 2 + ∑ j ∈ range k, shortcutStep^[j] (shortcutStep n) % 2
      rw [sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
      ring)
  exact (congrFun (congrFun h k) n).symm

/-- **Tower-scale meetings are binomially rare.** -/
theorem meeting_count (J d s n : ℕ) (hd : 0 < d) (hn : (J + 2) * 2 ^ J ≤ n) (𝒱 : Finset ℕ)
    (hinj : Set.InjOn (fun V => V % 2 ^ J) 𝒱)
    (h : ∀ V ∈ 𝒱, shortcutOddCount J V = s ∧ ∃ U, 0 < U ∧ 3 ^ d * U ≤ V ∧
      3 ^ d * (U + 1) ≡ V + 1 [MOD 2 ^ J] ∧ ∃ i ≤ J,
        shortcutStep^[i] V = shortcutStep^[i] U ∧ n ≤ shortcutStep^[i] U) :
    𝒱.card ≤ Nat.choose J (s + d) := by
  have hinj' : Set.InjOn (enc J) 𝒱 := fun a ha b hb hab =>
    hinj ha hb ((enc_eq_iff J a b).1 hab)
  rw [← card_image_of_injOn hinj']
  apply tying_card_le_choose (pair J d)
  intro A hA
  obtain ⟨V, hV, rfl⟩ := mem_image.1 hA
  obtain ⟨hs, U, hU0, hVU, hU, i, hi, hmeet, hend⟩ := h V hV
  obtain ⟨l, hl, htie⟩ :=
    TowerMeetingTie.exists_tie_of_meeting hU0 hd hVU hi hmeet hend hn
  refine ⟨?_, l, le_trans hl hi, ?_⟩
  · have e : pref (enc J V) J = enc J V := by ext k; simp [pref]
    rw [← e, ← wt, wt_enc, min_self, ← oddCount_eq_sum, hs]
  · show d + wt (enc J V) l = wt ((pair J d).toFun (enc J V)) l
    rw [toFun_enc hU, wt_enc, wt_enc, min_eq_left (le_trans hl hi), ← oddCount_eq_sum,
      ← oddCount_eq_sum]
    exact htie

end CollatzConjecture.TowerMeetingCount
