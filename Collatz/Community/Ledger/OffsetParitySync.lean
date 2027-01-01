import Collatz.Community.Ledger.ShortcutBasics

/-!
# Offset parity of asynchronous mergers

Parts lean-5c2d0e67d539 and lean-ece0c27b4050 (tcejvan19, from n-dbf0dbdf82 and n-81d9e46464:
"Merged iff async offset even", checked for `h < 20000` on the row-314 arms).

An asynchronous merger of `a` and `b` is `T^[i] a = T^[j] b` (meeting point `z`). An equal-clock
merger is `∃ t, T^[t] a = T^[t] b`; for `b = 9 B - 1` this is literally
`OriginalPaidRayResidual.Merged B`.

* `merged_iff_shift`: with `j ≤ i`, the pair merges at a common clock iff the orbit of `z`
  satisfies `T^[n + (i - j)] z = T^[n] z` for some `n`. This holds with no Collatz input.
* `shift_iff_even`: if the orbit of `z` reaches `1`, that happens iff `i - j` is even, because
  `1 → 2 → 1` has period 2.
* `merged_iff_parity`: if the orbit of the meeting point reaches `1`, then the equal-clock merger
  exists iff `i ≡ j [MOD 2]` (the "offset parity" equivalence).
* `sync_of_even`: an even offset gives an explicit common clock `max i j + k` (terminal sync).
* `merged_iff_times_to_one`: if `T^[σ] a = 1` and `T^[τ] b = 1`, then the pair merges at a common
  clock iff `σ ≡ τ [MOD 2]`.
* `merged_nine_iff_parity`: the same for the row-314 arms `B`, `9 B - 1`.
* With the official `ReachesOne` and `ShortcutMeets` of `ShortcutBasics`:
  `merged_iff_offset_even`, `offset_parity_invariant` (every meeting of a pair has the same offset
  parity) and `merged_iff_exists_even_meeting`.

The hypothesis that the orbit reaches `1` is explicit. Without it, `merged_iff_shift` still says
an equal-clock merger needs the common orbit to be eventually periodic with period dividing the
offset.
-/

namespace CollatzConjecture.OffsetParitySync

/-- With `j ≤ i`, the pair merges at a common clock iff the orbit of the meeting point returns
to itself after a shift by `i - j`. -/
theorem merged_iff_shift {a b i j : ℕ} (h : shortcutStep^[i] a = shortcutStep^[j] b)
    (hji : j ≤ i) :
    (∃ t, shortcutStep^[t] a = shortcutStep^[t] b) ↔
      ∃ n, shortcutStep^[n + (i - j)] (shortcutStep^[i] a) =
        shortcutStep^[n] (shortcutStep^[i] a) := by
  have hb : ∀ n, shortcutStep^[n + i] b = shortcutStep^[n + (i - j)] (shortcutStep^[i] a) := by
    intro n
    rw [show n + i = (n + (i - j)) + j by omega, Function.iterate_add_apply, h]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h2 : shortcutStep^[t + i] a = shortcutStep^[t + i] b := by
      rw [Nat.add_comm t i, Function.iterate_add_apply, Function.iterate_add_apply, ht]
    rw [Function.iterate_add_apply, hb] at h2
    exact h2.symm
  · rintro ⟨n, hn⟩
    refine ⟨n + i, ?_⟩
    rw [Function.iterate_add_apply, hb, hn]

/-- If the orbit of `z` reaches `1`, a shift-return `T^[n + d] z = T^[n] z` exists iff `d` is
even. -/
theorem shift_iff_even {z k d : ℕ} (hk : shortcutStep^[k] z = 1) :
    (∃ n, shortcutStep^[n + d] z = shortcutStep^[n] z) ↔ d % 2 = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have e1 : shortcutStep^[n + d + k] z = shortcutStep^[n + d] 1 := by
      rw [Function.iterate_add_apply, hk]
    have e2 : shortcutStep^[n + k] z = shortcutStep^[n] 1 := by
      rw [Function.iterate_add_apply, hk]
    have e3 : shortcutStep^[n + d + k] z = shortcutStep^[n + k] z := by
      rw [show n + d + k = k + (n + d) by ring, show n + k = k + n by ring,
        Function.iterate_add_apply shortcutStep k (n + d) z,
        Function.iterate_add_apply shortcutStep k n z, hn]
    rw [e1, e2, shortcutIterate_one, shortcutIterate_one] at e3
    split_ifs at e3 <;> omega
  · intro hd
    refine ⟨k, ?_⟩
    rw [add_comm, Function.iterate_add_apply, hk, show d = 2 * (d / 2) by omega,
      shortcutIterate_two_mul_one]

/-- Offset parity equivalence (lean-5c2d0e67d539). If `T^[i] a = T^[j] b` and the orbit of
the meeting point reaches `1`, then `a` and `b` merge at a common clock iff `i ≡ j [MOD 2]`. -/
theorem merged_iff_parity {a b i j k : ℕ} (h : shortcutStep^[i] a = shortcutStep^[j] b)
    (hk : shortcutStep^[k] (shortcutStep^[i] a) = 1) :
    (∃ t, shortcutStep^[t] a = shortcutStep^[t] b) ↔ i % 2 = j % 2 := by
  rcases le_total j i with hji | hij
  · rw [merged_iff_shift h hji, shift_iff_even hk]
    omega
  · have hk' : shortcutStep^[k] (shortcutStep^[j] b) = 1 := by rw [← h]; exact hk
    have e : (∃ t, shortcutStep^[t] a = shortcutStep^[t] b) ↔
        ∃ t, shortcutStep^[t] b = shortcutStep^[t] a :=
      ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
    rw [e, merged_iff_shift h.symm hij, shift_iff_even hk']
    omega

/-- Terminal sync (lean-ece0c27b4050): an even offset gives an explicit common clock. -/
theorem sync_of_even {a b i j k : ℕ} (h : shortcutStep^[i] a = shortcutStep^[j] b)
    (hk : shortcutStep^[k] (shortcutStep^[i] a) = 1) (hpar : i % 2 = j % 2) :
    shortcutStep^[max i j + k] a = shortcutStep^[max i j + k] b := by
  have ha : shortcutStep^[max i j + k] a = shortcutStep^[max i j - i] 1 := by
    rw [show max i j + k = (max i j - i) + (k + i) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, hk]
  have hk' : shortcutStep^[k] (shortcutStep^[j] b) = 1 := by rw [← h]; exact hk
  have hb : shortcutStep^[max i j + k] b = shortcutStep^[max i j - j] 1 := by
    rw [show max i j + k = (max i j - j) + (k + j) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, hk']
  rw [ha, hb, shortcutIterate_one, shortcutIterate_one]
  have : (max i j - i) % 2 = (max i j - j) % 2 := by omega
  rw [this]

/-- Merger at a common clock iff the times to reach `1` have the same parity (any times, not
only the first). -/
theorem merged_iff_times_to_one {a b σ τ : ℕ} (ha : shortcutStep^[σ] a = 1)
    (hb : shortcutStep^[τ] b = 1) :
    (∃ t, shortcutStep^[t] a = shortcutStep^[t] b) ↔ σ % 2 = τ % 2 :=
  merged_iff_parity (k := 0) (ha.trans hb.symm) ha

/-- The row-314 arms: the left side is `OriginalPaidRayResidual.Merged B` by definition. -/
theorem merged_nine_iff_parity {B i j k : ℕ}
    (h : shortcutStep^[i] B = shortcutStep^[j] (9 * B - 1))
    (hk : shortcutStep^[k] (shortcutStep^[i] B) = 1) :
    (∃ t, shortcutStep^[t] B = shortcutStep^[t] (9 * B - 1)) ↔ i % 2 = j % 2 :=
  merged_iff_parity h hk

/-- If `a` reaches `1`, so does every point of its orbit, in the shortcut form needed above. -/
theorem iterate_reaches_one {a i : ℕ} (ha : ReachesOne a) :
    ∃ k, shortcutStep^[k] (shortcutStep^[i] a) = 1 := by
  obtain ⟨k0, hk0⟩ := (reachesOne_iff_shortcut a).mp ha
  refine ⟨k0 + i % 2, ?_⟩
  rw [← Function.iterate_add_apply, show k0 + i % 2 + i = (i + i % 2) + k0 by omega,
    Function.iterate_add_apply, hk0, shortcutIterate_one]
  split_ifs with hh <;> omega

/-- With the official `ReachesOne`: for a meeting `T^[i] a = T^[j] b`, the pair merges at a
common clock iff the offset `i - j` is even. -/
theorem merged_iff_offset_even {a b i j : ℕ} (ha : ReachesOne a)
    (h : shortcutStep^[i] a = shortcutStep^[j] b) :
    (∃ t, shortcutStep^[t] a = shortcutStep^[t] b) ↔ i % 2 = j % 2 := by
  obtain ⟨k, hk⟩ := iterate_reaches_one (i := i) ha
  exact merged_iff_parity h hk

/-- The offset parity of a meeting does not depend on the meeting chosen. -/
theorem offset_parity_invariant {a b i j i' j' : ℕ} (ha : ReachesOne a)
    (h : shortcutStep^[i] a = shortcutStep^[j] b) (h' : shortcutStep^[i'] a = shortcutStep^[j'] b) :
    i % 2 = j % 2 ↔ i' % 2 = j' % 2 := by
  rw [← merged_iff_offset_even ha h, merged_iff_offset_even ha h']

/-- Two starts that reach `1` always meet (`shortcutMeets_of_reachesOne`); they merge at a common
clock iff some (equivalently every) meeting has even offset. -/
theorem merged_iff_exists_even_meeting {a b : ℕ} (ha : ReachesOne a) :
    (∃ t, shortcutStep^[t] a = shortcutStep^[t] b) ↔
      ∃ i j, shortcutStep^[i] a = shortcutStep^[j] b ∧ i % 2 = j % 2 := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, t, ht, rfl⟩
  · rintro ⟨i, j, h, hp⟩
    exact (merged_iff_offset_even ha h).2 hp

#print axioms CollatzConjecture.OffsetParitySync.merged_iff_shift
#print axioms CollatzConjecture.OffsetParitySync.shift_iff_even
#print axioms CollatzConjecture.OffsetParitySync.merged_iff_parity
#print axioms CollatzConjecture.OffsetParitySync.sync_of_even
#print axioms CollatzConjecture.OffsetParitySync.merged_iff_times_to_one
#print axioms CollatzConjecture.OffsetParitySync.merged_nine_iff_parity
#print axioms CollatzConjecture.OffsetParitySync.merged_iff_offset_even
#print axioms CollatzConjecture.OffsetParitySync.offset_parity_invariant
#print axioms CollatzConjecture.OffsetParitySync.merged_iff_exists_even_meeting

end CollatzConjecture.OffsetParitySync
