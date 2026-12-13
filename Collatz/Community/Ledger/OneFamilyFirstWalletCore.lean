import Collatz.Community.Ledger.OneFamilySourceDescentBypass

/-! # First-wallet descent test: core definitions (part lean-7af371bcb47d)

* `descends`: a bounded search for an iterate `0 < x < n` with `x` even or `x ≢ 0 (mod 3)`.
  `raw_descent` turns a positive search into `OneFamilySourceDescentBypass.RawDescent`.
* `rayOk`: a request ray is harmless below `196609`. Either its parents start above the bound, or it
  has stride `≥ 144` and every occurrence with `t < 1366` below the bound descends within 170 steps.
* `chunkOk i`: every ray decoded from chunk `i` of `TriplingMersenneSupport.chunks` is `rayOk`.

The slice modules `OneFamilyFirstWalletSlice0..4` check `chunkOk` on all 295 chunks.
`OneFamilyFirstWalletDescent` assembles `small_omitted`. -/

namespace CollatzConjecture.OneFamilyFirstWalletDescent
open TriplingOneFamilySparseRequests (RequestRay source parent)
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

/-- A bounded search for a positive `Keep`-type iterate strictly below `n`. -/
def descends (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, x => decide (0 < x ∧ x < n ∧ (x % 2 = 0 ∨ x % 3 ≠ 0)) || descends n f (shortcutStep x)

theorem descends_sound (n : ℕ) : ∀ f x, descends n f x = true →
    ∃ i, 0 < shortcutStep^[i] x ∧ shortcutStep^[i] x < n ∧
      (shortcutStep^[i] x % 2 = 0 ∨ shortcutStep^[i] x % 3 ≠ 0)
  | 0, x, h => by simp [descends] at h
  | f+1, x, h => by
    simp only [descends, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := descends_sound n f _ h
      exact ⟨i+1, by rwa [Function.iterate_succ_apply]⟩

theorem raw_descent {n f : ℕ} (h : descends n f n = true) :
    OneFamilySourceDescentBypass.RawDescent n := by
  obtain ⟨i, pos, lt, keep⟩ := descends_sound n f n h
  exact ⟨shortcutStep^[i] n, i, 0, pos, lt, keep.elim Or.inl (fun k => Or.inr (Or.inl k)), rfl⟩

/-- A ray is harmless below `196609`. -/
def rayOk (q : RequestRay) : Bool :=
  decide (196609 ≤ q.parentBase) ||
    (decide (144 ≤ q.parentStride) &&
      (List.range 1366).all (fun t =>
        decide (196609 ≤ parent q t) || descends (source q t) 170 (source q t)))

theorem rayOk_sound {q : RequestRay} (ok : rayOk q = true) {t : ℕ}
    (small : parent q t < 196609) : OneFamilySourceDescentBypass.RawDescent (source q t) := by
  have hp : parent q t = q.parentBase + q.parentStride * t := rfl
  simp only [rayOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok
  rcases ok with big | ⟨wide, each⟩
  · omega
  · have tl : t < 1366 := by
      have : 144 * t ≤ q.parentStride * t := Nat.mul_le_mul_right t wide
      omega
    rcases each t tl with h | h
    · omega
    · exact raw_descent h

/-- Every ray decoded from chunk `i` is harmless. -/
def chunkOk (i : ℕ) : Bool :=
  match TriplingMersenneSupport.chunks[i]? with
  | some c => (readRows c.1 c.2.1 (unpack c.2.2)).all rayOk
  | none => true

theorem chunkOk_rows {i : ℕ} {c : ℕ × ℕ × String} (h : TriplingMersenneSupport.chunks[i]? = some c)
    (ok : chunkOk i = true) : (readRows c.1 c.2.1 (unpack c.2.2)).all rayOk = true := by
  unfold chunkOk at ok
  rw [h] at ok
  exact ok

#print axioms rayOk_sound
end CollatzConjecture.OneFamilyFirstWalletDescent
