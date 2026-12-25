import Collatz.Community.Ledger.RayMinusOneWindow

/-!
# A necessary last exit from a fixed component on a forced odd stream

Part lean-22961c04836f.  This lifts `RayMinusOneWindow.criterion` from one pair of ports to an
arbitrary cut on a fixed binary address.

Ports `i : ι` carry synchronous labels `P i t` along one stream of bits
(`P i (t+1) = step (bits t) (P i t)`).  A connection may use helper swaps `Swap i j` and
equal-label transitions `P i d = P j d`, each at any depth `d` (`Move`).  Let `R` be a set of
ports with `start ∈ R`, `goal ∉ R`, closed under the helper swaps.

* `no_join_of_separated` : if no port of `R` ever has the same label as a port outside `R`,
  no sequence of moves connects `start` to `goal`;
* `no_join_of_tests` : the same conclusion when every pair (`i ∈ R`, `j ∉ R`) is separated
  either by a separately proven no-contact statement, or because `i` has odd argument forever
  on this stream and the `RayMinusOneWindow` slope/intercept/`Hit` test fails for `(i, j)`.
  By `RayMinusOneWindow.criterion` that test is exact, so a connection forces a last exit:
  some pair across the cut passes its window test or has a contact.
* `last_exit` : contrapositive form.

No period or termination hypothesis is made on the outside ports.  The specialization to the
singleton `X` on the 1069 stock with helper 158 removed is not part of this file.
-/

namespace CollatzConjecture.LastExitComponent
open RayLabelDescent RayMinusOneWindow Relation

variable {ι : Type*}

/-- One move: a helper swap, or an equal-label transition at some depth. -/
def Move (P : ι → ℕ → Label) (Swap : ι → ι → Prop) (i j : ι) : Prop :=
  Swap i j ∨ ∃ d, P i d = P j d

/-- The window test of `RayMinusOneWindow.criterion` for the pair `(i, j)`. -/
def WindowHit (P : ι → ℕ → Label) (i j : ι) : Prop :=
  ∃ e n d : ℕ, (P j 0).2 = 3^e * (P i 0).2 ∧ (P j 0).1 + n = 3^e * ((P i 0).1 + 1) ∧
    Hit n e d

variable {P : ι → ℕ → Label} {Swap : ι → ι → Prop}

/-- Every port reachable from a port of `R` stays in `R`. -/
theorem reach_mem (R : Set ι) (closed : ∀ i j, Swap i j → i ∈ R → j ∈ R)
    (sep : ∀ i ∈ R, ∀ j ∉ R, ∀ d, P i d ≠ P j d) {start j : ι} (hstart : start ∈ R)
    (h : ReflTransGen (Move P Swap) start j) : j ∈ R := by
  induction h with
  | refl => exact hstart
  | @tail b c _ hbc ih =>
    rcases hbc with hs | ⟨d, hd⟩
    · exact closed b c hs ih
    · by_contra hc
      exact sep b ih c hc d hd

theorem no_join_of_separated (R : Set ι) (closed : ∀ i j, Swap i j → i ∈ R → j ∈ R)
    (sep : ∀ i ∈ R, ∀ j ∉ R, ∀ d, P i d ≠ P j d) {start goal : ι} (hstart : start ∈ R)
    (hgoal : goal ∉ R) : ¬ ReflTransGen (Move P Swap) start goal :=
  fun h => hgoal (reach_mem R closed sep hstart h)

/-- On an odd-forever port, contact with any other port is exactly its window test. -/
theorem contact_iff_window {bits : ℕ → Bool}
    (stream : ∀ i t, P i (t+1) = step (bits t) (P i t)) {i j : ι}
    (odd : ∀ t, arg (bits t) (P i t) % 2 = 1) :
    (∃ d, P i d = P j d) ↔ WindowHit P i j :=
  criterion (p := P i) (q := P j) (bits := bits) (stream i) (stream j) odd

theorem no_join_of_tests {bits : ℕ → Bool}
    (stream : ∀ i t, P i (t+1) = step (bits t) (P i t))
    (R : Set ι) (closed : ∀ i j, Swap i j → i ∈ R → j ∈ R)
    (tests : ∀ i ∈ R, ∀ j ∉ R,
      (∀ d, P i d ≠ P j d) ∨
      ((∀ t, arg (bits t) (P i t) % 2 = 1) ∧ ¬ WindowHit P i j))
    {start goal : ι} (hstart : start ∈ R) (hgoal : goal ∉ R) :
    ¬ ReflTransGen (Move P Swap) start goal := by
  refine no_join_of_separated R closed ?_ hstart hgoal
  intro i hi j hj d hd
  rcases tests i hi j hj with h | ⟨odd, hw⟩
  · exact h d hd
  · exact hw ((contact_iff_window stream odd).1 ⟨d, hd⟩)

/-- Last exit: if `start` reaches `goal`, some pair across the cut fails its separation
certificate, i.e. has a contact, or (when its inside port is odd forever) passes its window
test. -/
theorem last_exit {bits : ℕ → Bool}
    (stream : ∀ i t, P i (t+1) = step (bits t) (P i t))
    (R : Set ι) (closed : ∀ i j, Swap i j → i ∈ R → j ∈ R)
    {start goal : ι} (hstart : start ∈ R) (hgoal : goal ∉ R)
    (h : ReflTransGen (Move P Swap) start goal) :
    ∃ i ∈ R, ∃ j ∉ R, (∃ d, P i d = P j d) ∧
      ((∀ t, arg (bits t) (P i t) % 2 = 1) → WindowHit P i j) := by
  have hx : ∃ i ∈ R, ∃ j ∉ R, ∃ d, P i d = P j d := by
    by_contra hne
    push_neg at hne
    exact no_join_of_separated R closed (fun i hi j hj d => hne i hi j hj d) hstart hgoal h
  obtain ⟨i, hi, j, hj, hc⟩ := hx
  exact ⟨i, hi, j, hj, hc, fun odd => (contact_iff_window stream odd).1 hc⟩

end CollatzConjecture.LastExitComponent
