import Collatz.Community.Ledger.TriplingProfile214Core

/-! # Gate-free cells inside the two 256/81 receiver families of profile (2;1,4)

The two 256/81 leaves of `Profile214WeightedLeaves` send their obligation to the receiver families
`k ≡ 450892 (mod 393216)` and `k ≡ 1892684 (mod 1179648)` of target parents `10 + 144 k` (note n-74883eb3bc).
Both families lie in `k ≡ 57676 (mod 131072)`. On the dyadic cells below (each meets both families) the comparison `Q P (10 + 144 k)` holds with no gate at all: the two starts `5 + 72 k` and
`101 + 1458 k` reach one affine form by shortcut steps, doublings and inverse odd steps only
(`meet_sound`, the word follower of `TriplingTowerForkRoute` with every gate refused). Found by an exact
two-sided search over the dyadic sub-cells of both families; these cells are 1/8192 of each family. -/

namespace CollatzConjecture.Receiver214FreeCells
open Function TriplingAffineRoute
open TriplingProfile214 (Q target_iff)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 16000

/-- Two gate-free words from the two starts of the cell `k = s + M t` to one form give the comparison. -/
theorem meet_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {s M : ℕ} {wl wr : List ℕ}
    (h : (match follow (fun _ => false) (5+72*s,72*M) wl, follow (fun _ => false) (101+1458*s,1458*M) wr with
      | some x, some y => decide (x=y)
      | _, _ => false) = true) (t : ℕ) : Q P (10+144*(s+M*t)) := by
  rw [target_iff inv]
  have noGate : ∀ c : Form, 0<value c t → value c t%9=1 → (fun _ : Form => false) c=true →
      (P (value c t) ↔ P (9*value c t-1)) := by
    intro c _ _ no
    exact absurd no (by simp)
  split at h
  · rename_i x y left right
    have equal : x=y := of_decide_eq_true h
    have lu := walk_label inv noGate _ _ _ left
    have rv := walk_label inv noGate _ _ _ right
    have eqL : value (5+72*s,72*M) t=5+72*(s+M*t) := by
      simp only [value]
      ring
    have eqR : value (101+1458*s,1458*M) t=101+1458*(s+M*t) := by
      simp only [value]
      ring
    rw [eqL] at lu
    rw [eqR,←equal] at rv
    exact lu.trans rv.symm
  · exact absurd h (by simp)

/-- Inside both receiver families: the dyadic cell `k ≡ 505340236 (mod 2147483648)` is paid with no gate. -/
theorem c505340236m2147483648 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(505340236+2147483648*t)) :=
  meet_sound inv (wl := [2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1, 1])
    (wr := [2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 0]) (by decide +kernel) t

/-- Inside both receiver families: the dyadic cell `k ≡ 1042211148 (mod 4294967296)` is paid with no gate. -/
theorem c1042211148m4294967296 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(1042211148+4294967296*t)) :=
  meet_sound inv (wl := [2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1, 2, 1])
    (wr := [2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 0]) (by decide +kernel) t

/-- Inside both receiver families: the dyadic cell `k ≡ 1084154188 (mod 4294967296)` is paid with no gate. -/
theorem c1084154188m4294967296 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(1084154188+4294967296*t)) :=
  meet_sound inv (wl := [2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1])
    (wr := [2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0]) (by decide +kernel) t

end CollatzConjecture.Receiver214FreeCells
