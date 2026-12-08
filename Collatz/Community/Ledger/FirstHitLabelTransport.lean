import Mathlib

/-!
# Exact first-hit labels before the hit
These finite statements supply the deterministic part of the stopped-label
argument. No metric, circle estimate or invariant-basin hypothesis is used.
-/

namespace CollatzConjecture.FirstHitLabelTransport

attribute [local instance] Classical.propDecidable

def FirstHit {X : Type*} (f : X → X) (P : X → Prop) (x : X) (r : ℕ) : Prop :=
  P (f^[r] x) ∧ ∀ j < r, ¬P (f^[j] x)

noncomputable def hitTime {X : Type*} (f : X → X) (P : X → Prop) (x : X) : ℕ :=
  if h : ∃ r, P (f^[r] x) then Nat.find h else 0

noncomputable def hitLabel {X L : Type*} (f : X → X) (P : X → Prop)
    (c : X → L) (x : X) : L :=
  c (f^[hitTime f P x] x)

variable {X Y L : Type*} {f : X → X} {P : X → Prop} {x : X}

theorem firstHit_zero_iff : FirstHit f P x 0 ↔ P x := by
  simp [FirstHit]

theorem firstHit_unique {r s : ℕ} (hr : FirstHit f P x r)
    (hs : FirstHit f P x s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact False.elim (hs.2 r h hr.1)
  · exact h
  · exact False.elim (hr.2 s h hs.1)

theorem firstHit_hitTime (h : ∃ r, P (f^[r] x)) :
    FirstHit f P x (hitTime f P x) := by
  rw [hitTime, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩

theorem hitTime_eq {r : ℕ} (hr : FirstHit f P x r) : hitTime f P x = r :=
  firstHit_unique (firstHit_hitTime ⟨r, hr.1⟩) hr

theorem hitLabel_eq {r : ℕ} (c : X → L) (hr : FirstHit f P x r) :
    hitLabel f P c x = c (f^[r] x) := by
  rw [hitLabel, hitTime_eq hr]

theorem iterate_after (f : X → X) (x : X) {a r : ℕ} (ha : a ≤ r) :
    f^[r-a] (f^[a] x) = f^[r] x := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha]

theorem firstHit_shift {r a : ℕ} (hr : FirstHit f P x r) (ha : a ≤ r) :
    FirstHit f P (f^[a] x) (r-a) := by
  constructor
  · rw [iterate_after f x ha]
    exact hr.1
  · intro j hj h
    apply hr.2 (j+a) (by omega)
    simpa only [Function.iterate_add_apply] using h

theorem hitTime_shift {r a : ℕ} (hr : FirstHit f P x r) (ha : a ≤ r) :
    hitTime f P (f^[a] x) = r-a :=
  hitTime_eq (firstHit_shift hr ha)

theorem hitEndpoint_shift {r a : ℕ} (hr : FirstHit f P x r) (ha : a ≤ r) :
    f^[hitTime f P (f^[a] x)] (f^[a] x) = f^[hitTime f P x] x := by
  rw [hitTime_shift hr ha, hitTime_eq hr, iterate_after f x ha]

theorem hitLabel_shift {r a : ℕ} (c : X → L)
    (hr : FirstHit f P x r) (ha : a ≤ r) :
    hitLabel f P c (f^[a] x) = hitLabel f P c x :=
  congrArg c (hitEndpoint_shift hr ha)

/-- A stopping clock may depend arbitrarily on its starting state. -/
theorem stopped_label (c : X → L) (σ : X → ℕ) {r K : ℕ}
    (hr : FirstHit f P x r) (hσ : σ x ≤ K) (hK : K ≤ r) :
    hitLabel f P c (f^[σ x] x) = hitLabel f P c x :=
  hitLabel_shift c hr (hσ.trans hK)

theorem firstHit_of_tests {g : Y → Y} {Q : Y → Prop} {y : Y} {r : ℕ}
    (hr : FirstHit f P x r)
    (htests : ∀ j ≤ r, P (f^[j] x) ↔ Q (g^[j] y)) :
    FirstHit g Q y r := by
  constructor
  · exact (htests r le_rfl).mp hr.1
  · intro j hj hy
    exact hr.2 j hj ((htests j hj.le).mpr hy)

theorem hitTime_of_tests {g : Y → Y} {Q : Y → Prop} {y : Y} {r : ℕ}
    (hr : FirstHit f P x r)
    (htests : ∀ j ≤ r, P (f^[j] x) ↔ Q (g^[j] y)) :
    hitTime f P x = hitTime g Q y := by
  rw [hitTime_eq hr, hitTime_eq (firstHit_of_tests hr htests)]

theorem hitLabel_of_tests {g : Y → Y} {Q : Y → Prop} {y : Y} {r : ℕ}
    (c : X → L) (d : Y → L) (hr : FirstHit f P x r)
    (htests : ∀ j ≤ r, P (f^[j] x) ↔ Q (g^[j] y))
    (hcell : c (f^[r] x) = d (g^[r] y)) :
    hitLabel f P c x = hitLabel g Q d y := by
  rw [hitLabel_eq c hr, hitLabel_eq d (firstHit_of_tests hr htests)]
  exact hcell

/-- After the first hit, a different first-hit label can be encountered. -/
theorem post_hit_label_can_change :
    hitLabel Nat.succ (fun n => n = 1 ∨ n = 3) id 0 ≠
      hitLabel Nat.succ (fun n => n = 1 ∨ n = 3) id (Nat.succ^[2] 0) := by
  have h0 : FirstHit Nat.succ (fun n => n = 1 ∨ n = 3) 0 1 := by
    constructor
    · norm_num
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      norm_num
  have h2 : FirstHit Nat.succ (fun n => n = 1 ∨ n = 3) 2 1 := by
    constructor
    · norm_num
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      norm_num
  change hitLabel Nat.succ (fun n => n = 1 ∨ n = 3) id 0 ≠
    hitLabel Nat.succ (fun n => n = 1 ∨ n = 3) id 2
  rw [hitLabel_eq id h0, hitLabel_eq id h2]
  norm_num

#print axioms firstHit_unique
#print axioms hitTime_shift
#print axioms hitLabel_shift
#print axioms stopped_label
#print axioms hitLabel_of_tests
#print axioms post_hit_label_can_change

end CollatzConjecture.FirstHitLabelTransport
