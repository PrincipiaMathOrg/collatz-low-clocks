import Collatz.Community.Ledger.PairedLandingTraceBarrier

/-! Pooled literal-intersection certificates at horizon h on the shell (B/2,B]
certify only pairs with the SAME first landing in [1,L] whenever L*2^h ≤ B.
The landed HitsFive barrier is the instance L=5. Part think-038a03913fe8. -/
namespace CollatzConjecture.PooledTraceLowerLanding
open Function PairedLandingTraceBarrier
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- the orbit of v enters [1,L] for the first time at clock k -/
def FirstBelow (L v k : ℕ) : Prop :=
  shortcutStep^[k] v ≤ L ∧ ∀ i < k, L < shortcutStep^[i] v

/-- the colour "the first landing of v in [1,L] is a" -/
def LandsAt (L a v : ℕ) : Prop := ∃ k, FirstBelow L v k ∧ shortcutStep^[k] v = a

theorem firstBelow_unique {L v k k' : ℕ} (h : FirstBelow L v k) (h' : FirstBelow L v k') :
    k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := h'.2 k hlt
    have h2 := h.1
    omega
  · have h1 := h.2 k' hlt
    have h2 := h'.1
    omega

theorem landsAt_step (L a v : ℕ) (hv : L < v) :
    LandsAt L a v ↔ LandsAt L a (shortcutStep v) := by
  constructor
  · rintro ⟨k, ⟨hk, hfirst⟩, ha⟩
    cases k with
    | zero =>
        simp only [iterate_zero, id] at hk
        omega
    | succ k =>
        refine ⟨k, ⟨?_, ?_⟩, ?_⟩
        · simpa only [iterate_succ_apply] using hk
        · intro i hi
          have := hfirst (i+1) (by omega)
          simpa only [iterate_succ_apply] using this
        · simpa only [iterate_succ_apply] using ha
  · rintro ⟨k, ⟨hk, hfirst⟩, ha⟩
    refine ⟨k+1, ⟨?_, ?_⟩, ?_⟩
    · simpa only [iterate_succ_apply] using hk
    · intro i hi
      cases i with
      | zero => simpa using hv
      | succ i =>
          have := hfirst i (by omega)
          simpa only [iterate_succ_apply] using this
    · simpa only [iterate_succ_apply] using ha

theorem trace_tail_gt (B h L v r : ℕ) (hbudget : L*2^h ≤ B)
    (hv : Shell B v) (hr : r < h) : L < shortcutStep^[r] v := by
  by_contra hn
  have hle : shortcutStep^[r] v ≤ L := by omega
  have hd := dyadic_lower v r
  have hmul := Nat.mul_le_mul_left (2^r) hle
  have hfirst : 2*v ≤ L*2^(r+1) := by rw [pow_succ]; nlinarith only [hd, hmul]
  have hp : (2:ℕ)^(r+1) ≤ 2^h := pow_le_pow_right' (by decide) (by omega)
  have hsecond := Nat.mul_le_mul_left L hp
  have hvs := hv.1
  omega

theorem trace_landsAt (B h L a v : ℕ) (hbudget : L*2^h ≤ B) (hv : Shell B v) :
    ∀ r ≤ h, LandsAt L a (shortcutStep^[r] v) ↔ LandsAt L a v := by
  intro r
  induction r with
  | zero => intro _; exact Iff.rfl
  | succ r ih =>
      intro hr
      have hgt : L < shortcutStep^[r] v := trace_tail_gt B h L v r hbudget hv (by omega)
      have hs := (landsAt_step L a (shortcutStep^[r] v) hgt).symm
      have hs' : LandsAt L a (shortcutStep^[r+1] v) ↔ LandsAt L a (shortcutStep^[r] v) := by
        simpa only [iterate_succ_apply'] using hs
      exact hs'.trans (ih (by omega))

theorem trace_meets_landsAt (B h L a v w : ℕ) (hbudget : L*2^h ≤ B)
    (hv : Shell B v) (hw : Shell B w) (hmeet : TraceMeets h v w) :
    LandsAt L a v ↔ LandsAt L a w := by
  obtain ⟨p, hp, q, hq, heq⟩ := hmeet
  have hcv := trace_landsAt B h L a v hbudget hv p hp
  have hcw := trace_landsAt B h L a w hbudget hw q hq
  rw [heq] at hcv
  exact hcv.symm.trans hcw

theorem pooled_landsAt (B h L a v w : ℕ) (hbudget : L*2^h ≤ B)
    (hpath : Relation.ReflTransGen (TraceLink B h) v w) : LandsAt L a v ↔ LandsAt L a w := by
  induction hpath with
  | refl => exact Iff.rfl
  | @tail b c hab hbc ih =>
      exact ih.trans (trace_meets_landsAt B h L a b c hbudget hbc.1 hbc.2.1 hbc.2.2)

/-- Main statement: two shell vertices in one pooled component at horizon h have the
same first landing in [1,L] whenever L*2^h ≤ B. Free clocks, arbitrary chain length. -/
theorem pooled_first_landing_eq (B h L v w k k' : ℕ) (hbudget : L*2^h ≤ B)
    (hpath : Relation.ReflTransGen (TraceLink B h) v w)
    (hk : FirstBelow L v k) (hk' : FirstBelow L w k') :
    shortcutStep^[k] v = shortcutStep^[k'] w := by
  have hc := (pooled_landsAt B h L (shortcutStep^[k] v) v w hbudget hpath).mp ⟨k, hk, rfl⟩
  obtain ⟨k'', hk'', heq⟩ := hc
  have hkk := firstBelow_unique hk' hk''
  subst hkk
  exact heq.symm

#print axioms pooled_first_landing_eq
end CollatzConjecture.PooledTraceLowerLanding
