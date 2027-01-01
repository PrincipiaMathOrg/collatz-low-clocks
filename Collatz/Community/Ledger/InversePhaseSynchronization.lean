import Collatz.Community.Ledger.Q5InversePrefix

/-! Synchronization with an arbitrary initial number of known ternary digits.
Generalizes the fixed 81-state residue calculation of WordPhase81Synchronization.
The phase test accepts arbitrary inverse words, independent of the depth used
for counting. No hypothesis on unobserved ternary digits or future descent. -/
namespace CollatzConjecture.InversePhaseSynchronization
open Function ProtectedRunReturnAlgebra Q5InversePrefix
set_option autoImplicit false
set_option maxHeartbeats 3000000

def half (D x : ℕ) : ℕ := (x*((3^D+1)/2)) % 3^D

theorem half_correct (D x : ℕ) : 2*half D x ≡ x [MOD 3^D] := by
  have hodd : Odd ((3:ℕ)^D) := (show Odd (3:ℕ) by decide).pow
  obtain ⟨u,hu⟩ := hodd
  have he : 2*((3^D+1)/2) = (3:ℕ)^D+1 := by omega
  refine ((Nat.mod_modEq _ _).mul_left 2).trans ?_
  rw [show 2*(x*((3^D+1)/2))=x*(2*((3^D+1)/2)) by ring,he]
  simp [Nat.ModEq,Nat.mul_add]

theorem lift_half {D y x a : ℕ} (ha : a ≤ D)
    (he : 2*y ≡ x [MOD 3^a]) : y ≡ half D x [MOD 3^a] := by
  have hc : Nat.Coprime (3^a) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
  exact Nat.ModEq.cancel_left_of_coprime hc
    (he.trans ((half_correct D x).of_dvd (pow_dvd_pow 3 ha)).symm)

/-- Only the forward parity is observed at each clock. -/
def track (n D seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | h+1 => half D (if Even (shortcutStep^[h] n) then track n D seed h
                     else 3*track n D seed h+1)

theorem synchronized (n D seed d h : ℕ) (hseed : n ≡ seed [MOD 3^d])
    (a : ℕ) (ha : a ≤ D) (hk : a ≤ d+odds n h) :
    shortcutStep^[h] n ≡ track n D seed h [MOD 3^a] := by
  induction h generalizing a with
  | zero => exact hseed.of_dvd (pow_dvd_pow 3 (by simpa [odds] using hk))
  | succ h ih =>
    rw [track,iterate_succ_apply']
    apply lift_half ha
    rw [two_mul_step]
    rw [odds] at hk
    by_cases he : Even (shortcutStep^[h] n)
    · simp only [ite_eq_left he] at hk ⊢
      exact ih a ha hk
    · simp only [ite_eq_right he] at hk ⊢
      cases a with
      | zero => simp only [Nat.ModEq,pow_zero,Nat.mod_one]
      | succ a =>
        rw [pow_succ']
        exact ((ih a (by omega) (by omega)).mul_left' 3).add_right 1

/-- A phase computed from the parity prefix and d initial trits suffices. -/
theorem tracked_merger (w : List Bool) (n D seed d h a : ℕ) (hn : 2048 ≤ n)
    (hseed : n ≡ seed [MOD 3^d]) (ha : a ≤ D) (hk : a ≤ d+odds n h)
    (hp : 0 < a) (hm : mul3 w = 3^a) (hr : Fits w (track n D seed h))
    (hb : 2^w.length * 6145^(odds n h) ≤ mul3 w * (2^h * 2048^(odds n h))) :
    MeetsSmaller n := by
  have hx := synchronized n D seed d h hseed a ha hk
  rw [← hm] at hx
  exact phase w n h _ hn (by rw [hm]; exact one_lt_pow₀ (by decide) (by omega))
    hr hx hb

/-- There is no upper bound on the number of odd ancestors. Every ordering
of the odd and even letters is allowed. The smallest odd source in this
sector is dealt with directly, independently of the word. -/
theorem unbounded_sibling (w : List Bool) (n e t : ℕ) (he : e ≤ 5)
    (hm : mul3 w = 3^(budget e+t)) (hl : w.length = budget e+t+e)
    (h : Fits w (8*n+2)) (ho : ¬Even n) (hn : n%9=3) : MeetsSmaller n := by
  by_cases hsmall : n < 19
  · rw [Nat.even_iff] at ho
    have heq : n=3 := by omega
    subst n
    exact via_target 3 1 5 0 (by decide) (by decide) (by decide)
  apply sibling_word w n 19 ho (by omega) _ h
  have hb : (2:ℕ)^(budget e+e)*(8*19+2) ≤ 3^(budget e)*19 := by
    interval_cases e <;> decide
  rw [hm,hl,show budget e+t+e=budget e+e+t by omega,pow_add,pow_add]
  convert Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) t) using 1 <;> ring

#print axioms unbounded_sibling
#print axioms synchronized
#print axioms tracked_merger
end CollatzConjecture.InversePhaseSynchronization
