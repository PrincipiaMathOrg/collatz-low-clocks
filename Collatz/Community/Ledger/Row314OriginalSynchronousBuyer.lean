import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314OriginalSynchronousBuyer
open Row314AffineWordReplay (run sound)

abbrev buyer (j : ℕ) := 82+576*j
abbrev x (j : ℕ) := 107+729*j
abbrev y (j : ℕ) := 935+6561*j

theorem heads (j : ℕ) : shortcutStep^[6] (buyer j)=x j ∧
    shortcutStep^[6] (9*buyer j-1)=y j := by
  constructor
  · exact sound 6 _ _ _ _ (by decide +kernel) j
  · have eqn : 9*buyer j-1=737+5184*j := by unfold buyer;omega
    rw [eqn]
    exact sound 6 _ _ _ _ (by decide +kernel) j

theorem head_relation (j : ℕ) : y j + 28 = 9*x j := by unfold x y;omega

def check (r w h : ℕ) : Bool :=
  match run h (x r) (729 * 2^w),
        run h (y r) (6561 * 2^w) with
  | some a, some b => decide (a=b)
  | _, _ => false

private theorem along {P : ℕ→Prop} (inv : ∀n,P n ↔ P (shortcutStep n))
    (h n : ℕ) : P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

theorem original (r w h : ℕ) (cert : check r w h=true) (k : ℕ) {P : ℕ→Prop}
    (inv : ∀n,P n ↔ P (shortcutStep n)) : ThreeLowPairRank.Q P (buyer (r+2^w*k)) := by
  unfold check at cert
  split at cert
  next a b ha hb =>
    have eqn := of_decide_eq_true cert
    subst b
    obtain ⟨z,s⟩ := a
    have l := sound _ _ _ _ _ ha k
    have u := sound _ _ _ _ _ hb k
    have hx : x (r+2^w*k) = x r + (729*2^w)*k := by unfold x;ring
    have hy : y (r+2^w*k) = y r + (6561*2^w)*k := by unfold y;ring
    rw [←hx] at l
    rw [←hy] at u
    have port := heads (r+2^w*k)
    have left := along inv 6 (buyer (r+2^w*k))
    have right := along inv 6 (9*buyer (r+2^w*k)-1)
    rw [port.1] at left
    rw [port.2] at right
    have l' := along inv h (x (r+2^w*k))
    have u' := along inv h (y (r+2^w*k))
    rw [l] at l'
    rw [u] at u'
    exact left.trans (l'.trans (u'.symm.trans right.symm))
  next => contradiction

theorem three_phases (k : ℕ) {P : ℕ→Prop} (inv : ∀n,P n ↔ P (shortcutStep n)) :
    ThreeLowPairRank.Q P (buyer (35+1024*k)) ∧
    ThreeLowPairRank.Q P (buyer (89+1024*k)) ∧
    ThreeLowPairRank.Q P (buyer (291+2048*k)) :=
  ⟨original 35 10 10 (by decide +kernel) k inv,
   original 89 10 10 (by decide +kernel) k inv,original 291 11 11 (by decide +kernel) k inv⟩

#print axioms heads
#print axioms original
#print axioms three_phases
end CollatzConjecture.Row314OriginalSynchronousBuyer
