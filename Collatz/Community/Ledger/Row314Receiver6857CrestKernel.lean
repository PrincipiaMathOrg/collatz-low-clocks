import Collatz.Community.Ledger.Row314CompFiveVariableClock
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314Receiver6857CrestKernel

private theorem along {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem labels {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a d u : ℕ}
    (up : 0<u) (phase : a+1=2^d*u) :
    (P a ↔ P (3^d*u-1)) ∧ (P (3*a+2) ↔ P (3*(3^d*u-1)+2)) := by
  obtain ⟨l,r⟩ := Row314CompFiveVariableClock.twin d u up
  have eq : 2^d*u-1=a := by omega
  rw [eq] at l r
  have left := along inv d a
  have right := along inv d (3*a+2)
  rw [l] at left
  rw [r] at right
  exact ⟨left,right⟩

theorem trough {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a d u : ℕ}
    (up : 0<u) (phase : a+1=2^d*u) (sign : 3^d*u%4=3) :
    P a ↔ P (3*a+2) := by
  obtain ⟨l,r⟩ := labels inv up phase
  let x := 3^d*u-1
  have residue : x%4=2 := by dsimp [x];omega
  have merged := Row314CompFiveVariableClock.merge residue
  have h := along inv 2 (3*x+2)
  rw [merged] at h
  exact l.trans ((along inv 2 x).trans (h.symm.trans r.symm))

theorem doubled {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a d u : ℕ}
    (up : 0<u) (phase : a+1=2^d*u) (sign : 3^d*u%4=3) :
    P a ↔ P (2*a+1) := by
  have step := inv (2*a+1)
  have e : shortcutStep (2*a+1)=3*a+2 := by simp [shortcutStep,Nat.even_iff] <;> omega
  rw [e] at step
  exact (trough inv up phase sign).trans step.symm

#print axioms doubled

theorem crest {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a d u y : ℕ}
    (up : 0<u) (phase : a+1=2^d*u) (sign : 3^d*u=4*y+1) :
    (P a ↔ P (3*a+2)) ↔ (P y ↔ P (9*y+2)) := by
  obtain ⟨l,r⟩ := labels inv up phase
  rw [show 3^d*u-1=4*y by omega] at l r
  have lo := Row314AffineWordReplay.sound 2 0 4 0 1 (by decide +kernel) y
  have hi := Row314AffineWordReplay.sound 2 2 12 2 9 (by decide +kernel) y
  simp only [Nat.zero_add,Nat.one_mul] at lo
  have ll := along inv 2 (4*y)
  have rr := along inv 2 (2+12*y)
  rw [lo] at ll; rw [hi] at rr
  rw [show 3*(4*y)+2=2+12*y by omega] at r
  rw [Nat.add_comm 2 (9*y)] at rr
  exact ⟨fun q => (l.trans ll).symm.trans (q.trans (r.trans rr)),
    fun q => (l.trans ll).trans (q.trans (r.trans rr).symm)⟩

theorem crest_odd {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (2*k+1) ↔ P (9*(2*k+1)+2)) ↔ (P (3*k+2) ↔ P (9*(3*k+2)-1)) := by
  have l := inv (2*k+1)
  have r := inv (9*(2*k+1)+2)
  have e1 : shortcutStep (2*k+1)=3*k+2 := by simp [shortcutStep,Nat.even_iff] <;> omega
  have e2 : shortcutStep (9*(2*k+1)+2)=9*(3*k+2)-1 := by
    rw [show 9*(2*k+1)+2=2*(9*k+5)+1 by omega]
    simp [shortcutStep,Nat.even_iff] <;> omega
  rw [e1] at l;rw [e2] at r
  exact ⟨fun h => l.symm.trans (h.trans r), fun h => l.trans (h.trans r.symm)⟩

theorem crest_even {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (2*k) ↔ P (9*(2*k)+2)) ↔ (P k ↔ P (9*k+1)) := by
  have l:=inv (2*k)
  have r:=inv (2*(9*k+1))
  simp only [show ∀ z, shortcutStep (2*z)=z by intro z;simp [shortcutStep,Nat.even_iff]] at l r
  rw [show 9*(2*k)+2=2*(9*k+1) by omega]
  exact ⟨fun h => l.symm.trans (h.trans r), fun h => l.trans (h.trans r.symm)⟩

#print axioms trough
#print axioms crest
#print axioms crest_odd
#print axioms crest_even
end CollatzConjecture.Row314Receiver6857CrestKernel
