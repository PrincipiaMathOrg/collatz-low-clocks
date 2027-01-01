import Collatz.Community.Ledger.Row314ShieldOriginalLookup
namespace CollatzConjecture.Row314ShieldPeriodRules
open ThreeHeightSixGateCertificates (Form value)

def PeriodicAbove (A : ℕ → Prop) (cut p : ℕ) := ∀ n, cut≤n → (A n ↔ A (n+p))

theorem iterate {A : ℕ→Prop} {cut p} (law : PeriodicAbove A cut p) (n k : ℕ) (large : cut≤n) :
    A n ↔ A (n+p*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (law _ (by omega))

def Image (A : ℕ→Prop) (f g : Form) (n : ℕ) : Prop :=
  ∃ t,n=value g t ∧ A (value f t)

theorem image {A : ℕ→Prop} {sourceCut sourceP destCut destP : ℕ}
    (periodic : PeriodicAbove A sourceCut sourceP) (f g : Form) (d q : ℕ)
    (positive : 0<g.slope) (first : g.constant≤destCut) (lift : g.slope*d=destP)
    (cycle : f.slope*d=sourceP*q)
    (large : ∀ t,destCut≤value g t → sourceCut≤value f t) :
    PeriodicAbove (Image A f g) destCut destP := by
  intro n hn
  have step (a : Form) (t : ℕ) : value a (t+d)=value a t+a.slope*d := by
    simp only [value,Nat.mul_add,Nat.add_assoc]
  constructor
  · rintro ⟨t,rfl,h⟩
    refine ⟨t+d,by rw [step,lift],?_⟩
    rw [step,cycle]
    exact (iterate periodic _ q (large t hn)).mp h
  · rintro ⟨t,eq,h⟩
    have dt : d≤t := by
      by_contra! bad
      have ht := Nat.mul_lt_mul_of_pos_left bad positive
      change n+destP=g.constant+g.slope*t at eq
      omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le dt
    have jt : t=j+d := by omega
    rw [jt,step,lift] at eq
    have hjn : n=value g j := by omega
    refine ⟨j,hjn,?_⟩
    rw [jt,step,cycle] at h
    exact (iterate periodic _ q (large j (hjn ▸ hn))).mpr h

/-- A division and remainder test suffices to certify all four transfer bounds. -/
def Valid (sourceCut sourceP destCut destP : ℕ) (f g : Form) : Prop :=
  0<g.slope ∧ 0<sourceP ∧ g.constant≤destCut ∧ destP%g.slope=0 ∧
    (f.slope*(destP/g.slope))%sourceP=0 ∧
    sourceCut≤value f ((destCut-g.constant)/g.slope)

theorem image_of_valid {A : ℕ→Prop} {a p b q : ℕ} (periodic : PeriodicAbove A a p)
    (f g : Form) (ok : Valid a p b q f g) : PeriodicAbove (Image A f g) b q := by
  obtain ⟨pos,pp,start,step,cycle,cut⟩ := ok
  refine image periodic f g (q/g.slope) ((f.slope*(q/g.slope))/p) pos start ?_ ?_ ?_
  · have h := Nat.mod_add_div q g.slope
    omega
  · have h := Nat.mod_add_div (f.slope*(q/g.slope)) p
    omega
  · intro t h
    change b≤g.constant+g.slope*t at h
    have hle : b-g.constant≤g.slope*t := by omega
    have ht : (b-g.constant)/g.slope ≤ (g.slope*t)/g.slope := Nat.div_le_div_right hle
    rw [Nat.mul_div_cancel_left _ pos] at ht
    exact cut.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

#print axioms image_of_valid
end CollatzConjecture.Row314ShieldPeriodRules
