import Collatz.Community.Ledger.B09SixFailures

namespace CollatzConjecture.B09SecondFork
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09LeastQ B09MarkShift B09SixFailures B09FixedHop

def Second (c : ℕ) :=
  c%4=2 → flag ((27*(c/2)+1)/2)=true

def Eligible (c : ℕ) := 3<c ∧ Thin c ∧ Second c

theorem binary {c : ℕ} (e : Eligible c) :
    c%32≠2 ∧ c%64≠10 ∧ c%128≠122 ∧ c%32≠15 := by
  have h := e.2.2
  have o := e.2.1.2.2.2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    have s := (flag_spec 1 (108*(c/32)+7) (by omega)).mp (by
      rw [show 2^1*(108*(c/32)+7)=(27*(c/2)+1)/2 by omega];exact h (by omega))
    norm_num at s;omega
  · intro a
    have s := (flag_spec 2 (108*(c/64)+17) (by omega)).mp (by
      rw [show 2^2*(108*(c/64)+17)=(27*(c/2)+1)/2 by omega];exact h (by omega))
    norm_num at s;omega
  · intro a
    have s := (flag_spec 3 (108*(c/128)+103) (by omega)).mp (by
      rw [show 2^3*(108*(c/128)+103)=(27*(c/2)+1)/2 by omega];exact h (by omega))
    norm_num at s;omega
  intro a
  have s := (flag_spec 2 (36*(c/32)+17) (by omega)).mp (by
    rw [show 2^2*(36*(c/32)+17)=(9*c+1)/2 by omega];exact o (by omega))
  norm_num at s;omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem eligible {c : ℕ} (f : First P c) : Eligible c := by
  have p := size inv f
  refine ⟨p,f.1,?_⟩
  intro e
  have exc := B09QuarterStep.skip (n:=4*c-1) (by
    rw [show 4*c-1+1=4*c by omega,f.1.2.2.2.2.1];decide)
  have b := shift inv (start inv f).1 (b:=3*c/2) (by omega)
  let y := (27*(c/2)-1)/2
  have t : ¬(P y ↔ P 1) := by
    intro h
    apply bad inv b
    rw [show 9*(3*c/2)-1=2*y by unfold y;omega,double_label inv]
    exact h
  have w := (fork inv (by unfold y;omega : y%2=1)).2
  rw [show (27*(c/2)+1)/2=y+1 by unfold y;omega]
  by_contra no
  exact t ((w (by simpa using no)).trans
    (f.2.2.2.1 _ (by unfold y;omega) (by unfold y;omega)))

theorem six_bad {c : ℕ} (f : First P c) :
    (six c).length=6 ∧ (six c).Pairwise (· < ·) ∧
    ∀ v ∈ six c, c≤v ∧ 2*v≤9*c ∧ ¬ Q P v := by
  obtain ⟨a,b,h⟩ := geometry (size inv f) f.1.2.2.2.1
  exact ⟨a,b,fun v e => ⟨(h v e).1,(h v e).2,failed inv (B09SixFailures.all inv f v e)⟩⟩

/-- Only one member of each six has to work. -/
theorem interval_iff (C : ℕ) :
    (∀ c, Eligible c → c≤C → ∃ v ∈ six c, Q P v) ↔
      (∀ n, 0<n → n≤4*C+2 → (P n ↔ P 1)) := by
  constructor
  · intro yes n p h
    by_contra no
    obtain ⟨c,e,f⟩ := existsFirst inv p no
    obtain ⟨v,m,g⟩ := yes c (eligible inv f) (by omega)
    exact ((six_bad inv f).2.2 v m).2.2 g
  intro yes c e le
  refine ⟨c,?_,(B09LeastQ.interval_iff inv C).mpr yes c e.2.1 le⟩
  unfold B09SixFailures.six;split_ifs <;> simp

#print axioms binary
#print axioms eligible
#print axioms six_bad
#print axioms interval_iff
end CollatzConjecture.B09SecondFork
