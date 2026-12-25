import Collatz.Community.Ledger.B09MarkShift

namespace CollatzConjecture.B09SixFailures
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09LeastQ B09MarkShift

def six (c : ℕ) : List ℕ :=
  if c%2=1 then
    let u := (9*c+1)/8
    [c,u,2*c,2*u,3*c,3*u]
  else if c%4=0 then [c,3*c/2,2*c,9*c/4,3*c,9*c/2]
  else [c,3*c/2,2*c,3*c,(27*(c/2)+1)/4,9*c/2]

theorem geometry {c : ℕ} (p : 3<c) (bit : c%2=0 ∨ c%8=7) :
    (six c).length=6 ∧ (six c).Pairwise (· < ·) ∧
    ∀ a ∈ six c, c≤a ∧ 2*a≤9*c := by
  unfold six
  split_ifs <;> simp [List.pairwise_cons] <;> omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem evenEnd {c : ℕ} (f : First P c) (e : c%2=0) :
    Hit P (9*c/2) := by
  have a := size inv f
  have m := (start inv f).1
  have g := shift inv m (b:=3*c/2) (by omega)
  have k := triple inv f g (by omega)
  rw [show 3*(3*c/2)=9*c/2 by omega] at k
  refine ⟨k,?_⟩
  by_cases b : c%4=0
  · exact (B09AfterHop.half inv (by omega : (9*c/2)%2=0)).trans
      (f.2.2.2.1 _ (by omega) (by omega))
  have h := B09QuarterStep.skip (n:=4*c-1) (by
    rw [show 4*c-1+1=4*c by omega,f.1.2.2.2.2.1];decide)
  exact (B09AfterHop.down inv (by omega : (9*c/2)%4=1)).trans
    (f.2.2.2.1 _ (by omega) (by omega))

theorem all {c : ℕ} (f : First P c) : ∀ a ∈ six c, Hit P a := by
  have p := size inv f
  have z := start inv f
  have mk (a : ℕ) (ma : Mark P a) (l : a<4*c-1) : Hit P a :=
    ⟨ma,f.2.2.2.1 _ ma.1 l⟩
  have two := mk _ (B09MarkShift.double inv f z.1 (by omega)) (by omega)
  have three := mk _ (triple inv f z.1 (by omega)) (by omega)
  unfold six
  by_cases e : c%2=1
  · have co := f.1.2.2.2.1
    let u := (9*c+1)/8
    have eq : 8*u=9*c+1 := by unfold u;omega
    have b := divide inv (b:=u) (k:=1) z.1 (by omega)
    have f1 := mk _ b (by omega)
    have f2 := mk _ (B09MarkShift.double inv f b (by omega)) (by omega)
    have f3 := mk _ (triple inv f b (by omega)) (by omega)
    rw [ite_eq_left e]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨z,f1,two,f2,three,f3⟩
  have a := shift inv z.1 (b:=3*c/2) (by omega)
  have aa := mk _ a (by omega)
  have bb := evenEnd inv f (by omega)
  rw [ite_eq_right e]
  split_ifs with h
  · have mid := mk _ (shift inv a (b:=9*c/4) (by omega)) (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨z,aa,two,mid,three,bb⟩
  have exc := B09QuarterStep.skip (n:=4*c-1) (by
    rw [show 4*c-1+1=4*c by omega,f.1.2.2.2.2.1];decide)
  have mid := branch inv (b:=(27*(c/2)+1)/4) f a (by omega) (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨z,aa,two,three,mid,bb⟩

#print axioms geometry
#print axioms evenEnd
#print axioms all
end CollatzConjecture.B09SixFailures
