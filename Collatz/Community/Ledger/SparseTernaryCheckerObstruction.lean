import Collatz.Community.Ledger.SparseTernaryDepthObstruction
import Collatz.Community.Ledger.OneFamilyTernaryGateReturn

namespace CollatzConjecture.TernaryCheckerProjection

open TernaryAffineIsolation
open OneFamilyTernaryGateReturn

private theorem joinWalk {B : Nat} {x y z : Option Form}
    (xy : Walk B x y) (yz : Walk B y z) : Walk B x z := by
  induction xy with
  | refl => exact yz
  | cons step _ ih => exact Walk.cons step (ih yz)

private theorem reverseWalk {B : Nat} {x y : Option Form}
    (xy : Walk B x y) : Walk B y x := by
  induction xy with
  | refl => exact Walk.refl _
  | cons move _ ih =>
    exact joinWalk ih (Walk.cons move.symm (Walk.refl _))

private theorem oneEdge {B : Nat} {x y : Option Form}
    (xy : Edge B x y) : Walk B x y :=
  Walk.cons (Or.inl xy) (Walk.refl _)

private theorem accepted {p : Prop} [Decidable p] {z y : Form}
    (h : (if p then some z else none) = some y) : p ∧ z = y := by
  split at h
  next hp => exact ⟨hp, Option.some.inj h⟩
  next _ => cases h

private theorem stepF_edge (B : Nat) {x y : Form} (h : stepF x = some y) :
    Edge B (some x) (some y) := by
  have norm : stepF x = (if x.2 % 2 = 0 then some (advance x) else none) := by
    obtain ⟨a,b⟩ := x
    by_cases hs : b % 2 = 0 <;> by_cases ha : a % 2 = 0 <;>
      simp [stepF, advance, shortcut, hs, ha]
  rw [norm] at h
  obtain ⟨even,eqn⟩ := accepted h
  rw [← eqn]
  exact Edge.move _ even

private theorem steps_to_walk (B n : Nat) {x y : Form} (h : walk n x = some y) :
    Walk B (some x) (some y) := by
  induction n generalizing x with
  | zero =>
    have eqn : x = y := Option.some.inj h
    rw [eqn]
    exact Walk.refl _
  | succ n ih =>
    cases hstep : stepF x with
    | none => simp [walk, hstep] at h
    | some z =>
      have rest : walk n z = some y := by simpa [walk, hstep] using h
      exact Walk.cons (Or.inl (stepF_edge B hstep)) (ih rest)

private theorem gate_edge (k j : Nat × Nat) (cheaper : j.1 < k.1) :
    Edge (10+144*k.1) (some (gateLo j)) (some (gateHi j)) := by
  have eqn : gateHi j = (9*(gateLo j).1-1,9*(gateLo j).2) := by
    apply Prod.ext <;> simp only [gateLo, gateHi] <;> omega
  rw [eqn]
  apply Edge.gate
  · simp only [gateLo]
    omega
  · simp only [gateLo]
    omega

private theorem paid_edge (k x : Nat × Nat) (paid : isPaid k x) :
    Edge (10+144*k.1) (some x) none :=
  Edge.label _ paid.1 paid.2.1

private theorem move_to_walk (k : Nat × Nat) (m : Move) {x y : Form}
    (h : stepM k x m = some y) : Walk (10+144*k.1) (some x) (some y) := by
  cases m with
  | fwd n z =>
    obtain ⟨valid, rfl⟩ := accepted (p := walk n x = some z) (z := z) h
    exact steps_to_walk _ _ valid
  | back n z =>
    obtain ⟨valid, rfl⟩ := accepted (p := walk n z = some x) (z := z) h
    exact reverseWalk (steps_to_walk _ _ valid)
  | down j =>
    obtain ⟨⟨rfl, price, _⟩, rfl⟩ := accepted
      (p := x = gateHi j ∧ j.1 < k.1 ∧ j.2 ≤ k.2) (z := gateLo j) h
    exact reverseWalk (oneEdge (gate_edge k j price))
  | up j =>
    obtain ⟨⟨rfl, price, _⟩, rfl⟩ := accepted
      (p := x = gateLo j ∧ j.1 < k.1 ∧ j.2 ≤ k.2) (z := gateHi j) h
    exact oneEdge (gate_edge k j price)
  | paid z =>
    obtain ⟨⟨left,right⟩, rfl⟩ := accepted (p := isPaid k x ∧ isPaid k z) (z := z) h
    exact Walk.cons (Or.inl (paid_edge k x left))
      (Walk.cons (Or.inr (paid_edge k z right)) (Walk.refl _))

/-- Every accepted checker run yields a path in the relaxed, base-priced graph. -/
theorem run_to_walk (k : Nat × Nat) (ms : List Move) {x y : Form}
    (h : OneFamilyTernaryGateReturn.run k ms x = some y) :
    Walk (10+144*k.1) (some x) (some y) := by
  induction ms generalizing x with
  | nil =>
    have eqn : x = y := Option.some.inj h
    rw [eqn]
    exact Walk.refl _
  | cons m ms ih =>
    cases hm : stepM k x m with
    | none => simp [OneFamilyTernaryGateReturn.run, hm] at h
    | some z =>
      have rest : OneFamilyTernaryGateReturn.run k ms z = some y := by
        simpa [OneFamilyTernaryGateReturn.run, hm] using h
      exact joinWalk (move_to_walk k m hm) (ih rest)

#print axioms run_to_walk
end CollatzConjecture.TernaryCheckerProjection

namespace CollatzConjecture.TernaryCheckerProjection

/-- The existing executable accepts a finite move list on the entire canonical ball. -/
def certified (d k : Nat) : Prop :=
  let i := (k % 3^d, 3^d)
  ∃ ms, OneFamilyTernaryGateReturn.run i ms (OneFamilyTernaryGateReturn.gateLo i) =
    some (OneFamilyTernaryGateReturn.gateHi i)

theorem certified_has_walk (d k : Nat) (hc : certified d k) :
    TernaryAffineIsolation.hasWalk d k := by
  let i := (k % 3^d, 3^d)
  obtain ⟨ms,hs⟩ := hc
  exact run_to_walk (k:=i) (ms:=ms) hs

/-- At the actual sparse index 1, every finite move list fails at every depth. -/
theorem no_certificate_at_one :
    TriplingMersenneSupport.S 154 ∧ ∀ d, ¬ certified d 1 := by
  obtain ⟨hs,hn⟩ := TernaryAffineIsolation.sparse_all_depth_witness
  exact ⟨hs, fun d hc => hn d (certified_has_walk d 1 hc)⟩

/-- Any fixed depth limit misses arbitrarily large actual sparse parents, even
with arbitrary numbers of moves and a prescribed dyadic precision. -/
theorem cofinal_unaccepted (N h M : Nat) : ∃ k,
    M < k ∧ TriplingMersenneSupport.S (10+144*k) ∧ 2^h ∣ 27*k+2 ∧
    ∀ d ≤ N, ¬ certified d k := by
  obtain ⟨k,hk,hs,hu,hn⟩ := TernaryAffineIsolation.cofinal_bounded_depth_obstruction N h M
  exact ⟨k,hk,hs,hu,fun d hd hc => hn d hd (certified_has_walk d k hc)⟩

#print axioms no_certificate_at_one
#print axioms cofinal_unaccepted
end CollatzConjecture.TernaryCheckerProjection
