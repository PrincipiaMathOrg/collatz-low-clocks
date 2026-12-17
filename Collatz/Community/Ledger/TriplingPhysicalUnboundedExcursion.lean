import Collatz.Community.Ledger.TriplingPhysicalBitHorizonCount

namespace CollatzConjecture.TriplingPhysicalUnboundedExcursion
open Function TriplingPhysicalBitHorizonCount

abbrev K : ℕ := 196609

def Price (strict : Bool) (B y : ℕ) : Prop := if strict then K*y < B else K*y ≤ B

def Slow (X t x : ℕ) : Prop := x ≤ 3000*X ∧ X ≤ K*shortcutStep^[t] x

noncomputable def firstDrop (f : ℕ → ℕ) (z : ℕ) : ℕ := by
  classical exact if h : ∃ i, f^[i] z < z then Nat.find h else 0

/-- Targets followed by a short drop occur in one terminal window of the
original source's first excursion, regardless of its length. -/
theorem terminal_window {f : ℕ→ℕ} {z m t : ℕ}
    (before : ∀ i ≤ m, z ≤ f^[i] z) (after : f^[t] (f^[m] z) < z) :
    m < firstDrop f z ∧ firstDrop f z ≤ m+t := by
  classical
  have atEnd : f^[m+t] z < z := by rw [add_comm,iterate_add_apply];exact after
  have ex : ∃ i, f^[i] z < z := ⟨_,atEnd⟩
  rw [firstDrop,dite_eq_left ex]
  refine ⟨?_,Nat.find_min' ex atEnd⟩
  by_contra! early
  exact (Nat.not_lt_of_ge (before _ early)) (Nat.find_spec ex)

/-- The last point on a finite orbit satisfying any wallet predicate. -/
theorem last_paid {f : ℕ→ℕ} (P : ℕ→Prop) {y U m : ℕ}
    (start : P y) (finish : ¬P U) (walk : f^[m] y=U) :
    ∃ z l, P z ∧ 0 < l ∧ f^[l] z=U ∧ ∀ j, 0 < j → j ≤ l → ¬P (f^[j] z) := by
  classical
  let R : ℕ → Prop := fun i => P (f^[i] y)
  let i := Nat.findGreatest R m
  have paid : R i := Nat.findGreatest_spec (P:=R) (Nat.zero_le m) (by simpa [R] using start)
  have im : i ≤ m := Nat.findGreatest_le (P:=R) m
  have lt : i < m := by
    by_contra! failed
    have eqn : i=m := by omega
    have atU : P (f^[m] y) := eqn ▸ paid
    exact finish (walk ▸ atU)
  refine ⟨f^[i] y,m-i,paid,by omega,?_,?_⟩
  · rw [←iterate_add_apply,Nat.sub_add_cancel im,walk]
  · intro j pos cap
    have beyond := Nat.findGreatest_is_greatest (P:=R) (n:=m) (k:=j+i)
      (show i<j+i by omega) (by omega)
    simpa only [R,iterate_add_apply] using beyond

private theorem price_order {strict : Bool} {B z u : ℕ} (p : Price strict B z)
    (n : ¬Price strict B u) : K*z ≤ B ∧ B ≤ K*u ∧ z < u := by
  cases strict <;> simp [Price,K] at * <;> omega

private theorem step_upper (x : ℕ) : 2*shortcutStep x ≤ 3*x+1 := by
  unfold shortcutStep
  split <;> omega

/-- All-clock minus binary-clock payments come from a slow source. Unless
the target is itself slow, it occurs in the last t positions before that
source's first strict forward drop; the charging interval is independent of
the length of the paid trajectory. -/
theorem all_clock_bridge {strict : Bool} {X B U y L t h : ℕ}
    (_largeX : K ≤ X) (lowerB : 144*X ≤ B) (upperB : B ≤ 298*X)
    (upperU : U ≤ 3000*X) (unpaidU : ¬Price strict B U)
    (horizon : t ≤ h)
    (start : Price strict B y) (walk : shortcutStep^[L] y=U)
    (noShort : ∀ z m, 0 < z → Price strict B z → m ≤ h → shortcutStep^[m] z ≠ U) :
    ∃ z m, Slow X t z ∧ Price strict B z ∧ h < m ∧ shortcutStep^[m] z=U ∧
      (Slow X t U ∨ (m < firstDrop shortcutStep z ∧ firstDrop shortcutStep z ≤ m+t)) := by
  obtain ⟨z,m,paid,pos,hit,later⟩ := last_paid (f:=shortcutStep) (Price strict B) start unpaidU walk
  have next : ¬Price strict B (shortcutStep z) := by simpa using later 1 (by decide) pos
  obtain ⟨price,above,_⟩ := price_order paid next
  have step := step_upper z
  have floor : X ≤ K*z := by unfold K at *;omega
  have zp : 0 < z := by unfold K at *;omega
  have long : h < m := by
    by_contra! early
    exact noShort z m zp paid early hit
  have before (i : ℕ) (im : i ≤ m) : z ≤ shortcutStep^[i] z := by
    rcases i with _|i
    · simp
    · exact (price_order paid (later (i+1) (Nat.succ_pos _) im)).2.2.le
  have slow : Slow X t z := ⟨by unfold K at *;omega,
    floor.trans (Nat.mul_le_mul_left K (before t (horizon.trans long.le)))⟩
  refine ⟨z,m,slow,paid,long,hit,?_⟩
  by_cases sl : Slow X t U
  · exact Or.inl sl
  · have fast : K*shortcutStep^[t] U < X := by
      by_contra! nft
      exact sl ⟨upperU,nft⟩
    have less : shortcutStep^[t] U < z := by unfold K at *;omega
    rw [←hit] at less
    exact Or.inr (terminal_window before less)

/-- One finite affine count controls both the possible long-excursion sources
and the exceptional upper targets in the dyadic parameter block. -/
theorem slow_fraction {X t x : ℕ} (xp : 0 < X) (binary : 2^t ≤ X)
    (slow : Slow X t x) : 5*(t-30) ≤ 8*shortcutOddCount t x := by
  let o := shortcutOddCount t x
  have e : 2^(t-o) ≤ X := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le t o)).trans binary
  have affine := TriplingMixedInverseWalletSlope.mixed_affine_bound t x
  change 2^t*(shortcutStep^[t] x+1) ≤ 3^o*x + 3^o*2^(t-o) at affine
  rw [←Nat.mul_add] at affine
  have total : x+2^(t-o) ≤ 3001*X := by have := slow.1;omega
  have priced := slow.2
  have scaled := Nat.mul_le_mul_left K (affine.trans (Nat.mul_le_mul_left (3^o) total))
  have c := Nat.mul_le_mul_left (2^t) priced
  have gain : 2^t ≤ (3001*K)*3^o := by
    apply Nat.le_of_mul_le_mul_right (c:=X) _ xp
    calc
      2^t*X ≤ 2^t*(K*shortcutStep^[t] x) := c
      _ = K*(2^t*shortcutStep^[t] x) := by ring
      _ ≤ K*(2^t*(shortcutStep^[t] x+1)) :=
        Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ (Nat.le_succ _))
      _ ≤ _ := scaled.trans_eq (by ring)
  apply fraction_gate
  by_cases lo : t < 30
  · rw [Nat.sub_eq_zero_of_le lo.le,pow_zero]
    exact Nat.one_le_pow _ _ (by decide)
  · have cap : (3001*K)*3^o ≤ 2^30*3^o := Nat.mul_le_mul_right _ (by decide)
    have eqn : 2^t = 2^30 * 2^(t-30) := by rw [←pow_add];congr 1;omega
    rw [eqn] at gain
    exact Nat.le_of_mul_le_mul_left (gain.trans cap) (by positivity)

#print axioms terminal_window
#print axioms all_clock_bridge
#print axioms slow_fraction
end CollatzConjecture.TriplingPhysicalUnboundedExcursion
