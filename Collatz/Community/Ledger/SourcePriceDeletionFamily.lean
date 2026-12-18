import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

namespace CollatzConjecture.SourcePriceDeletionFamily

open Function TriplingOneFamilySparseRequests

def parentAt (s : ℕ) := 171946 + 429981696*s
def sourceAt (s : ℕ) := 815151 + 2038431744*s
def zeroSource (s : ℕ) := 687783 + 1719926784*s

theorem zeroSource_eq (s : ℕ) : zeroSource s = 4*parentAt s-1 := by
  unfold zeroSource parentAt
  omega

private abbrev Affine := ℕ × ℕ
private def eval (p : Affine) (s : ℕ) := p.1 + p.2*s
private def tick (p : Affine) : Affine :=
  if p.1%2=0 then (p.1/2,p.2/2) else ((3*p.1+1)/2,3*p.2/2)

private theorem eval_tick (p : Affine) (s : ℕ) (evenSlope : p.2%2=0) :
    eval (tick p) s = shortcutStep (eval p s) := by
  obtain ⟨a,b⟩ := p
  change b%2=0 at evenSlope
  obtain ⟨k,hk⟩ := Nat.even_iff.mpr evenSlope
  have hs : (k+k)*s = 2*(k*s) := by ring
  have hhalf : (k+k)/2 = k := by omega
  have hoddhalf : 3*(k+k)/2 = 3*k := by omega
  have hmul3 : (3*k)*s = 3*(k*s) := by ring
  subst b
  by_cases ha : a%2=0
  · have he : Even (a+2*(k*s)) := by rw [Nat.even_iff]; omega
    simp only [eval, tick, ite_eq_left ha, shortcutStep, ite_eq_left he, hhalf, hs]
    omega
  · have he : ¬Even (a+2*(k*s)) := by rw [Nat.even_iff]; omega
    simp only [eval, tick, ite_eq_right ha, shortcutStep, ite_eq_right he, hoddhalf, hmul3, hs]
    omega

private theorem eval_iterate (p : Affine) (s i : ℕ)
    (valid : ∀ j < i, (tick^[j] p).2 % 2 = 0) :
    shortcutStep^[i] (eval p s) = eval (tick^[i] p) s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply',
      ih (fun j h => valid j (by omega)), eval_tick _ _ (valid i (by omega))]

private abbrev startD : Affine := (815151,2038431744)
private abbrev startZ : Affine := (687783,1719926784)

private theorem checkedD :
    (∀ j : Fin 23, (tick^[j.val] startD).2%2=0) ∧
    (∀ j : Fin 24, 815151 ≤ (tick^[j.val] startD).1 ∧
      2038431744 ≤ (tick^[j.val] startD).2) ∧
    tick^[23] startD = (1394338,3486784401) := by decide +kernel

private theorem checkedZ :
    (∀ j : Fin 13, (tick^[j.val] startZ).2%2=0) ∧
    tick^[13] startZ = (550849,1377495072) := by decide +kernel

theorem deleted_prefix (s i : ℕ) (hi : i ≤ 23) :
    sourceAt s ≤ shortcutStep^[i] (sourceAt s) := by
  change eval startD s ≤ shortcutStep^[i] (eval startD s)
  rw [eval_iterate startD s i (fun j hj => checkedD.1 ⟨j,by omega⟩)]
  obtain ⟨ha,hb⟩ := checkedD.2.1 ⟨i,by omega⟩
  exact Nat.add_le_add ha (Nat.mul_le_mul_right s hb)

theorem deleted_endpoint (s : ℕ) :
    shortcutStep^[23] (sourceAt s) = 1394338+3486784401*s := by
  change shortcutStep^[23] (eval startD s) = _
  rw [eval_iterate startD s 23 (fun j hj => checkedD.1 ⟨j,hj⟩),checkedD.2.2]
  rfl

theorem retained_endpoint (s : ℕ) :
    shortcutStep^[13] (zeroSource s) = 550849+1377495072*s := by
  change shortcutStep^[13] (eval startZ s) = _
  rw [eval_iterate startZ s 13 (fun j hj => checkedZ.1 ⟨j,hj⟩),checkedZ.2]
  rfl

private theorem drops_of_iterate {n x f i : ℕ} (hi : i ≤ f)
    (pos : 0 < shortcutStep^[i] x) (smaller : shortcutStep^[i] x < n) :
    drops n f x = true := by
  induction f generalizing x i with
  | zero =>
    have h : i=0 := by omega
    subst i
    exact decide_eq_true ⟨pos,smaller⟩
  | succ f ih =>
    simp only [drops, Bool.or_eq_true, decide_eq_true_eq]
    cases i with
    | zero => exact Or.inl ⟨pos,smaller⟩
    | succ i =>
      rw [iterate_succ_apply] at pos smaller
      exact Or.inr (ih (by omega) pos smaller)

private theorem survives_of_prefix {n x f : ℕ} (safe : ∀ i≤f, n ≤ shortcutStep^[i] x) :
    drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have hx : n≤x := safe 0 (by decide)
    simp [drops, show ¬x<n by omega]
  | succ f ih =>
    have hx : n≤x := safe 0 (by omega)
    have later : drops n f (shortcutStep x) = false := by
      apply ih
      intro i hi
      simpa only [iterate_succ_apply] using safe (i+1) (by omega)
    simp [drops,show ¬x<n by omega,later]

theorem retained_drops (s : ℕ) :
    drops (zeroSource s) (Nat.size (zeroSource s)) (zeroSource s) = true := by
  have hs : 13 ≤ Nat.size (zeroSource s) := by
    have h : (13:ℕ) ≤ Nat.size 687783 := by decide
    exact h.trans (Nat.size_le_size (by unfold zeroSource; omega))
  apply drops_of_iterate (i:=13) hs
  · rw [retained_endpoint]; omega
  · rw [retained_endpoint]; unfold zeroSource; omega

private theorem step_odd (v : ℕ) (hv : 0 < v) :
    shortcutStep (2*v-1) = 3*v-1 := by
  rw [shortcutStep, ite_eq_right (show ¬Even (2*v-1) by rw [Nat.even_iff]; omega)]
  omega

private theorem tower_lower (q h i : ℕ) (hq : 0<q) (hi : i≤h) :
    q*2^h-1 ≤ shortcutStep^[i] (q*2^h-1) := by
  induction h generalizing q i with
  | zero =>
    have eq : i=0 := by omega
    subst i
    exact le_rfl
  | succ h ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have he : q*2^(h+1) = 2*(q*2^h) := by rw [pow_succ]; ring
      have pos : 0<q*2^h := Nat.mul_pos hq (Nat.pow_pos (by decide : 0 < (2:ℕ)))
      rw [iterate_succ_apply, he, step_odd _ pos]
      have ht : 3*(q*2^h) = (3*q)*2^h := by ring
      rw [ht]
      exact Nat.le_trans (by rw [← ht]; omega) (ih (3*q) i (by omega) (by omega))

/-- Each solution of the exponent congruence gives a surviving deleted source. -/
theorem deleted_survives (h z : ℕ) (eqn : 2^h = 1+3486784401*z) :
    drops (sourceAt (1394339*z)) (Nat.size (sourceAt (1394339*z)))
      (sourceAt (1394339*z)) = false := by
  let s := 1394339*z
  change drops (sourceAt s) (Nat.size (sourceAt s)) (sourceAt s) = false
  have cash : Nat.size (sourceAt s) ≤ h+23 := by
    apply Nat.size_le.mpr
    rw [pow_add,eqn]
    norm_num [sourceAt,s]
    omega
  have enter : shortcutStep^[23] (sourceAt s) = 1394339*2^h-1 := by
    rw [deleted_endpoint,eqn]
    dsimp [s]
    omega
  apply survives_of_prefix
  intro i hi
  by_cases small : i≤23
  · exact deleted_prefix s i small
  · obtain ⟨j,hj⟩ : ∃ j, i=j+23 := ⟨i-23, by omega⟩
    rw [hj,iterate_add_apply,enter]
    have start := deleted_prefix s 23 le_rfl
    rw [enter] at start
    exact Nat.le_trans start (tower_lower 1394339 h j (by decide) (by omega))

private theorem pow_exceeds (n : ℕ) : n<2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem cubic_return (k : ℕ) : ∃ z : ℕ, 4^(3^k) = 1+3^(k+1)*z := by
  induction k with
  | zero => exact ⟨1,by decide⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+3*(3^k)*z^2+3*(3^k)^2*z^3, ?_⟩
    calc 4^(3^(k+1)) = (4^(3^k))^3 := by rw [pow_succ (3:ℕ) k, pow_mul]
      _ = _ := by rw [hz, pow_succ (3:ℕ) (k+1), pow_succ (3:ℕ) k]; ring

private theorem base_mod (k : ℕ) : 2^(2*3^k) ≡ 1 [MOD 3^(k+1)] := by
  obtain ⟨u,hu⟩ := cubic_return k
  rw [pow_mul]
  change (4^(3^k)) % 3^(k+1) = 1 % 3^(k+1)
  rw [hu]
  simp

private theorem high_solution (d e N H : ℕ) (pd : 0<d) (ep : 0<e)
    (base : 2^e ≡ 1 [MOD d]) : ∃ h z : ℕ, H ≤ h ∧ N<z ∧ 2^h = 1+d*z := by
  let r := d*(N+H+2)
  let h := e*r
  have congr : 2^h ≡ 1 [MOD d] := by
    simpa only [h,pow_mul,one_pow] using base.pow r
  obtain ⟨z,hz⟩ := congr.symm.dvd'
  have positive : 0 < (2:ℕ)^h := Nat.pow_pos (by decide : 0 < (2:ℕ))
  have eqn : 2^h = 1+d*z := by omega
  have hr : r≤h := Nat.le_mul_of_pos_left r ep
  have big := pow_exceeds h
  have left : N+H+2 ≤ r := Nat.le_mul_of_pos_left _ pd
  refine ⟨h,z,by omega,?_,eqn⟩
  by_contra! small
  have zr : d*z≤d*N := Nat.mul_le_mul_left d small
  have nr : d*N<r := Nat.mul_lt_mul_of_pos_left (by omega : N<N+H+2) pd
  omega

theorem cofinal_parameters (N H : ℕ) : ∃ h z : ℕ, H ≤ h ∧
    N < parentAt (1394339*z) ∧ 2^h = 1+3486784401*z := by
  obtain ⟨h,z,lt,nz,eqn⟩ := high_solution (3^(19+1)) (2*3^19) N H
    (by decide) (by decide) (base_mod 19)
  exact ⟨h,z,lt,by unfold parentAt; omega,eqn⟩

/-- These two integer identities describe the 2-adic centers of the lift. -/
theorem center_coordinates (h z : ℕ) (eqn : 2^h=1+3486784401*z) :
    531441*parentAt (1394339*z)+246518 = 91379400704*2^h ∧
    14348907*sourceAt (1394339*z)+37400155 = 11696563290112*2^h := by
  rw [eqn]
  constructor <;> simp only [parentAt, sourceAt] <;> omega

/-- The orbit facts hold on parents above every prescribed threshold. -/
theorem cofinal_sources (N : ℕ) : ∃ s, N < parentAt s ∧
    drops (sourceAt s) (Nat.size (sourceAt s)) (sourceAt s) = false ∧
    drops (zeroSource s) (Nat.size (zeroSource s)) (zeroSource s) = true := by
  obtain ⟨h,z,_,large,eqn⟩ := cofinal_parameters N 0
  exact ⟨1394339*z,large,deleted_survives h z eqn,retained_drops _⟩

#print axioms cofinal_sources
end CollatzConjecture.SourcePriceDeletionFamily
