/-!
Mixed twin-chain L-map table + periodic fixed-point interval exclusion
(standalone, no imports).

Formalizes think-bdebe3524095 / findings n-30a7224137, building on
n-20665ea9b4 and n-72948ab16c.  With `L = 101*h + 29`, each of the
eight twin families acts by `L' = (C*L + q)/A` for the table below.

Contents:
* the eight fixed points `-q/(C-A)`, all in `[-24/943, 1184/1319]`;
* any composition (cycle) fixed point, in scaled-integer form
  `y = d*L` with `d > 0`, lies in the same interval: above the top
  endpoint every step strictly increases, below the bottom endpoint
  every step strictly decreases, so a cycle cannot start outside;
* hence an integer periodic bottom is `0` at every step and every
  step used has `q = 0` (families 0/2 only) -- periodic bounded
  bottom is excluded, since `L = 0` means `h = -29/101`;
* depth-13/14 extremal arithmetic from n-30a7224137, with the
  enumeration completeness as an explicit hypothesis.

No callback is discharged alone: the all-depth exponential lower
bound (discrepancy of inverse-branch residues in `Z_3`) and the
guard/twin-merge conditions remain open.
-/

namespace MixedTwinLMap

/-- The eight families as `(A, C, q)` with `L' = (C*L + q)/A`. -/
def fam (i : Fin 8) : Int × Int × Int :=
  match i.val with
  | 0 => (27, 128, 0)
  | 1 => (729, 2048, -1184)
  | 2 => (27, 128, 0)
  | 3 => (81, 2048, -584)
  | 4 => (729, 4096, -2400)
  | 5 => (81, 1024, 24)
  | 6 => (81, 1024, 24)
  | 7 => (729, 4096, -784)
  | _ => (27, 128, 0)

/-- The fixed point `-q/(C-A)` of each family. -/
def fixedVal (i : Fin 8) : Rat :=
  match i.val with
  | 0 => 0
  | 1 => 1184 / 1319
  | 2 => 0
  | 3 => 584 / 1967
  | 4 => 2400 / 3367
  | 5 => -24 / 943
  | 6 => -24 / 943
  | 7 => 112 / 481
  | _ => 0

theorem fam_fixed_all : ∀ i : Fin 8,
    (-(fam i).2.2 : Rat) / ((fam i).2.1 - (fam i).1) = fixedVal i := by
  decide +kernel

theorem fam_fixed (i : Fin 8) :
    (-(fam i).2.2 : Rat) / ((fam i).2.1 - (fam i).1) = fixedVal i :=
  fam_fixed_all i

theorem fam_fixed_mem_all : ∀ i : Fin 8,
    -24 / 943 ≤ fixedVal i ∧ fixedVal i ≤ 1184 / 1319 := by
  decide +kernel

theorem fam_fixed_mem (i : Fin 8) :
    -24 / 943 ≤ fixedVal i ∧ fixedVal i ≤ 1184 / 1319 :=
  fam_fixed_mem_all i

/-- Cross-multiplied form of `fixed point ∈ [-24/943, 1184/1319]`,
plus `0 < A < C`, for every family. -/
theorem fam_props_all : ∀ i : Fin 8,
    0 < (fam i).1 ∧ (fam i).1 < (fam i).2.1 ∧
    -1319 * (fam i).2.2 ≤ 1184 * ((fam i).2.1 - (fam i).1) ∧
    943 * (fam i).2.2 ≤ 24 * ((fam i).2.1 - (fam i).1) := by
  decide

theorem fam_props (i : Fin 8) :
    0 < (fam i).1 ∧ (fam i).1 < (fam i).2.1 ∧
    -1319 * (fam i).2.2 ≤ 1184 * ((fam i).2.1 - (fam i).1) ∧
    943 * (fam i).2.2 ≤ 24 * ((fam i).2.1 - (fam i).1) :=
  fam_props_all i

/-- Above the top endpoint `1184/1319` (scaled by `d > 0`), one step
strictly increases and stays above. -/
theorem step_gt {A C q y y' d : Int} (hA : 0 < A) (hAC : A < C)
    (hq : -1319 * q ≤ 1184 * (C - A)) (hd : 0 < d)
    (heq : A * y' = C * y + q * d) (hgt : 1184 * d < 1319 * y) :
    y < y' ∧ 1184 * d < 1319 * y' := by
  have h1 : (C - A) * (1184 * d) < (C - A) * (1319 * y) :=
    Int.mul_lt_mul_of_pos_left hgt (by omega)
  have h2 : (-(1319 * q)) * d ≤ (1184 * (C - A)) * d :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hlt : y < y' := by
    cases Classical.em (y < y') with
    | inl h => exact h
    | inr h =>
      exfalso
      have h3 : A * y' ≤ A * y :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have e1 : C * (1319 * y) = 1319 * (C * y) := Int.mul_left_comm C 1319 y
      have e2 : A * (1319 * y) = 1319 * (A * y) := Int.mul_left_comm A 1319 y
      have e3 : C * (1184 * d) = 1184 * (C * d) := Int.mul_left_comm C 1184 d
      have e4 : A * (1184 * d) = 1184 * (A * d) := Int.mul_left_comm A 1184 d
      have e5 : 1184 * C * d = 1184 * (C * d) := Int.mul_assoc 1184 C d
      have e6 : 1184 * A * d = 1184 * (A * d) := Int.mul_assoc 1184 A d
      have e7 : -(1319 * q) * d = -(1319 * (q * d)) := by
        rw [Int.neg_mul, Int.mul_assoc]
      simp only [Int.mul_sub, Int.sub_mul] at h1 h2
      omega
  constructor
  · exact hlt
  · omega

/-- Below the bottom endpoint `-24/943` (scaled by `d > 0`), one step
strictly decreases and stays below. -/
theorem step_lt {A C q y y' d : Int} (hA : 0 < A) (hAC : A < C)
    (hq : 943 * q ≤ 24 * (C - A)) (hd : 0 < d)
    (heq : A * y' = C * y + q * d) (hlt : 943 * y < -24 * d) :
    y' < y ∧ 943 * y' < -24 * d := by
  have h1 : (C - A) * (943 * y) < (C - A) * (-24 * d) :=
    Int.mul_lt_mul_of_pos_left hlt (by omega)
  have h2 : (943 * q) * d ≤ (24 * (C - A)) * d :=
    Int.mul_le_mul_of_nonneg_right hq (by omega)
  have hlt' : y' < y := by
    cases Classical.em (y' < y) with
    | inl h => exact h
    | inr h =>
      exfalso
      have h3 : A * y ≤ A * y' :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have e1 : C * (943 * y) = 943 * (C * y) := Int.mul_left_comm C 943 y
      have e2 : A * (943 * y) = 943 * (A * y) := Int.mul_left_comm A 943 y
      have e3 : C * (-24 * d) = -24 * (C * d) := Int.mul_left_comm C (-24) d
      have e4 : A * (-24 * d) = -24 * (A * d) := Int.mul_left_comm A (-24) d
      have e5 : 24 * C * d = 24 * (C * d) := Int.mul_assoc 24 C d
      have e6 : 24 * A * d = 24 * (A * d) := Int.mul_assoc 24 A d
      have e7 : 943 * q * d = 943 * (q * d) := Int.mul_assoc 943 q d
      simp only [Int.mul_sub, Int.sub_mul] at h1 h2
      omega
  constructor
  · exact hlt'
  · omega

/-- A cycle of steps (composition fixed point), in scaled form
`y = d * L` with `d > 0`, starts inside the fixed-point interval:
`-24/943 ≤ y 0 / d ≤ 1184/1319`, cross-multiplied.  Each step is a
triple `(A, C, q)` satisfying the table properties. -/
theorem interval_of_cycle {k : Nat} (hk : 0 < k) {d : Int} (hd : 0 < d)
    (step : Nat → Int × Int × Int) (y : Nat → Int)
    (hprops : ∀ i, i < k → 0 < (step i).1 ∧ (step i).1 < (step i).2.1 ∧
      -1319 * (step i).2.2 ≤ 1184 * ((step i).2.1 - (step i).1) ∧
      943 * (step i).2.2 ≤ 24 * ((step i).2.1 - (step i).1))
    (heq : ∀ i, i < k →
      (step i).1 * y (i + 1) = (step i).2.1 * y i + (step i).2.2 * d)
    (hcyc : y k = y 0) :
    -24 * d ≤ 943 * y 0 ∧ 1319 * y 0 ≤ 1184 * d := by
  constructor
  · cases Classical.em (-24 * d ≤ 943 * y 0) with
    | inl h => exact h
    | inr h =>
      exfalso
      have hbelow0 : 943 * y 0 < -24 * d := by omega
      have key : ∀ i, i ≤ k → 943 * y i < -24 * d ∧ (i = 0 ∨ y i < y 0) := by
        intro i
        induction i with
        | zero => intro _; exact ⟨hbelow0, Or.inl rfl⟩
        | succ i ih =>
          intro hik
          have hik' : i < k := by omega
          have ih' := ih (by omega)
          have hp := hprops i hik'
          have hstep := step_lt hp.1 hp.2.1 hp.2.2.2 hd (heq i hik') ih'.1
          refine ⟨hstep.2, Or.inr ?_⟩
          cases ih'.2 with
          | inl h0 => subst h0; exact hstep.1
          | inr hlt0 => omega
      have hk' := key k (Nat.le_refl k)
      cases hk'.2 with
      | inl hk0 => omega
      | inr hlt0 => omega
  · cases Classical.em (1319 * y 0 ≤ 1184 * d) with
    | inl h => exact h
    | inr h =>
      exfalso
      have habove0 : 1184 * d < 1319 * y 0 := by omega
      have key : ∀ i, i ≤ k → 1184 * d < 1319 * y i ∧ (i = 0 ∨ y 0 < y i) := by
        intro i
        induction i with
        | zero => intro _; exact ⟨habove0, Or.inl rfl⟩
        | succ i ih =>
          intro hik
          have hik' : i < k := by omega
          have ih' := ih (by omega)
          have hp := hprops i hik'
          have hstep := step_gt hp.1 hp.2.1 hp.2.2.1 hd (heq i hik') ih'.1
          refine ⟨hstep.2, Or.inr ?_⟩
          cases ih'.2 with
          | inl h0 => subst h0; exact hstep.1
          | inr hgt0 => omega
      have hk' := key k (Nat.le_refl k)
      cases hk'.2 with
      | inl hk0 => omega
      | inr hgt0 => omega

/-- Integer periodic bottom: a periodic sequence of family steps on
integers `L i` is identically `0`, and every step used has `q = 0`
(families 0/2 only).  Since `L = 101*h + 29`, `L = 0` would mean
`h = -29/101`, so no periodic bounded-bottom chain exists. -/
theorem int_periodic_zero {k : Nat} (hk : 0 < k) (idx : Nat → Fin 8)
    (L : Nat → Int)
    (heq : ∀ i, (fam (idx i)).1 * L (i + 1)
      = (fam (idx i)).2.1 * L i + (fam (idx i)).2.2)
    (hper : ∀ i, L (i + k) = L i) :
    ∀ i, L i = 0 ∧ (fam (idx i)).2.2 = 0 := by
  have hzero : ∀ i, L i = 0 := by
    intro i
    have hb := interval_of_cycle hk (d := 1) (by decide)
      (fun j => fam (idx (i + j))) (fun j => L (i + j))
      (fun j _ => fam_props (idx (i + j)))
      (fun j _ => by
        have h := heq (i + j)
        have e1 : i + (j + 1) = i + j + 1 := by omega
        rw [e1, Int.mul_one]
        exact h)
      (by rw [Nat.add_zero]; exact hper i)
    simp only [Int.mul_one, Nat.add_zero] at hb
    omega
  intro i
  refine ⟨hzero i, ?_⟩
  have h := heq i
  rw [hzero i, hzero (i + 1)] at h
  simp only [Int.mul_zero, Int.zero_add] at h
  exact h.symm

/-- Depth-13 extremal arithmetic (n-30a7224137): pure family-2 chain,
`L0 = 101*(9895 + 16384*s0) + 29 = 27^13 * 376832`. -/
theorem extremal13 :
    101 * (9895 + 16384 * 922859094251846080) + 29
      = 27 ^ 13 * 376832 := by decide

/-- Depth-14 extremal arithmetic (n-30a7224137): path
`(2,2,2,2,2,2,3,3,5,5,5,3,5,5)`, total `A`-exponent 50, total
`C`-exponent 125; the composed map sends `L0` to the stated `L14`,
cross-multiplied. -/
theorem extremal14 :
    3 ^ 50 * 298426921363870142662176217370877702296
      = 2 ^ 125 * (101 * (9895 + 16384 * 3043756903487959009) + 29)
        - 1110562104112214516025603252031656 := by decide

/-- Census packaging: the exact minima to depths 13/14, with the
branch-and-bound enumeration completeness as explicit hypotheses
identifying the minima. -/
theorem census_of_enumeration (min13 min14 : Nat)
    (h13 : min13 = 922859094251846080)
    (h14 : min14 = 3043756903487959009) :
    min13 < min14 ∧ min13 = 922859094251846080 ∧
    min14 = 3043756903487959009 := by
  refine ⟨by omega, h13, h14⟩

#print axioms fam_fixed
#print axioms fam_fixed_mem
#print axioms fam_props
#print axioms step_gt
#print axioms step_lt
#print axioms interval_of_cycle
#print axioms int_periodic_zero
#print axioms extremal13
#print axioms extremal14
#print axioms census_of_enumeration

end MixedTwinLMap
