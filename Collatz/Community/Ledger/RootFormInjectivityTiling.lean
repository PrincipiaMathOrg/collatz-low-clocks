import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Abs

/-
Root-form injectivity to depth 39 and finite tiling iff N = tabulated:
abstract core (lean-01846a88d084).

Verification/formalization of jackrichardson's n-93696afb18 §§1-2, not a
new mechanism, and no callback is discharged.

Plain statement.  A root label `(a, K0)` evolves along the bits `b j` of
a cylinder parameter `r` by: form `x = A + b_j * 3^(K0+o)`; if `x` is
even the next label is `(x/2, K0+o)`, if `x` is odd it is
`((3x+1)/2, K0+o+1)`, where `o` counts odd steps.  With `c` defined by
`c = 0` initially, unchanged on even steps and `c := 3c + 2^j` on odd
steps, the affine formula

  `2^d * A_d = 3^o * a + c_d + 3^(K0+o) * r`

holds for every `a, K0`, and `2 * c_d + 2^d ≤ 2^d * 3^o`
(i.e. `c_d ≤ 2^d (3^o - 1) / 2`), with `c_d = 0` if `o = 0`.
Hence `r ↦ (A_d, K0 + o)` is injective as soon as `2^(d-1) ≤ 3^K0`;
for the line-nine root `K0 = 24` this covers every depth `d ≤ 39`
(`2^38 < 3^24`), so exact state compression merges nothing there.

Abstract tiling: for a NEVER set `N`, tabulated set `T ⊆ N`, cylinders
`Cyl D y` and BFS-open nodes `Open D y`, assuming every point of `N`
lies in an open cylinder at every depth, and assuming some depth `D`
at which no open cylinder is point-free, every tabulated point is
isolated in `N` by its cylinder, and cylinders are coherent
(`x ∈ Cyl D y → Cyl D y = Cyl D x`) -- the compactness/heredity input,
kept explicit -- a finite tiling (every open depth-`D'` node inside an
isolating cylinder of a tabulated point, for some `D'`) exists iff
`N = T`.  At the good depth the open cylinders are then exactly the
tabulated point cylinders.

Explicit remaining links: identification of this label evolution and
of `N, T, Cyl, Open` with the actual line-nine pool forest/NEVER set,
the compactness/heredity derivation of the good depth, isolation of
the remaining tabulated points, NEVER finiteness itself, and
composition toward `Remaining` / `noDivergentOrbit` /
`noNontrivialCycle`.  Neither callback is discharged.
-/

namespace RootFormInjectivityTiling

/-- Bit value as an integer. -/
def bitVal (b : ℕ → Bool) (j : ℕ) : ℤ := if b j then 1 else 0

/-- Cylinder parameter reconstructed from its bits: `r = ∑ b_j 2^j`. -/
def rVal (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | d + 1 => rVal b d + (if b d then 2 ^ d else 0)

/-- Root-label state `(A, o, c)` after `d` steps along bits `b`,
starting from root `(a, K0)`. -/
def state (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) : ℕ → ℤ × ℕ × ℕ
  | 0 => (a, 0, 0)
  | d + 1 =>
      let s := state a K0 b d
      let x := s.1 + bitVal b d * 3 ^ (K0 + s.2.1)
      if Even x then (x / 2, s.2.1, s.2.2)
      else ((3 * x + 1) / 2, s.2.1 + 1, 3 * s.2.2 + 2 ^ d)

def AVal (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) (d : ℕ) : ℤ := (state a K0 b d).1
def oVal (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) (d : ℕ) : ℕ := (state a K0 b d).2.1
def cVal (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) (d : ℕ) : ℕ := (state a K0 b d).2.2

/-- The pre-step form `x = A + b_d * 3^(K0+o)` at step `d`. -/
def xVal (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) (d : ℕ) : ℤ :=
  AVal a K0 b d + bitVal b d * 3 ^ (K0 + oVal a K0 b d)

theorem state_succ (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) (d : ℕ) :
    state a K0 b (d + 1) =
      if Even (xVal a K0 b d) then
        (xVal a K0 b d / 2, oVal a K0 b d, cVal a K0 b d)
      else
        ((3 * xVal a K0 b d + 1) / 2, oVal a K0 b d + 1,
          3 * cVal a K0 b d + 2 ^ d) := rfl

theorem bitVal_cases (b : ℕ → Bool) (j : ℕ) :
    bitVal b j = 0 ∨ bitVal b j = 1 := by
  unfold bitVal; split <;> simp

theorem rVal_succ (b : ℕ → Bool) (d : ℕ) :
    (rVal b (d + 1) : ℤ) = rVal b d + bitVal b d * 2 ^ d := by
  cases hb : b d <;> simp [rVal, bitVal, hb]

/-- Affine formula: `2^d * A_d = 3^o * a + c_d + 3^(K0+o) * r`. -/
theorem affine_formula (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) (d : ℕ) :
    (2 : ℤ) ^ d * AVal a K0 b d =
      3 ^ oVal a K0 b d * a + cVal a K0 b d +
        3 ^ (K0 + oVal a K0 b d) * rVal b d := by
  induction d with
  | zero => simp [AVal, oVal, cVal, rVal, state]
  | succ d ih =>
      have hpow2 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
      have hr := rVal_succ b d
      by_cases hx : Even (xVal a K0 b d)
      · have hA : AVal a K0 b (d + 1) = xVal a K0 b d / 2 := by
          simp [AVal, state_succ, hx]
        have ho : oVal a K0 b (d + 1) = oVal a K0 b d := by
          simp [oVal, state_succ, hx]
        have hc : cVal a K0 b (d + 1) = cVal a K0 b d := by
          simp [cVal, state_succ, hx]
        obtain ⟨k, hk⟩ := hx
        have hdiv : 2 * (xVal a K0 b d / 2) = xVal a K0 b d := by omega
        rw [hA, ho, hc, hpow2]
        have : (2 * (2 : ℤ) ^ d) * (xVal a K0 b d / 2)
            = (2 : ℤ) ^ d * xVal a K0 b d := by
          linear_combination (2 : ℤ) ^ d * hdiv
        rw [this]
        unfold xVal
        linear_combination ih - 3 ^ (K0 + oVal a K0 b d) * hr
      · have hodd : Odd (xVal a K0 b d) := Int.not_even_iff_odd.mp hx
        have hA : AVal a K0 b (d + 1) = (3 * xVal a K0 b d + 1) / 2 := by
          simp [AVal, state_succ, hx]
        have ho : oVal a K0 b (d + 1) = oVal a K0 b d + 1 := by
          simp [oVal, state_succ, hx]
        have hc : cVal a K0 b (d + 1) = 3 * cVal a K0 b d + 2 ^ d := by
          simp [cVal, state_succ, hx]
        obtain ⟨k, hk⟩ := hodd
        have hdiv : 2 * ((3 * xVal a K0 b d + 1) / 2)
            = 3 * xVal a K0 b d + 1 := by omega
        rw [hA, ho, hc, hpow2]
        have hstep : (2 * (2 : ℤ) ^ d) * ((3 * xVal a K0 b d + 1) / 2)
            = (2 : ℤ) ^ d * (3 * xVal a K0 b d + 1) := by
          linear_combination (2 : ℤ) ^ d * hdiv
        rw [hstep]
        have h3o : (3 : ℤ) ^ (oVal a K0 b d + 1) = 3 * 3 ^ oVal a K0 b d := by
          ring
        have h3K : (3 : ℤ) ^ (K0 + (oVal a K0 b d + 1))
            = 3 * 3 ^ (K0 + oVal a K0 b d) := by
          rw [show K0 + (oVal a K0 b d + 1) = (K0 + oVal a K0 b d) + 1 by ring]
          ring
        rw [h3o, h3K]
        unfold xVal
        push_cast
        linear_combination 3 * ih - (3 * 3 ^ (K0 + oVal a K0 b d)) * hr

/-- Bound `2 * c_d + 2^d ≤ 2^d * 3^o`, i.e. `c_d ≤ 2^d (3^o - 1) / 2`. -/
theorem c_bound (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) (d : ℕ) :
    2 * cVal a K0 b d + 2 ^ d ≤ 2 ^ d * 3 ^ oVal a K0 b d := by
  induction d with
  | zero => simp [oVal, cVal, state]
  | succ d ih =>
      by_cases hx : Even (xVal a K0 b d)
      · have ho : oVal a K0 b (d + 1) = oVal a K0 b d := by
          simp [oVal, state_succ, hx]
        have hc : cVal a K0 b (d + 1) = cVal a K0 b d := by
          simp [cVal, state_succ, hx]
        rw [ho, hc]
        have h1 : (2 : ℕ) ^ (d + 1) = 2 * 2 ^ d := by ring
        have h2 : 2 ^ d ≤ 2 ^ d * 3 ^ oVal a K0 b d := by
          apply Nat.le_mul_of_pos_right
          positivity
        have hX : (2 : ℕ) ^ (d + 1) * 3 ^ oVal a K0 b d
            = 2 * (2 ^ d * 3 ^ oVal a K0 b d) := by ring
        rw [hX, h1]
        omega
      · have ho : oVal a K0 b (d + 1) = oVal a K0 b d + 1 := by
          simp [oVal, state_succ, hx]
        have hc : cVal a K0 b (d + 1) = 3 * cVal a K0 b d + 2 ^ d := by
          simp [cVal, state_succ, hx]
        rw [ho, hc]
        have h1 : (2 : ℕ) ^ (d + 1) = 2 * 2 ^ d := by ring
        have h3 : (3 : ℕ) ^ (oVal a K0 b d + 1) = 3 * 3 ^ oVal a K0 b d := by
          ring
        have h2 : 2 ^ d ≤ 2 ^ d * 3 ^ oVal a K0 b d := by
          apply Nat.le_mul_of_pos_right
          positivity
        nlinarith [ih, h2, pow_pos (show 0 < 2 by norm_num) d,
          pow_pos (show 0 < 3 by norm_num) (oVal a K0 b d)]

/-- `c_d = 0` if there were no odd steps. -/
theorem c_eq_zero_of_o_eq_zero (a : ℤ) (K0 : ℕ) (b : ℕ → Bool) (d : ℕ)
    (ho : oVal a K0 b d = 0) : cVal a K0 b d = 0 := by
  have h := c_bound a K0 b d
  rw [ho] at h
  simp at h
  omega

/-- Injectivity of `r ↦ (A_d, K0 + o)` at depth `d + 1` whenever
`2^d ≤ 3^K0`: equal root labels force equal cylinder parameters. -/
theorem r_eq_of_label_eq (a : ℤ) (K0 : ℕ) (b b' : ℕ → Bool) (d : ℕ)
    (hthresh : 2 ^ d ≤ 3 ^ K0)
    (hA : AVal a K0 b (d + 1) = AVal a K0 b' (d + 1))
    (hK : K0 + oVal a K0 b (d + 1) = K0 + oVal a K0 b' (d + 1)) :
    rVal b (d + 1) = rVal b' (d + 1) := by
  have ho : oVal a K0 b (d + 1) = oVal a K0 b' (d + 1) := by omega
  have h1 := affine_formula a K0 b (d + 1)
  have h2 := affine_formula a K0 b' (d + 1)
  rw [ho] at h1
  -- c - c' = 3^(K0+o) * (r' - r)
  have hdiff : (cVal a K0 b (d + 1) : ℤ) - cVal a K0 b' (d + 1)
      = 3 ^ (K0 + oVal a K0 b' (d + 1)) *
          ((rVal b' (d + 1) : ℤ) - rVal b (d + 1)) := by
    linear_combination h2 - h1 + (2 : ℤ) ^ (d + 1) * hA
  -- Each c is < 2^d * 3^o, so |c - c'| < 2^d * 3^o ≤ 3^(K0+o).
  have hb1 := c_bound a K0 b (d + 1)
  have hb2 := c_bound a K0 b' (d + 1)
  rw [ho] at hb1
  have hX : (2 : ℕ) ^ (d + 1) * 3 ^ oVal a K0 b' (d + 1)
      = 2 * (2 ^ d * 3 ^ oVal a K0 b' (d + 1)) := by ring
  rw [hX] at hb1 hb2
  have hpowpos : 0 < (2 : ℕ) ^ (d + 1) := by positivity
  have hc1 : cVal a K0 b (d + 1) < 2 ^ d * 3 ^ oVal a K0 b' (d + 1) := by
    omega
  have hc2 : cVal a K0 b' (d + 1) < 2 ^ d * 3 ^ oVal a K0 b' (d + 1) := by
    omega
  have hle : 2 ^ d * 3 ^ oVal a K0 b' (d + 1)
      ≤ 3 ^ (K0 + oVal a K0 b' (d + 1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hthresh
  have habs : |(cVal a K0 b (d + 1) : ℤ) - cVal a K0 b' (d + 1)|
      < 3 ^ (K0 + oVal a K0 b' (d + 1)) := by
    have hc1z : (cVal a K0 b (d + 1) : ℤ)
        < 2 ^ d * 3 ^ oVal a K0 b' (d + 1) := by exact_mod_cast hc1
    have hc2z : (cVal a K0 b' (d + 1) : ℤ)
        < 2 ^ d * 3 ^ oVal a K0 b' (d + 1) := by exact_mod_cast hc2
    have hlez : ((2 ^ d * 3 ^ oVal a K0 b' (d + 1) : ℕ) : ℤ)
        ≤ 3 ^ (K0 + oVal a K0 b' (d + 1)) := by exact_mod_cast hle
    push_cast at hc1z hc2z hlez
    rw [abs_sub_lt_iff]
    constructor <;> omega
  by_contra hne
  have hge : (1 : ℤ) ≤ |(rVal b' (d + 1) : ℤ) - rVal b (d + 1)| := by
    have hne' : (rVal b' (d + 1) : ℤ) - rVal b (d + 1) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (Ne.symm hne)
    have hnn := abs_nonneg ((rVal b' (d + 1) : ℤ) - rVal b (d + 1))
    rcases abs_choice ((rVal b' (d + 1) : ℤ) - rVal b (d + 1)) with h | h <;>
      omega
  have hpos : (0 : ℤ) < 3 ^ (K0 + oVal a K0 b' (d + 1)) := by positivity
  have hbig : (3 : ℤ) ^ (K0 + oVal a K0 b' (d + 1))
      ≤ |(cVal a K0 b (d + 1) : ℤ) - cVal a K0 b' (d + 1)| := by
    rw [hdiff, abs_mul, abs_of_pos hpos]
    nlinarith [hge, hpos]
  omega

/-- Depth-39 form for the line-nine root `K0 = 24` (any root value `a`,
in particular `a = 123808502879`): equal labels at depth `d ≤ 39`
force equal cylinder parameters. -/
theorem r_eq_of_label_eq_depth_le_39 (a : ℤ) (b b' : ℕ → Bool) (d : ℕ)
    (hd : 1 ≤ d) (hd39 : d ≤ 39)
    (hA : AVal a 24 b d = AVal a 24 b' d)
    (hK : 24 + oVal a 24 b d = 24 + oVal a 24 b' d) :
    rVal b d = rVal b' d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  apply r_eq_of_label_eq a 24 b b' e _ hA hK
  have h1 : (2 : ℕ) ^ e ≤ 2 ^ 38 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 : ℕ) ^ 38 < 3 ^ 24 := by norm_num
  omega

section Tiling

variable {α : Type*} (Cyl : ℕ → α → Set α) (Open : ℕ → α → Prop)
  (N T : Set α)

/-- Finite tiling: at some depth every open node lies in an isolating
cylinder of a tabulated point. -/
def Tiling : Prop :=
  ∃ D, ∀ y, Open D y → ∃ t ∈ T, Cyl D y ⊆ Cyl D t ∧ Cyl D t ∩ N ⊆ {t}

/-- No open cylinder at depth `D` is point-free (w.r.t. `N`). -/
def NoPointFree (D : ℕ) : Prop :=
  ∀ y, Open D y → ∃ x ∈ N, x ∈ Cyl D y

/-- Cylinders at depth `D` are coherent: a point determines its cylinder. -/
def Coherent (D : ℕ) : Prop :=
  ∀ y x, x ∈ Cyl D y → Cyl D y = Cyl D x

/-- Finite tiling iff `N = T`, given `T ⊆ N`, every point of `N` in an
open cylinder at every depth, and one good depth with no point-free
open cylinder, tabulated isolation, and cylinder coherence (the
compactness/heredity input, explicit). -/
theorem tiling_iff (hTN : T ⊆ N)
    (hNopen : ∀ x ∈ N, ∀ D, ∃ y, Open D y ∧ x ∈ Cyl D y)
    (hD : ∃ D, NoPointFree Cyl Open N D ∧
      (∀ t ∈ T, Cyl D t ∩ N ⊆ {t}) ∧ Coherent Cyl D) :
    Tiling Cyl Open N T ↔ N = T := by
  constructor
  · rintro ⟨D, htile⟩
    apply Set.Subset.antisymm _ hTN
    intro x hx
    obtain ⟨y, hyopen, hxy⟩ := hNopen x hx D
    obtain ⟨t, htT, hsub, hiso⟩ := htile y hyopen
    have hx' : x ∈ Cyl D t ∩ N := ⟨hsub hxy, hx⟩
    have : x = t := hiso hx'
    rw [this]; exact htT
  · intro hNT
    obtain ⟨D, hnpf, hiso, hcoh⟩ := hD
    refine ⟨D, fun y hyopen => ?_⟩
    obtain ⟨x, hxN, hxy⟩ := hnpf y hyopen
    have hxT : x ∈ T := hNT ▸ hxN
    exact ⟨x, hxT, (hcoh y x hxy).le, hiso x hxT⟩

/-- At a good depth, if `N = T` then every open cylinder is exactly the
cylinder of a tabulated point (no point-free open cylinder, and the
count of open cylinders is the tabulated count in cylinder terms). -/
theorem open_eq_tabulated_of_eq (hNT : N = T) {D : ℕ}
    (hnpf : NoPointFree Cyl Open N D) (hcoh : Coherent Cyl D)
    {y : α} (hyopen : Open D y) :
    ∃ t ∈ T, Cyl D y = Cyl D t := by
  obtain ⟨x, hxN, hxy⟩ := hnpf y hyopen
  exact ⟨x, hNT ▸ hxN, hcoh y x hxy⟩

end Tiling

#print axioms affine_formula
#print axioms c_bound
#print axioms c_eq_zero_of_o_eq_zero
#print axioms r_eq_of_label_eq
#print axioms r_eq_of_label_eq_depth_le_39
#print axioms tiling_iff
#print axioms open_eq_tabulated_of_eq

end RootFormInjectivityTiling
