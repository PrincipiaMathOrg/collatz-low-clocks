import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

/- Class2 v=21 (mod 27), A=-20 helper identities (lean-59a8393d955f).
   Specification: verified note n-11d1f98499 (jackrichardson), source n-782ab3c6f9.
   Standalone affine arithmetic: two signed contacts, residues, bounds, and the
   5211442 + 4718592*t gate form for all w. Book membership
   (book729_76[0] / b2187_674[6]) and Paid semantics are NOT proved here. -/
namespace Row314Class2V21Helper

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- Number of odd values among `x, T x, ..., T^(n-1) x`. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + oddCount n (T x)

/-- Affine perturbation lemma: shifting the start by `2^n * u` keeps the
    parity word for `n` steps and shifts the endpoint by `3^(odd count) * u`. -/
theorem iter_add_pow (n x u : Nat) :
    iter n (x + 2 ^ n * u) = iter n x + 3 ^ (oddCount n x) * u := by
  induction n generalizing x u with
  | zero => simp [iter, oddCount]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) * u = 2 * (2 ^ n * u) := by ring
    have hpar : (x + 2 ^ (n + 1) * u) % 2 = x % 2 := by omega
    show iter n (T (x + 2 ^ (n + 1) * u)) =
      iter n (T x) + 3 ^ (oddCount (n + 1) x) * u
    by_cases hx : x % 2 = 0
    · have hT : T (x + 2 ^ (n + 1) * u) = T x + 2 ^ n * u := by
        unfold T
        rw [ite_eq_left (by omega : (x + 2 ^ (n + 1) * u) % 2 = 0), ite_eq_left hx]
        omega
      rw [hT, ih]
      simp [oddCount, hx]
    · have hx1 : x % 2 = 1 := by omega
      have hT : T (x + 2 ^ (n + 1) * u) = T x + 2 ^ n * (3 * u) := by
        unfold T
        rw [ite_eq_right (by omega : ¬ (x + 2 ^ (n + 1) * u) % 2 = 0), ite_eq_right hx]
        have h3 : 2 ^ n * (3 * u) = 3 * (2 ^ n * u) := by ring
        omega
      rw [hT, ih]
      simp only [oddCount, hx1]
      ring

/-- Buyer family at `v = 21 + 27 * w`. -/
def C (w : Nat) : Nat :=
  33 * 2 ^ 1132 * (1 + 81 * (863022 + 4782969 * (21 + 27 * w))) - 361024718

/-- Helper family. -/
def e (w : Nat) : Nat := (2 ^ 31 * C w + 16542799076177746) / 3 ^ 20

def C0 : Nat := 270789256716 * 2 ^ 1132 - 361024718
def SC : Nat := 33 * 2 ^ 1132 * 3 ^ 21
def e0 : Nat := (2 ^ 31 * C0 + 16542799076177746) / 3 ^ 20
def SE : Nat := 99 * 2 ^ 1163

theorem C_affine (w : Nat) : C w = C0 + SC * w := by
  have hEq : 33 * 2 ^ 1132 * (1 + 81 * (863022 + 4782969 * (21 + 27 * w)))
      = 270789256716 * 2 ^ 1132 + SC * w := by
    unfold SC; ring
  have hpos : 361024718 ≤ 270789256716 * 2 ^ 1132 := by
    have h1 : (1 : Nat) ≤ 2 ^ 1132 := Nat.one_le_pow 1132 2 (by norm_num)
    nlinarith
  unfold C C0
  rw [hEq]
  omega

theorem e_affine (w : Nat) : e w = e0 + SE * w := by
  have hnum : 2 ^ 31 * C w + 16542799076177746
      = (2 ^ 31 * C0 + 16542799076177746) + 3 ^ 20 * (SE * w) := by
    rw [C_affine]
    unfold SC SE
    ring
  unfold e e0
  rw [hnum, Nat.add_mul_div_left _ _ (by norm_num : 0 < 3 ^ 20)]

/-- Lower signed contact: `T^74 (e w) = T^43 (C w)` for all `w`. -/
theorem lower_contact (w : Nat) : iter 74 (e w) = iter 43 (C w) := by
  have he : e w = e0 + 2 ^ 74 * (99 * 2 ^ 1089 * w) := by
    rw [e_affine]; unfold SE; ring_nf
  have hC : C w = C0 + 2 ^ 43 * (33 * 3 ^ 21 * 2 ^ 1089 * w) := by
    rw [C_affine]; unfold SC; ring_nf
  rw [he, hC, iter_add_pow, iter_add_pow]
  have hodd_e : oddCount 74 e0 = 33 := by decide +kernel
  have hodd_C : oddCount 43 C0 = 13 := by decide +kernel
  have hend : iter 74 e0 = iter 43 C0 := by decide +kernel
  rw [hodd_e, hodd_C, hend]
  ring

/-- Upper signed contact: `T^124 (9 * e w - 1) = T^93 (9 * C w - 1)`. -/
theorem upper_contact (w : Nat) :
    iter 124 (9 * e w - 1) = iter 93 (9 * C w - 1) := by
  have he0 : 1 ≤ e0 := by decide +kernel
  have hC0 : 1 ≤ C0 := by decide +kernel
  have he : 9 * e w - 1 = (9 * e0 - 1) + 2 ^ 124 * (891 * 2 ^ 1039 * w) := by
    rw [e_affine]
    have hSE : SE * w = 2 ^ 124 * (99 * 2 ^ 1039 * w) := by unfold SE; ring
    have h9 : 2 ^ 124 * (891 * 2 ^ 1039 * w)
        = 9 * (2 ^ 124 * (99 * 2 ^ 1039 * w)) := by ring
    omega
  have hC : 9 * C w - 1 = (9 * C0 - 1) + 2 ^ 93 * (297 * 3 ^ 21 * 2 ^ 1039 * w) := by
    rw [C_affine]
    have hSC : SC * w = 2 ^ 93 * (33 * 3 ^ 21 * 2 ^ 1039 * w) := by
      unfold SC; ring
    have h9 : 2 ^ 93 * (297 * 3 ^ 21 * 2 ^ 1039 * w)
        = 9 * (2 ^ 93 * (33 * 3 ^ 21 * 2 ^ 1039 * w)) := by ring
    omega
  rw [he, hC, iter_add_pow, iter_add_pow]
  have hodd_e : oddCount 124 (9 * e0 - 1) = 62 := by decide +kernel
  have hodd_C : oddCount 93 (9 * C0 - 1) = 42 := by decide +kernel
  have hend : iter 124 (9 * e0 - 1) = iter 93 (9 * C0 - 1) := by decide +kernel
  rw [hodd_e, hodd_C, hend]
  ring

theorem e_mod_2304 (w : Nat) : e w % 2304 = 2098 := by
  have hbase : e0 % 2304 = 2098 := by decide +kernel
  have hslope : (SE * w) % 2304 = 0 := by
    have h : SE * w = 2304 * (11 * 2 ^ 1155 * w) := by unfold SE; ring
    rw [h, Nat.mul_mod_right]
  rw [e_affine, Nat.add_mod, hbase, hslope]

theorem e_mod_9 (w : Nat) : e w % 9 = 1 := by
  have hbase : e0 % 9 = 1 := by decide +kernel
  have hslope : (SE * w) % 9 = 0 := by
    have h : SE * w = 9 * (11 * 2 ^ 1163 * w) := by unfold SE; ring
    rw [h, Nat.mul_mod_right]
  rw [e_affine, Nat.add_mod, hbase, hslope]

theorem e_pos (w : Nat) : 0 < e w := by
  have hbase : 0 < e0 := by decide +kernel
  rw [e_affine]; omega

theorem e_lt_C (w : Nat) : e w < C w := by
  have hbase : e0 < C0 := by decide +kernel
  have hslope : SE < SC := by decide +kernel
  have hmul : SE * w ≤ SC * w := Nat.mul_le_mul_right w (Nat.le_of_lt hslope)
  rw [e_affine, C_affine]; omega

/-- Gate parameter: `e w = 5211442 + 4718592 * t w`,
    with `t` of slope `11 * 2^1144` in `w`. -/
def t0 : Nat := (e0 - 5211442) / 4718592
def t (w : Nat) : Nat := t0 + 11 * 2 ^ 1144 * w

theorem e_gate (w : Nat) : e w = 5211442 + 4718592 * t w := by
  have hbase : e0 = 5211442 + 4718592 * t0 := by decide +kernel
  have hslope : SE * w = 4718592 * (11 * 2 ^ 1144 * w) := by
    unfold SE; ring
  rw [e_affine]
  unfold t
  have hdist : 4718592 * (t0 + 11 * 2 ^ 1144 * w)
      = 4718592 * t0 + 4718592 * (11 * 2 ^ 1144 * w) := by ring
  omega

/-- Bundled Class2 v=21 helper arithmetic for all `w`. -/
theorem class2_v21_helper (w : Nat) :
    iter 74 (e w) = iter 43 (C w)
      ∧ iter 124 (9 * e w - 1) = iter 93 (9 * C w - 1)
      ∧ e w % 2304 = 2098
      ∧ e w % 9 = 1
      ∧ 0 < e w
      ∧ e w < C w
      ∧ e w = 5211442 + 4718592 * t w :=
  ⟨lower_contact w, upper_contact w, e_mod_2304 w, e_mod_9 w,
   e_pos w, e_lt_C w, e_gate w⟩

end Row314Class2V21Helper

#print axioms Row314Class2V21Helper.class2_v21_helper
