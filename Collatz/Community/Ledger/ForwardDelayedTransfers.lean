import Collatz.Community.Ledger.ForwardOnE

/-!
# Delayed strong-induction transfers on `Forward` and an infinite branching family intersecting `E`

`ForwardOnE.collatz_iff_forward_on_E` reduces the Collatz conjecture to the directed rule
`Forward ReachesOne` (`ReachesOne (4*u-1) → ReachesOne (64*u-1)`) on the residual set
`E = {u > 0 : 3 ∤ u ∧ ∀ t, T^[t+2] (4*u-1) ≠ T^[t+6] (64*u-1)}`.

Note `n-cbec0d2b1d` (Section 4) examined simultaneous strong-induction returns `F(u) ↔ F(v)` to
`(4, 80)` and found none below depth 28 (total measure `6.1e-7` through depth 31). Here we
introduce **delayed (asynchronous) strong-induction transfers**: class-wide affine identities
`T^[a] (4*u-1) = T^[b] (4*v-1)` and `T^[c] (64*u-1) = T^[d] (64*v-1)` with `0 < v < u`, where
one arm hits a forced prefix of `v` while the other arm merges with `v`'s corresponding arm later.

Main results (all sorry-free, standard axioms only):

* `DFCert`, `DFCert.transfer`: kernel-checkable certificate structure for a class-wide delayed
  strong-induction transfer on `u ≡ u0 (mod 2^e)` with `v = v0 + vA * t < u`, giving
  `(P (4*u-1) → P (64*u-1)) ↔ (P (4*v-1) → P (64*v-1))` for every shortcut-invariant `P`.
* `certs`, `certs_valid`: all 58 minimal 1-jump delayed transfer classes at depth `e ≤ 16`
  (disjoint from the 56 plain offset-4 merger classes at `e ≤ 16`; exact 2-adic measure
  `83/65536 = 0.1266%`, bringing combined depth-16 coverage from `0.1343%` to `0.2609%`).
* `ParametricDelayed`, `parametric_delayed_residue`, `parametric_delayed_disjoint`,
  `parametric_delayed_transfer`: an explicit **exponentially branching infinite family**
  (`∀ w : List Bool`) of pairwise disjoint delayed strong-induction transfer classes on the
  `u ≡ 13 (mod 16)` jump (`v = (3*u+1)/8 < u`) via two independent self-loops on the invariant
  line `(y, 3*y+13)` (length 7 at `y ≡ 54 mod 128`, length 9 at `y ≡ 187 mod 512`), yielding a
  full residue class `u ≡ u0(w) (mod 2^(9 + wordLen w))` for every finite binary word `w`.
* `forward_iff_on_E_off_delayed`, `collatz_iff_forward_on_E_off_delayed`: strong induction on `u`
  restricts `Forward` to `E` minus both `CoveredDelayed certs` and `⋃ w, ParametricDelayed w`.
* `delayed_strictly_shrinks_E` (`u = 611`), `parametric_strictly_shrinks_E` (`u = 27341`):
  kernel-verified witnesses showing that both the finite delayed list and the branching parametric
  family genuinely remove elements of `ForwardOnE.E` (impossible for plain offset-4 mergers).

This file proves no open step; it shrinks the source set of `ForwardOnE.collatz_iff_forward_on_E`,
which feeds `CollatzConjecture.collatz_conjecture` and hence `noDivergentOrbit` and
`noNontrivialCycle` via `Collatz/Reduction.lean`.
-/

namespace CollatzConjecture.ForwardDelayedTransfers

open DirectedFourTowerGap (Forward)

/-! ### Part 1: Delayed strong-induction transfer certificates (`DFCert`) -/

/-- A class-wide delayed strong-induction transfer on `u = u0 + 2^e * t` to `v = v0 + vA * t < u`:
`T^[a] (4*u-1) = T^[b] (4*v-1)` and `T^[c] (64*u-1) = T^[d] (64*v-1)` for all `t : ℕ`. -/
structure DFCert where
  u0 : ℕ
  e : ℕ
  v0 : ℕ
  vA : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def DFCert.Valid (C : DFCert) : Prop :=
  0 < C.u0 ∧ C.u0 < 2 ^ C.e ∧
  0 < C.v0 ∧ C.v0 < C.u0 ∧ C.vA ≤ 2 ^ C.e ∧
  2 ^ C.a ∣ 4 * 2 ^ C.e ∧
  2 ^ C.b ∣ 4 * C.vA ∧
  2 ^ C.c ∣ 64 * 2 ^ C.e ∧
  2 ^ C.d ∣ 64 * C.vA ∧
  shortcutStep^[C.a] (4 * C.u0 - 1) = shortcutStep^[C.b] (4 * C.v0 - 1) ∧
  shortcutSlope C.a (4 * C.u0 - 1) * (4 * 2 ^ C.e / 2 ^ C.a) =
    shortcutSlope C.b (4 * C.v0 - 1) * (4 * C.vA / 2 ^ C.b) ∧
  shortcutStep^[C.c] (64 * C.u0 - 1) = shortcutStep^[C.d] (64 * C.v0 - 1) ∧
  shortcutSlope C.c (64 * C.u0 - 1) * (64 * 2 ^ C.e / 2 ^ C.c) =
    shortcutSlope C.d (64 * C.v0 - 1) * (64 * C.vA / 2 ^ C.d)

instance (C : DFCert) : Decidable C.Valid := by
  unfold DFCert.Valid
  infer_instance

private theorem mul_add_sub_one {c a b t : ℕ} (ha : 0 < a) (hc : 0 < c) :
    c * (a + b * t) - 1 = (c * a - 1) + (c * b) * t := by
  have hca : 1 ≤ c * a := Nat.mul_pos hc ha
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.sub_add_comm hca]

private theorem arm_eq_of_div {k1 k2 x0 y0 s1 s2 t : ℕ}
    (hd1 : 2 ^ k1 ∣ s1) (hd2 : 2 ^ k2 ∣ s2)
    (hhit : shortcutStep^[k1] x0 = shortcutStep^[k2] y0)
    (hslope : shortcutSlope k1 x0 * (s1 / 2 ^ k1) = shortcutSlope k2 y0 * (s2 / 2 ^ k2)) :
    shortcutStep^[k1] (x0 + s1 * t) = shortcutStep^[k2] (y0 + s2 * t) := by
  have e1 : x0 + s1 * t = x0 + 2 ^ k1 * ((s1 / 2 ^ k1) * t) := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd1]
  have e2 : y0 + s2 * t = y0 + 2 ^ k2 * ((s2 / 2 ^ k2) * t) := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd2]
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow, hhit,
    ← Nat.mul_assoc, ← Nat.mul_assoc, hslope]

/-- Exact affine identities for a valid `DFCert`. -/
theorem DFCert.meets (C : DFCert) (hv : C.Valid) (t : ℕ) :
    let u := C.u0 + 2 ^ C.e * t
    let v := C.v0 + C.vA * t
    0 < v ∧ v < u ∧
      shortcutStep^[C.a] (4 * u - 1) = shortcutStep^[C.b] (4 * v - 1) ∧
      shortcutStep^[C.c] (64 * u - 1) = shortcutStep^[C.d] (64 * v - 1) := by
  obtain ⟨hu0, _, hv0, hv0u, hvA, hda, hdb, hdc, hdd, hhit1, hslope1, hhit2, hslope2⟩ := hv
  dsimp only
  refine ⟨by omega, Nat.add_lt_add_of_lt_of_le hv0u (Nat.mul_le_mul_right t hvA), ?_, ?_⟩
  · rw [mul_add_sub_one hu0 (by norm_num), mul_add_sub_one hv0 (by norm_num)]
    exact arm_eq_of_div hda hdb hhit1 hslope1
  · rw [mul_add_sub_one hu0 (by norm_num), mul_add_sub_one hv0 (by norm_num)]
    exact arm_eq_of_div hdc hdd hhit2 hslope2

/-- For every shortcut-invariant `P`, a valid `DFCert` transfers `Forward` at `u` to a strictly
smaller `v < u`, in both directions. -/
theorem DFCert.transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (C : DFCert) (hv : C.Valid) (t : ℕ) :
    let u := C.u0 + 2 ^ C.e * t
    let v := C.v0 + C.vA * t
    0 < v ∧ v < u ∧ ((P (4 * u - 1) → P (64 * u - 1)) ↔ (P (4 * v - 1) → P (64 * v - 1))) := by
  obtain ⟨hvpos, hvlt, hm1, hm2⟩ := C.meets hv t
  have label := OneFamilyChainEndToEnd.label_iterate inv
  have h1 : P (4 * (C.u0 + 2 ^ C.e * t) - 1) ↔ P (4 * (C.v0 + C.vA * t) - 1) :=
    (label C.a _).trans (hm1 ▸ (label C.b _).symm)
  have h2 : P (64 * (C.u0 + 2 ^ C.e * t) - 1) ↔ P (64 * (C.v0 + C.vA * t) - 1) :=
    (label C.c _).trans (hm2 ▸ (label C.d _).symm)
  exact ⟨hvpos, hvlt, by rw [h1, h2]⟩

/-- `u` lies in one of the listed delayed strong-induction transfer classes. -/
def CoveredDelayed (cs : List DFCert) (u : ℕ) : Prop :=
  ∃ C ∈ cs, u % 2 ^ C.e = C.u0

theorem transfer_of_coveredDelayed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cs : List DFCert} (valid : ∀ C ∈ cs, C.Valid) {u : ℕ} (cov : CoveredDelayed cs u) :
    ∃ v, 0 < v ∧ v < u ∧ ((P (4 * u - 1) → P (64 * u - 1)) ↔ (P (4 * v - 1) → P (64 * v - 1))) := by
  obtain ⟨C, mem, hu⟩ := cov
  have eu : u = C.u0 + 2 ^ C.e * (u / 2 ^ C.e) := by
    rw [← hu]; exact (Nat.mod_add_div u (2 ^ C.e)).symm
  rw [eu]
  exact ⟨C.v0 + C.vA * (u / 2 ^ C.e), C.transfer inv (valid C mem) (u / 2 ^ C.e)⟩

theorem valid_append {l1 l2 : List DFCert}
    (h1 : ∀ C ∈ l1, C.Valid) (h2 : ∀ C ∈ l2, C.Valid) :
    ∀ C ∈ l1 ++ l2, C.Valid :=
  fun C h => (List.mem_append.mp h).elim (h1 C) (h2 C)

/-- The 17 minimal 1-jump delayed strong-induction transfer classes with `e ≤ 15`. -/
def certs0 : List DFCert := [
  ⟨611, 14, 145, 3888, 16, 6, 12, 2⟩,
  ⟨1833, 14, 145, 1296, 16, 6, 12, 2⟩,
  ⟨4189, 14, 1571, 6144, 4, 1, 20, 17⟩,
  ⟨10957, 14, 4109, 6144, 4, 1, 20, 17⟩,
  ⟨1222, 15, 145, 3888, 17, 6, 13, 2⟩,
  ⟨4253, 15, 1595, 12288, 4, 1, 21, 18⟩,
  ⟨4707, 15, 1117, 7776, 17, 7, 12, 2⟩,
  ⟨10429, 15, 3911, 12288, 4, 1, 21, 18⟩,
  ⟨10717, 15, 4019, 12288, 4, 1, 21, 18⟩,
  ⟨11330, 15, 4033, 11664, 17, 6, 13, 2⟩,
  ⟨13021, 15, 4883, 12288, 4, 1, 21, 18⟩,
  ⟨14121, 15, 1117, 2592, 17, 7, 12, 2⟩,
  ⟨16477, 15, 6179, 12288, 4, 1, 21, 18⟩,
  ⟨23709, 15, 8891, 12288, 4, 1, 21, 18⟩,
  ⟨23741, 15, 8903, 12288, 4, 1, 21, 18⟩,
  ⟨24638, 15, 13859, 18432, 5, 1, 21, 17⟩,
  ⟨29150, 15, 16397, 18432, 5, 1, 21, 17⟩]

theorem certs0_valid : ∀ C ∈ certs0, C.Valid := by decide +kernel

/-- First half (21 classes) of the minimal `e = 16` delayed transfer classes. -/
def certs1 : List DFCert := [
  ⟨125, 16, 89, 46656, 18, 8, 11, 1⟩,
  ⟨977, 16, 275, 18432, 5, 0, 22, 17⟩,
  ⟨3138, 16, 1117, 23328, 18, 7, 13, 2⟩,
  ⟨3881, 16, 307, 5184, 18, 8, 12, 2⟩,
  ⟨8259, 16, 2323, 18432, 6, 1, 22, 17⟩,
  ⟨9414, 16, 1117, 7776, 18, 7, 13, 2⟩,
  ⟨9987, 16, 2809, 18432, 6, 1, 22, 17⟩,
  ⟨15806, 16, 8891, 36864, 5, 1, 22, 18⟩,
  ⟨17181, 16, 6443, 24576, 4, 1, 22, 19⟩,
  ⟨17373, 16, 6515, 24576, 4, 1, 22, 19⟩,
  ⟨18909, 16, 7091, 24576, 4, 1, 22, 19⟩,
  ⟨21213, 16, 7955, 24576, 4, 1, 22, 19⟩,
  ⟨22171, 16, 18707, 55296, 5, 0, 22, 17⟩,
  ⟨22660, 16, 4033, 11664, 18, 6, 14, 2⟩,
  ⟨23139, 16, 5491, 15552, 18, 8, 12, 2⟩,
  ⟨24669, 16, 9251, 24576, 4, 1, 22, 19⟩,
  ⟨24777, 16, 2323, 6144, 6, 1, 22, 17⟩,
  ⟨28798, 16, 16199, 36864, 5, 1, 22, 18⟩,
  ⟨28990, 16, 16307, 36864, 5, 1, 22, 18⟩,
  ⟨29961, 16, 2809, 6144, 6, 1, 22, 17⟩,
  ⟨30526, 16, 17171, 36864, 5, 1, 22, 18⟩]

theorem certs1_valid : ∀ C ∈ certs1, C.Valid := by decide +kernel

/-- Second half (20 classes) of the minimal `e = 16` delayed transfer classes. -/
def certs2 : List DFCert := [
  ⟨31901, 16, 11963, 24576, 4, 1, 22, 19⟩,
  ⟨32830, 16, 18467, 36864, 5, 1, 22, 18⟩,
  ⟨34819, 16, 9793, 18432, 6, 1, 22, 17⟩,
  ⟨36669, 16, 13751, 24576, 4, 1, 22, 19⟩,
  ⟨38921, 16, 3649, 6144, 6, 1, 22, 17⟩,
  ⟨41325, 16, 15497, 24576, 4, 1, 22, 19⟩,
  ⟨41891, 16, 17673, 27648, 6, 0, 22, 16⟩,
  ⟨46526, 16, 26171, 36864, 5, 1, 22, 18⟩,
  ⟨51244, 16, 27361, 34992, 18, 6, 14, 2⟩,
  ⟨51337, 16, 4813, 6144, 6, 1, 22, 17⟩,
  ⟨51389, 16, 19271, 24576, 4, 1, 22, 19⟩,
  ⟨53965, 16, 20237, 24576, 4, 1, 22, 19⟩,
  ⟨55081, 16, 4357, 5184, 18, 8, 12, 2⟩,
  ⟨55389, 16, 20771, 24576, 4, 1, 22, 19⟩,
  ⟨59518, 16, 33479, 36864, 5, 1, 22, 18⟩,
  ⟨60116, 16, 50723, 55296, 6, 1, 22, 17⟩,
  ⟨60137, 16, 8457, 9216, 6, 0, 22, 16⟩,
  ⟨60803, 16, 17101, 18432, 6, 1, 22, 17⟩,
  ⟨62051, 16, 14725, 15552, 18, 8, 12, 2⟩,
  ⟨63124, 16, 53261, 55296, 6, 1, 22, 17⟩]

theorem certs2_valid : ∀ C ∈ certs2, C.Valid := by decide +kernel

/-- All 58 minimal 1-jump delayed strong-induction transfer classes with `e ≤ 16`. -/
def certs : List DFCert := certs0 ++ certs1 ++ certs2

theorem certs_valid : ∀ C ∈ certs, C.Valid :=
  valid_append (valid_append certs0_valid certs1_valid) certs2_valid

/-! ### Part 2: Exponentially branching infinite family (`∀ w : List Bool`) on `(y, 3*y+13)` -/

private theorem mod_two_pow_succ_cases (x k : ℕ) :
    x % 2 ^ (k + 1) = x % 2 ^ k ∨ x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k := by
  have hq : x % (2 ^ k * 2) / 2 ^ k = x / 2 ^ k % 2 := Nat.mod_mul_right_div_self x (2 ^ k) 2
  have hm : x % (2 ^ k * 2) % 2 ^ k = x % 2 ^ k := Nat.mod_mod_of_dvd x (dvd_mul_right (2 ^ k) 2)
  have hdiv : x % (2 ^ k * 2) = x % (2 ^ k * 2) % 2 ^ k + 2 ^ k * (x % (2 ^ k * 2) / 2 ^ k) :=
    (Nat.mod_add_div (x % (2 ^ k * 2)) (2 ^ k)).symm
  rw [hm, hq, ← pow_succ] at hdiv
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h0 | h0
  · left; rw [hdiv, h0, Nat.mul_zero, Nat.add_zero]
  · right; rw [hdiv, h0, Nat.mul_one]

/-- For every odd `a`, multiplication by `a` is surjective mod `2^k`. -/
private theorem exists_mul_mod_two_pow {a : ℕ} (ha : a % 2 = 1) (k r : ℕ) :
    ∃ s < 2 ^ k, (a * s) % 2 ^ k = r % 2 ^ k := by
  induction k with
  | zero => exact ⟨0, by norm_num, by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨s, hs, hmod⟩ := ih
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    by_cases heq : (a * s) % 2 ^ (k + 1) = r % 2 ^ (k + 1)
    · exact ⟨s, by omega, heq⟩
    · refine ⟨s + 2 ^ k, by omega, ?_⟩
      have h1 := mod_two_pow_succ_cases (a * s) k
      have h2 := mod_two_pow_succ_cases r k
      have ha2 : a * (s + 2 ^ k) = a * s + 2 ^ k + 2 ^ (k + 1) * (a / 2) := by
        have : a = 2 * (a / 2) + 1 := by omega
        calc a * (s + 2 ^ k) = a * s + (2 * (a / 2) + 1) * 2 ^ k := by
              rw [Nat.mul_add]; conv_rhs => rw [← this]
          _ = a * s + 2 ^ k + 2 * 2 ^ k * (a / 2) := by ring
          _ = a * s + 2 ^ k + 2 ^ (k + 1) * (a / 2) := by rw [hpow]
      rw [ha2, Nat.add_mul_mod_self_left]
      have hlt1 : (a * s) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      rw [Nat.add_mod]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; exact heq (by omega)
      · rw [h1, Nat.mod_eq_of_lt (show 2 ^ k < 2 ^ (k + 1) by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [h1, Nat.mod_eq_of_lt (show 2 ^ k < 2 ^ (k + 1) by omega)]
        have : (a * s) % 2 ^ k + 2 ^ k + 2 ^ k = (a * s) % 2 ^ k + 2 ^ (k + 1) * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · exfalso; exact heq (by omega)

/-- Exact lower-arm 4-step jump on `u = 16*m + 13` to `v = 6*m + 5 < u`. -/
theorem jump_lower (m : ℕ) :
    shortcutStep^[4] (4 * (16 * m + 13) - 1) = shortcutStep^[1] (4 * (6 * m + 5) - 1) := by
  have e1 : 4 * (16 * m + 13) - 1 = 51 + 2 ^ 4 * (4 * m) := by omega
  have e2 : 4 * (6 * m + 5) - 1 = 19 + 2 ^ 1 * (12 * m) := by omega
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[4] 51 = 29 by decide,
    show shortcutSlope 4 51 = 9 by decide,
    show shortcutStep^[1] 19 = 29 by decide,
    show shortcutSlope 1 19 = 3 by decide]
  ring

/-- 15-step / 12-step prefix landing the two upper arms on the invariant line `(y, 3*y + 13)`. -/
theorem prefix_line (r : ℕ) :
    shortcutStep^[15] (64 * (512 * r + 205) - 1) = 6561 * r + 2627 ∧
      shortcutStep^[12] (64 * (192 * r + 77) - 1) = 3 * (6561 * r + 2627) + 13 := by
  constructor
  · rw [show 64 * (512 * r + 205) - 1 = 13119 + 2 ^ 15 * r by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[15] 13119 = 2627 by decide,
      show shortcutSlope 15 13119 = 6561 by decide]
    ring
  · rw [show 64 * (192 * r + 77) - 1 = 4927 + 2 ^ 12 * (3 * r) by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[12] 4927 = 7894 by decide,
      show shortcutSlope 12 4927 = 6561 by decide]
    ring

/-- First self-loop (length 7) on `(y, 3*y + 13)` at `y = 128*s + 54`. -/
theorem line_loop_false (s : ℕ) :
    shortcutStep^[7] (128 * s + 54) = 243 * s + 107 ∧
      shortcutStep^[7] (3 * (128 * s + 54) + 13) = 3 * (243 * s + 107) + 13 := by
  constructor
  · rw [show 128 * s + 54 = 54 + 2 ^ 7 * s by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[7] 54 = 107 by decide,
      show shortcutSlope 7 54 = 243 by decide]
    ring
  · rw [show 3 * (128 * s + 54) + 13 = 175 + 2 ^ 7 * (3 * s) by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[7] 175 = 334 by decide,
      show shortcutSlope 7 175 = 243 by decide]
    ring

/-- Second independent self-loop (length 9) on `(y, 3*y + 13)` at `y = 512*s + 187`. -/
theorem line_loop_true (s : ℕ) :
    shortcutStep^[9] (512 * s + 187) = 729 * s + 269 ∧
      shortcutStep^[9] (3 * (512 * s + 187) + 13) = 3 * (729 * s + 269) + 13 := by
  constructor
  · rw [show 512 * s + 187 = 187 + 2 ^ 9 * s by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[9] 187 = 269 by decide,
      show shortcutSlope 9 187 = 729 by decide]
    ring
  · rw [show 3 * (512 * s + 187) + 13 = 574 + 2 ^ 9 * (3 * s) by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[9] 574 = 820 by decide,
      show shortcutSlope 9 574 = 729 by decide]
    ring

/-- The 5-step exact merger exit from the line `(y, 3*y + 13)` at `y = 32*s + 24`. -/
theorem line_exit (s : ℕ) :
    shortcutStep^[5] (32 * s + 24) = 9 * s + 8 ∧
      shortcutStep^[5] (3 * (32 * s + 24) + 13) = 9 * s + 8 := by
  constructor
  · rw [show 32 * s + 24 = 24 + 2 ^ 5 * s by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[5] 24 = 8 by decide,
      show shortcutSlope 5 24 = 9 by decide]
    ring
  · rw [show 3 * (32 * s + 24) + 13 = 85 + 2 ^ 5 * (3 * s) by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[5] 85 = 8 by decide,
      show shortcutSlope 5 85 = 3 by decide]
    ring

/-- Number of steps from the invariant line `(y, 3*y + 13)` to the merger for word `w`. -/
def wordLen : List Bool → ℕ
  | [] => 5
  | false :: w => 7 + wordLen w
  | true :: w => 9 + wordLen w

/-- Recursive membership in the branching merger tree on the invariant line `(y, 3*y + 13)`. -/
def LineMerge : List Bool → ℕ → Prop
  | [], y => y % 32 = 24
  | false :: w, y => y % 128 = 54 ∧ LineMerge w (shortcutStep^[7] y)
  | true :: w, y => y % 512 = 187 ∧ LineMerge w (shortcutStep^[9] y)

theorem lineMerge_meets (w : List Bool) :
    ∀ y, LineMerge w y → shortcutStep^[wordLen w] y = shortcutStep^[wordLen w] (3 * y + 13) := by
  induction w with
  | nil =>
    intro y hy
    dsimp [LineMerge, wordLen] at hy ⊢
    have ey : y = 32 * (y / 32) + 24 := by omega
    rw [ey]
    exact (line_exit (y / 32)).1.trans (line_exit (y / 32)).2.symm
  | cons b w ih =>
    cases b with
    | false =>
      intro y ⟨hy, hnext⟩
      have ey : y = 128 * (y / 128) + 54 := by omega
      have hstep : wordLen (false :: w) = wordLen w + 7 := by dsimp [wordLen]; omega
      rw [hstep, Function.iterate_add_apply shortcutStep (wordLen w) 7,
        Function.iterate_add_apply shortcutStep (wordLen w) 7]
      have hL := line_loop_false (y / 128)
      rw [← ey] at hL
      rw [hL.2, ← hL.1]
      exact ih (shortcutStep^[7] y) hnext
    | true =>
      intro y ⟨hy, hnext⟩
      have ey : y = 512 * (y / 512) + 187 := by omega
      have hstep : wordLen (true :: w) = wordLen w + 9 := by dsimp [wordLen]; omega
      rw [hstep, Function.iterate_add_apply shortcutStep (wordLen w) 9,
        Function.iterate_add_apply shortcutStep (wordLen w) 9]
      have hL := line_loop_true (y / 512)
      rw [← ey] at hL
      rw [hL.2, ← hL.1]
      exact ih (shortcutStep^[9] y) hnext

/-- Distinct binary words `w1 ≠ w2` give pairwise disjoint `LineMerge` sets (the three branches
separate mod 32 as `24`, `22`, `27`). -/
theorem lineMerge_disjoint : ∀ w1 w2 y, w1 ≠ w2 → ¬ (LineMerge w1 y ∧ LineMerge w2 y) := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 y hne ⟨h1, h2⟩
    cases w2 with
    | nil => exact hne rfl
    | cons b w2 =>
      cases b <;> (dsimp [LineMerge] at h1 h2; omega)
  | cons b1 w1 ih =>
    intro w2 y hne ⟨h1, h2⟩
    cases w2 with
    | nil =>
      cases b1 <;> (dsimp [LineMerge] at h1 h2; omega)
    | cons b2 w2 =>
      cases b1 <;> cases b2
      · have hne' : w1 ≠ w2 := fun h => hne (by rw [h])
        exact ih w2 (shortcutStep^[7] y) hne' ⟨h1.2, h2.2⟩
      · dsimp [LineMerge] at h1 h2; omega
      · dsimp [LineMerge] at h1 h2; omega
      · have hne' : w1 ≠ w2 := fun h => hne (by rw [h])
        exact ih w2 (shortcutStep^[9] y) hne' ⟨h1.2, h2.2⟩

private theorem affine_mod_lift {slopeC offC a k : ℕ}
    (hodd : slopeC % 2 = 1) (ha : a < 2 ^ k) :
    ∃ s0 < 2 ^ k, ∀ s, s % 2 ^ k = s0 → (slopeC * s + offC) % 2 ^ k = a := by
  obtain ⟨s0, hs0, hm⟩ := exists_mul_mod_two_pow hodd k (a + 2 ^ k * offC - offC)
  refine ⟨s0, hs0, fun s hs => ?_⟩
  have hmul : (slopeC * s) % 2 ^ k = (slopeC * s0) % 2 ^ k := by
    rw [Nat.mul_mod, hs]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt hs0]
  have hsub : (a + 2 ^ k * offC - offC) + offC = a + 2 ^ k * offC := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have : offC ≤ 2 ^ k * offC := Nat.le_mul_of_pos_left offC this
    omega
  rw [Nat.add_mod, hmul, hm, ← Nat.add_mod, hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-- For every finite binary word `w : List Bool`, `LineMerge w` contains a complete residue class
mod `2^(wordLen w)`. -/
theorem lineMerge_residue (w : List Bool) :
    ∃ a < 2 ^ wordLen w, ∀ y, y % 2 ^ wordLen w = a → LineMerge w y := by
  induction w with
  | nil =>
    refine ⟨24, by dsimp [wordLen]; norm_num, fun y hy => ?_⟩
    simpa [LineMerge, wordLen] using hy
  | cons b w ih =>
    obtain ⟨a, ha, hmem⟩ := ih
    set k := wordLen w
    cases b with
    | false =>
      obtain ⟨s0, hs0, hlin⟩ := affine_mod_lift (slopeC := 243) (offC := 107) (by decide) ha
      have hpow : 2 ^ wordLen (false :: w) = 128 * 2 ^ k := by
        change 2 ^ (7 + k) = 128 * 2 ^ k; rw [pow_add]; norm_num
      refine ⟨128 * s0 + 54, by rw [hpow]; omega, fun y hy => ?_⟩
      have hy128 : y % 128 = 54 := by
        have h1 : y % 128 = (y % (128 * 2 ^ k)) % 128 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 128 (2 ^ k))]
        rw [h1, ← hpow, hy]; omega
      refine ⟨hy128, ?_⟩
      have hy_eq : y = 128 * (y / 128) + 54 := by omega
      have hs_mod : (y / 128) % 2 ^ k = s0 := by
        have hdiv : y % (128 * 2 ^ k) = 128 * s0 + 54 := by rwa [← hpow]
        have hq := Nat.mod_mul_right_div_self y 128 (2 ^ k)
        rw [hdiv] at hq
        omega
      have hT7 : shortcutStep^[7] y = 243 * (y / 128) + 107 := by
        conv_lhs => rw [hy_eq]
        exact (line_loop_false (y / 128)).1
      exact hmem _ (hT7 ▸ hlin _ hs_mod)
    | true =>
      obtain ⟨s0, hs0, hlin⟩ := affine_mod_lift (slopeC := 729) (offC := 269) (by decide) ha
      have hpow : 2 ^ wordLen (true :: w) = 512 * 2 ^ k := by
        change 2 ^ (9 + k) = 512 * 2 ^ k; rw [pow_add]; norm_num
      refine ⟨512 * s0 + 187, by rw [hpow]; omega, fun y hy => ?_⟩
      have hy512 : y % 512 = 187 := by
        have h1 : y % 512 = (y % (512 * 2 ^ k)) % 512 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 512 (2 ^ k))]
        rw [h1, ← hpow, hy]; omega
      refine ⟨hy512, ?_⟩
      have hy_eq : y = 512 * (y / 512) + 187 := by omega
      have hs_mod : (y / 512) % 2 ^ k = s0 := by
        have hdiv : y % (512 * 2 ^ k) = 512 * s0 + 187 := by rwa [← hpow]
        have hq := Nat.mod_mul_right_div_self y 512 (2 ^ k)
        rw [hdiv] at hq
        omega
      have hT9 : shortcutStep^[9] y = 729 * (y / 512) + 269 := by
        conv_lhs => rw [hy_eq]
        exact (line_loop_true (y / 512)).1
      exact hmem _ (hT9 ▸ hlin _ hs_mod)

/-- Membership in the `w`-th delayed strong-induction transfer class on `u ≡ 205 (mod 512)`. -/
def ParametricDelayed (w : List Bool) (u : ℕ) : Prop :=
  u % 512 = 205 ∧ LineMerge w (6561 * (u / 512) + 2627)

/-- Distinct binary words `w1 ≠ w2` give pairwise disjoint `ParametricDelayed` classes. -/
theorem parametric_delayed_disjoint {w1 w2 : List Bool} (hne : w1 ≠ w2) (u : ℕ) :
    ¬ (ParametricDelayed w1 u ∧ ParametricDelayed w2 u) := fun ⟨h1, h2⟩ =>
  lineMerge_disjoint w1 w2 (6561 * (u / 512) + 2627) hne ⟨h1.2, h2.2⟩

/-- Every member of `ParametricDelayed w` satisfies the exact delayed strong-induction transfer
to `v = 192 * (u / 512) + 77 < u` at clocks `(4, 1)` and `(15 + wordLen w, 12 + wordLen w)`. -/
theorem parametric_delayed_meets (w : List Bool) (u : ℕ) (h : ParametricDelayed w u) :
    let v := 192 * (u / 512) + 77
    0 < v ∧ v < u ∧
      shortcutStep^[4] (4 * u - 1) = shortcutStep^[1] (4 * v - 1) ∧
      shortcutStep^[15 + wordLen w] (64 * u - 1) = shortcutStep^[12 + wordLen w] (64 * v - 1) := by
  obtain ⟨hu512, hlm⟩ := h
  set r := u / 512
  have eu : u = 512 * r + 205 := by omega
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have e1 : 512 * r + 205 = 16 * (32 * r + 12) + 13 := by ring
    have e2 : 192 * r + 77 = 6 * (32 * r + 12) + 5 := by ring
    rw [eu, e1, e2]
    exact jump_lower (32 * r + 12)
  · have hp := prefix_line r
    have h15 : 15 + wordLen w = wordLen w + 15 := by omega
    have h12 : 12 + wordLen w = wordLen w + 12 := by omega
    rw [eu, h15, h12,
      Function.iterate_add_apply shortcutStep (wordLen w) 15,
      Function.iterate_add_apply shortcutStep (wordLen w) 12,
      hp.1, hp.2]
    exact lineMerge_meets w (6561 * r + 2627) hlm

/-- Every finite binary word `w : List Bool` yields a complete residue class
`u ≡ u0 (mod 2^(9 + wordLen w))` inside `ParametricDelayed w`. -/
theorem parametric_delayed_residue (w : List Bool) :
    ∃ u0 < 2 ^ (9 + wordLen w), 0 < u0 ∧
      ∀ t, ParametricDelayed w (u0 + 2 ^ (9 + wordLen w) * t) := by
  obtain ⟨a, ha, hmem⟩ := lineMerge_residue w
  set k := wordLen w
  obtain ⟨r0, hr0, hlin⟩ := affine_mod_lift (slopeC := 6561) (offC := 2627) (by decide) ha
  have hpow : 2 ^ (9 + k) = 512 * 2 ^ k := by rw [pow_add]; norm_num
  refine ⟨512 * r0 + 205, by rw [hpow]; omega, by omega, fun t => ?_⟩
  have eform : 512 * r0 + 205 + 2 ^ (9 + k) * t = 512 * (r0 + 2 ^ k * t) + 205 := by
    rw [hpow]; ring
  have hdiv : (512 * r0 + 205 + 2 ^ (9 + k) * t) / 512 = r0 + 2 ^ k * t := by
    rw [eform]; omega
  have hmod : (512 * r0 + 205 + 2 ^ (9 + k) * t) % 512 = 205 := by
    rw [eform]; omega
  refine ⟨hmod, ?_⟩
  rw [hdiv]
  apply hmem
  apply hlin
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]

/-- For every shortcut-invariant `P`, every member of `ParametricDelayed w` transfers `Forward`
to a strictly smaller `v < u`. -/
theorem parametric_delayed_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (w : List Bool) (u : ℕ) (h : ParametricDelayed w u) :
    ∃ v, 0 < v ∧ v < u ∧ ((P (4 * u - 1) → P (64 * u - 1)) ↔ (P (4 * v - 1) → P (64 * v - 1))) := by
  obtain ⟨hvpos, hvlt, hm1, hm2⟩ := parametric_delayed_meets w u h
  have label := OneFamilyChainEndToEnd.label_iterate inv
  have h1 : P (4 * u - 1) ↔ P (4 * (192 * (u / 512) + 77) - 1) :=
    (label 4 _).trans (hm1 ▸ (label 1 _).symm)
  have h2 : P (64 * u - 1) ↔ P (64 * (192 * (u / 512) + 77) - 1) :=
    (label (15 + wordLen w) _).trans (hm2 ▸ (label (12 + wordLen w) _).symm)
  exact ⟨192 * (u / 512) + 77, hvpos, hvlt, by rw [h1, h2]⟩

/-! ### Part 3: Strong-induction reduction of `Forward` and `Collatz` off delayed transfers -/

/-- **`Forward` only needs `u ∈ E` outside the finite delayed classes and the branching
parametric family.** -/
theorem forward_iff_on_E_off_delayed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cs : List DFCert} (valid : ∀ C ∈ cs, C.Valid) :
    Forward P ↔
      ∀ u, ForwardOnE.E u → ¬ CoveredDelayed cs u → (∀ w, ¬ ParametricDelayed w u) →
        P (4 * u - 1) → P (64 * u - 1) := by
  constructor
  · intro fwd u hE _ _ h
    exact fwd u hE.1 h
  · intro rule u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu h
      by_cases h3 : 3 ∣ u
      · obtain ⟨q, rfl⟩ := h3
        exact (ForwardThreeTransfer.three_iff inv q (by omega)).mpr
          (ih (2 * q) (by omega) (by omega)) h
      · by_cases hm : ∃ t, shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)
        · obtain ⟨t, ht⟩ := hm
          exact (ForwardOnE.merge_iff inv u t ht).mp h
        · push Not at hm
          by_cases hcov : CoveredDelayed cs u
          · obtain ⟨v, hvpos, hvlt, hiff⟩ := transfer_of_coveredDelayed inv valid hcov
            exact hiff.mpr (ih v hvlt hvpos) h
          · by_cases hpar : ∃ w, ParametricDelayed w u
            · obtain ⟨w, hw⟩ := hpar
              obtain ⟨v, hvpos, hvlt, hiff⟩ := parametric_delayed_transfer inv w u hw
              exact hiff.mpr (ih v hvlt hvpos) h
            · push Not at hpar
              exact rule u ⟨hu, h3, hm⟩ hcov hpar h

/-- **Collatz ⇔ the directed rule for `ReachesOne` on `E` outside `certs` and
`⋃ w, ParametricDelayed w`.** -/
theorem collatz_iff_forward_on_E_off_delayed :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, ForwardOnE.E u → ¬ CoveredDelayed certs u → (∀ w, ¬ ParametricDelayed w u) →
        ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [DirectedFourForwardCover.collatz_iff_forward,
    forward_iff_on_E_off_delayed OneFamilyChainEndToEnd.reachesOne_shortcut_invariant certs_valid]

/-! ### Part 4: Kernel-verified proof that delayed transfers strictly shrink `ForwardOnE.E` -/

private theorem shortcutStep_iter_one (k : ℕ) :
    shortcutStep^[k] 1 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2 h2
    · omega
    · decide
    · decide
    · omega

private theorem not_meet_offset4_of_reaches_one {u a b : ℕ}
    (ha : shortcutStep^[a] (4 * u - 1) = 1)
    (hb : shortcutStep^[b] (64 * u - 1) = 1)
    (hpar : (a + 4) % 2 ≠ b % 2)
    (hfin : ∀ t < max a b, shortcutStep^[t + 2] (4 * u - 1) ≠ shortcutStep^[t + 6] (64 * u - 1)) :
    ∀ t, shortcutStep^[t + 2] (4 * u - 1) ≠ shortcutStep^[t + 6] (64 * u - 1) := by
  intro t
  by_cases hlt : t < max a b
  · exact hfin t hlt
  · have hta : a ≤ t + 2 := by omega
    have htb : b ≤ t + 6 := by omega
    have e1 : t + 2 = (t + 2 - a) + a := by omega
    have e2 : t + 6 = (t + 6 - b) + b := by omega
    rw [e1, e2, Function.iterate_add_apply, Function.iterate_add_apply, ha, hb,
      shortcutStep_iter_one, shortcutStep_iter_one]
    have hdiff : (t + 2 - a) % 2 ≠ (t + 6 - b) % 2 := by omega
    split_ifs <;> omega

/-- `611 ∈ ForwardOnE.E` (its two arms reach 1 at clocks 32 and 71, opposite parity). -/
theorem mem_E_611 : ForwardOnE.E 611 := by
  refine ⟨by norm_num, by decide, ?_⟩
  refine not_meet_offset4_of_reaches_one (a := 32) (b := 71)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro t ht
  have hmem : t ∈ List.range 71 := List.mem_range.mpr (by omega)
  have hall : ∀ k ∈ List.range 71,
      shortcutStep^[k + 2] (4 * 611 - 1) ≠ shortcutStep^[k + 6] (64 * 611 - 1) := by decide +kernel
  exact hall t hmem

/-- `611` is covered by the first delayed transfer class in `certs`. -/
theorem covered_611 : CoveredDelayed certs 611 :=
  ⟨⟨611, 14, 145, 3888, 16, 6, 12, 2⟩, by simp [certs, certs0], by decide⟩

/-- The finite delayed transfer list strictly shrinks `ForwardOnE.E`. -/
theorem delayed_strictly_shrinks_E : ∃ u, ForwardOnE.E u ∧ CoveredDelayed certs u :=
  ⟨611, mem_E_611, covered_611⟩

/-- `27341 ∈ ForwardOnE.E` (arms reach 1 at clocks 47 and 124, opposite parity). -/
theorem mem_E_27341 : ForwardOnE.E 27341 := by
  refine ⟨by norm_num, by decide, ?_⟩
  refine not_meet_offset4_of_reaches_one (a := 47) (b := 124)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro t ht
  have hmem : t ∈ List.range 124 := List.mem_range.mpr (by omega)
  have hall : ∀ k ∈ List.range 124,
      shortcutStep^[k + 2] (4 * 27341 - 1) ≠ shortcutStep^[k + 6] (64 * 27341 - 1) := by
    decide +kernel
  exact hall t hmem

/-- `27341` lies in the `w = []` slice of the branching parametric family `ParametricDelayed`. -/
theorem parametric_27341 : ParametricDelayed [] 27341 := by
  unfold ParametricDelayed LineMerge
  exact ⟨by decide, by decide⟩

/-- The branching parametric family `ParametricDelayed` strictly shrinks `ForwardOnE.E`. -/
theorem parametric_strictly_shrinks_E : ∃ u, ForwardOnE.E u ∧ ParametricDelayed [] u :=
  ⟨27341, mem_E_27341, parametric_27341⟩

#print axioms DFCert.transfer
#print axioms certs_valid
#print axioms parametric_delayed_disjoint
#print axioms parametric_delayed_residue
#print axioms parametric_delayed_transfer
#print axioms collatz_iff_forward_on_E_off_delayed
#print axioms delayed_strictly_shrinks_E
#print axioms parametric_strictly_shrinks_E

end CollatzConjecture.ForwardDelayedTransfers
