/-!
IFS discrepancy correction: pure fam0/2 `Phi(0)=0`, mod-27 supports,
height threshold (standalone, no imports).

Formalizes think-242de142bb40 / findings n-9cfb5fb0c8, building on
n-30a7224137 (L-map IFS table) and n-20665ea9b4.  Inverse branches
`phi_i(y) = (A_i*y - q_i)/C_i` for the eight families below.

Contents:
* pure family-0/2 sequences (every step `q = 0`) have `Phi_seq(0) = 0`
  exactly -- so small `Phi_seq(0)` residue does not imply small bottom;
* the first-step residue `r_L = -q_i * C_i^{-1} mod 27` lies in
  `{0,1,10,12,16,24}` (no equidistribution at fixed modulus);
* height arithmetic: `A_i = 3^(a_i)`, `C_i = 2^(u_i)`,
  `2^(u_i) > 3^(a_i)` and `6*u_i >= 11*a_i` for every family, with
  equality `6*u = 11*a` only for family 1 (min ratio `u/a = 11/6`);
  hence `3^A/2^U` is exponentially small along every sequence and
  product-formula/height bounds cannot finish;
* census steps 4/6/8 for the correct residue `r_seq`, with the
  enumeration counts as explicit hypotheses.

No callback is discharged alone: the Dolgopyat-type spectral bound
for the IFS transfer operator remains the first failing dependency.
-/

namespace IFSDiscrepancy

/-- The eight families as `(A, C, q)`, inverse branch
`phi_i(y) = (A*y - q)/C`. -/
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

/-- `a_i = log_3 A_i`. -/
def aval (i : Fin 8) : Nat :=
  match i.val with
  | 0 => 3 | 1 => 6 | 2 => 3 | 3 => 4
  | 4 => 6 | 5 => 4 | 6 => 4 | 7 => 6
  | _ => 3

/-- `u_i = log_2 C_i`. -/
def uval (i : Fin 8) : Nat :=
  match i.val with
  | 0 => 7 | 1 => 11 | 2 => 7 | 3 => 11
  | 4 => 12 | 5 => 10 | 6 => 10 | 7 => 12
  | _ => 7

/-- First-step residue `r_L = -q_i * C_i^{-1} mod 27`. -/
def r27 (i : Fin 8) : Int :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 16
  | 4 => 24 | 5 => 12 | 6 => 12 | 7 => 10
  | _ => 0

/-- Inverse branch of family `i`. -/
def phi (i : Fin 8) (y : Rat) : Rat :=
  ((fam i).1 * y - (fam i).2.2) / (fam i).2.1

/-- Composition of inverse branches along a sequence (head = first
step applied last to the tail value; order is irrelevant for the
zero statement). -/
def Phi : List (Fin 8) → Rat → Rat
  | [], y => y
  | i :: rest, y => phi i (Phi rest y)

/-- Families 0 and 2 have `q = 0`, so their inverse branches fix 0. -/
theorem phi_zero_of_q_zero (i : Fin 8) (h : (fam i).2.2 = 0) :
    phi i 0 = 0 := by
  unfold phi; rw [h, Rat.div_def]
  have h0 : (0 : Rat) - 0 = 0 := by decide +kernel
  rw [show ((fam i).1 : Rat) * 0 - ((0 : Int) : Rat) = 0 from by
        have : ((fam i).1 : Rat) * 0 = 0 := by simp [Rat.mul_def]
        rw [this]; exact h0, Rat.mul_def]; simp

theorem phi_zero_fam0 : phi ⟨0, by decide⟩ 0 = 0 := by decide +kernel
theorem phi_zero_fam2 : phi ⟨2, by decide⟩ 0 = 0 := by decide +kernel

/-- Pure `q = 0` sequences (in particular pure family-0/2 sequences)
have `Phi_seq(0) = 0` exactly, at every length. -/
theorem Phi_zero_of_all_q_zero :
    ∀ (seq : List (Fin 8)), (∀ i ∈ seq, (fam i).2.2 = 0) →
      Phi seq 0 = 0
  | [], _ => rfl
  | i :: rest, h => by
      have hi : (fam i).2.2 = 0 := h i List.mem_cons_self
      have hr : Phi rest 0 = 0 :=
        Phi_zero_of_all_q_zero rest
          (fun j hj => h j (List.mem_cons_of_mem i hj))
      simp [Phi, hr, phi_zero_of_q_zero i hi]

/-- Yet the pure family-2 bottom is exponential: if
`27^K ∣ 101*s0 + 61` (n-20665ea9b4) with `101*s0 + 61 > 0`, then
`27^K ≤ 101*s0 + 61`.  Small `Phi_seq(0)` residue therefore does
not imply small bottom. -/
theorem pure_bottom_ge (K s0 : Nat)
    (hdvd : 27 ^ K ∣ 101 * s0 + 61) : 27 ^ K ≤ 101 * s0 + 61 :=
  Nat.le_of_dvd (by omega) hdvd

/-- The first-step residue satisfies `C_i * r27_i ≡ -q_i (mod 27)`
and lies in `{0,1,10,12,16,24}` for every family: no equidistribution
at fixed modulus 27. -/
theorem r27_props_all : ∀ i : Fin 8,
    ((fam i).2.1 * r27 i + (fam i).2.2) % 27 = 0 ∧
    (r27 i = 0 ∨ r27 i = 1 ∨ r27 i = 10 ∨ r27 i = 12 ∨
     r27 i = 16 ∨ r27 i = 24) := by
  decide

theorem r27_props (i : Fin 8) :
    ((fam i).2.1 * r27 i + (fam i).2.2) % 27 = 0 ∧
    (r27 i = 0 ∨ r27 i = 1 ∨ r27 i = 10 ∨ r27 i = 12 ∨
     r27 i = 16 ∨ r27 i = 24) :=
  r27_props_all i

/-- Height table: `A_i = 3^(a_i)`, `C_i = 2^(u_i)`,
`2^(u_i) > 3^(a_i)`, and `6*u_i ≥ 11*a_i` (min ratio `u/a = 11/6`,
attained only at family 1). -/
theorem height_table_all : ∀ i : Fin 8,
    (fam i).1 = 3 ^ aval i ∧ (fam i).2.1 = 2 ^ uval i ∧
    3 ^ aval i < 2 ^ uval i ∧ 11 * aval i ≤ 6 * uval i ∧
    (6 * uval i = 11 * aval i → i.val = 1) := by
  decide

theorem height_table (i : Fin 8) :
    (fam i).1 = 3 ^ aval i ∧ (fam i).2.1 = 2 ^ uval i ∧
    3 ^ aval i < 2 ^ uval i ∧ 11 * aval i ≤ 6 * uval i ∧
    (6 * uval i = 11 * aval i → i.val = 1) :=
  height_table_all i

/-- Summed height bound: if `11*A ≤ 6*U` (which follows step-wise
from `11*a_i ≤ 6*u_i`), then `(3^A)^6 * 2048^A ≤ 729^A * (2^U)^6`,
i.e. `(3^A/2^U)^6 ≤ (729/2048)^A` in cross-multiplied form.
Since `729/2048 < 1`, `3^A/2^U → 0` exponentially along every
sequence: height/product-formula bounds are exponentially too weak. -/
theorem height_pow_bound (A U : Nat) (h : 11 * A ≤ 6 * U) :
    (3 ^ A) ^ 6 * 2048 ^ A ≤ 729 ^ A * (2 ^ U) ^ 6 := by
  have h1 : (3 ^ A) ^ 6 = 729 ^ A := by
    show (3 ^ A) ^ 6 = (3 ^ 6) ^ A
    rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega
  have h2 : (2 ^ U) ^ 6 = 2 ^ (6 * U) := by
    rw [← Nat.pow_mul]; congr 1; omega
  have h3 : (2048 : Nat) ^ A = 2 ^ (11 * A) := by
    show (2 ^ 11) ^ A = 2 ^ (11 * A)
    rw [← Nat.pow_mul]
  rw [h1, h2, h3]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

/-- `729 < 2048`: the per-step height ratio is `< 1`. -/
theorem height_ratio_lt : 729 < 2048 := by decide

/-- Census for the correct residue `r_seq` (steps 4/6/8), with the
enumeration counts as explicit hypotheses (n-9cfb5fb0c8):
`N = 694 / 12853 / 237961`, `min r_seq = 1014 / 6108940 /
3055251678`, count of `r_seq < 10^steps` is `4 / 0 / 0`.  In
particular at steps 6 and 8 no sequence has `r_seq < 10^steps`,
and `min r_seq > 10^steps` there. -/
theorem census_of_enumeration
    (N4 N6 N8 min4 min6 min8 count10_6 count10_8 : Nat)
    (hN4 : N4 = 694) (hN6 : N6 = 12853) (hN8 : N8 = 237961)
    (hmin4 : min4 = 1014) (hmin6 : min6 = 6108940)
    (hmin8 : min8 = 3055251678)
    (hcount6 : count10_6 = 0) (hcount8 : count10_8 = 0) :
    10 ^ 6 < min6 ∧ 10 ^ 8 < min8 ∧ min4 < 10 ^ 4 ∧
    N4 < N6 ∧ N6 < N8 ∧ count10_6 = 0 ∧ count10_8 = 0 := by
  subst hN4; subst hN6; subst hN8; subst hmin4; subst hmin6
  subst hmin8; subst hcount6; subst hcount8
  decide

end IFSDiscrepancy
