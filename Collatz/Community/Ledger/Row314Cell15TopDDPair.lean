/-
Ray 15.0 top DD pair arithmetic core, from tcejvan19 findings
n-c4fba9ed7d (part lean-ed5869fa0f1b, triage n-0b16f3c3b0).

Contacts `T^10 B = T^25 D_L` and `T^20 (9B-1) = T^64 D_R`,
helper residues `82 mod 576`, `1 mod 9`, buyer residue `370 mod 576`,
affordability `0 < D < 2^35 * B`, and free-norm relations
`A_L = 3*A_R - 1`, `S_L = 3*S_R`, uniformly in `k`.

Shield certificates for D_L/D_R on covered subclasses, norm equality
`norm (9*D_L-1) = norm (9*D_R-1)` on covered classes, and the
Row314MiddleFull32.buy2 consumer at actual rank are explicit
hypotheses of `q_of_helpers`; they are not proved here.
Density alone does not pay every k; no callback is discharged.
-/

import Mathlib.Tactic.Ring

namespace Row314Cell15TopDDPair


def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount n (T x)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter m (iter n x) := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
      have h : m + (n + 1) = (m + n) + 1 := by omega
      rw [h]
      show iter (m + n) (T x) = iter m (iter n (T x))
      exact ih (x := T x)

theorem iter_add_pow (n a t : Nat) :
    iter n (a + 2 ^ n * t) = iter n a + 3 ^ oddCount n a * t := by
  induction n generalizing a t with
  | zero => simp [iter, oddCount]
  | succ n ih =>
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [pow_succ]; ring
      by_cases ha : a % 2 = 0
      · have hT : T (a + 2 ^ (n + 1) * t) = T a + 2 ^ n * t := by
          unfold T
          rw [hpow]
          have hpar : (a + 2 * 2 ^ n * t) % 2 = 0 := by rw [Nat.mul_assoc]; omega
          rw [if_pos hpar, if_pos ha]
          set u := 2 ^ n * t with hu
          have h1 : 2 * 2 ^ n * t = 2 * u := by rw [hu, Nat.mul_assoc]
          rw [h1]
          omega
        show iter n (T (a + 2 ^ (n + 1) * t)) = iter n (T a) + 3 ^ oddCount (n + 1) a * t
        rw [hT, ih]
        have hoc : oddCount (n + 1) a = oddCount n (T a) := by
          show (if a % 2 = 0 then 0 else 1) + oddCount n (T a) = _
          rw [if_pos ha]; omega
        rw [hoc]
      · have hT : T (a + 2 ^ (n + 1) * t) = T a + 2 ^ n * (3 * t) := by
          unfold T
          rw [hpow]
          have hpar : ¬ (a + 2 * 2 ^ n * t) % 2 = 0 := by rw [Nat.mul_assoc]; omega
          rw [if_neg hpar, if_neg ha]
          set u := 2 ^ n * t with hu
          have h1 : 2 * 2 ^ n * t = 2 * u := by rw [hu, Nat.mul_assoc]
          have h2 : 2 ^ n * (3 * t) = 3 * u := by rw [hu]; ring
          rw [h1, h2]
          omega
        show iter n (T (a + 2 ^ (n + 1) * t)) = iter n (T a) + 3 ^ oddCount (n + 1) a * t
        rw [hT, ih]
        have hoc : oddCount (n + 1) a = 1 + oddCount n (T a) := by
          show (if a % 2 = 0 then 0 else 1) + oddCount n (T a) = _
          rw [if_neg ha]
        rw [hoc, show 1 + oddCount n (T a) = oddCount n (T a) + 1 from by omega, pow_succ]
        have : 3 ^ oddCount n (T a) * (3 * t)
            = (3 ^ oddCount n (T a) * 3) * t := by ring
        rw [this]

def B (k : Nat) : Nat := 26418770874358066 + 36520347436056576 * k
def DL (k : Nat) : Nat := 1187503818945082642 + 1641562064176545792 * k
def DR (k : Nat) : Nat := 23612454010390149783554194 + 32640997129594987717066752 * k

theorem residues (k : Nat) :
    B k % 576 = 370 ∧ B k % 9 = 1 ∧
    DL k % 576 = 82 ∧ DL k % 9 = 1 ∧
    DR k % 576 = 82 ∧ DR k % 9 = 1 := by
  unfold B DL DR; omega

theorem affordable (k : Nat) :
    0 < DL k ∧ DL k < 2 ^ 35 * B k ∧
    0 < DR k ∧ DR k < 2 ^ 35 * B k := by
  unfold B DL DR
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem free_norm_relation :
    49647123916283 = 3 * 16549041305428 - 1 ∧ 3 ^ 29 = 3 * 3 ^ 28 := by
  norm_num

theorem run (n a s k : Nat) :
    iter n (a + 2 ^ n * (s * k)) = iter n a + 3 ^ oddCount n a * (s * k) :=
  iter_add_pow n a (s * k)

theorem contact_left (k : Nat) : iter 10 (B k) = iter 25 (DL k) := by
  have h0 : B k = 26418770874358066 + 2 ^ 10 * ((2 ^ 26 * 3 ^ 12) * k) := by
    unfold B; ring
  have r0 : iter 10 (B k) =
      iter 10 26418770874358066 + 3 ^ 5 * ((2 ^ 26 * 3 ^ 12) * k) := by
    rw [h0, run, show oddCount 10 26418770874358066 = 5 from by decide +kernel]
  have h1 : DL k = 1187503818945082642 + 2 ^ 25 * ((2 ^ 26 * 3 ^ 6) * k) := by
    unfold DL; ring
  have r1 : iter 25 (DL k) =
      iter 25 1187503818945082642 + 3 ^ 11 * ((2 ^ 26 * 3 ^ 6) * k) := by
    rw [h1, run, show oddCount 25 1187503818945082642 = 11 from by decide +kernel]
  rw [r0, r1,
    show iter 10 26418770874358066 = iter 25 1187503818945082642 from by decide +kernel]
  ring

theorem contact_right (k : Nat) : iter 20 (9 * B k - 1) = iter 64 (DR k) := by
  have h0 : 9 * B k - 1 =
      (9 * 26418770874358066 - 1) + 2 ^ 20 * ((2 ^ 16 * 3 ^ 14) * k) := by
    unfold B; omega
  have r0 : iter 20 (9 * B k - 1) =
      iter 20 (9 * 26418770874358066 - 1) + 3 ^ 6 * ((2 ^ 16 * 3 ^ 14) * k) := by
    rw [h0, run,
      show oddCount 20 (9 * 26418770874358066 - 1) = 6 from by decide +kernel]
  have h1 : DR k = 23612454010390149783554194 + 2 ^ 64 * ((2 ^ 16 * 3 ^ 3) * k) := by
    unfold DR; ring
  have r1 : iter 64 (DR k) =
      iter 64 23612454010390149783554194 + 3 ^ 17 * ((2 ^ 16 * 3 ^ 3) * k) := by
    rw [h1, run,
      show oddCount 64 23612454010390149783554194 = 17 from by decide +kernel]
  rw [r0, r1,
    show iter 20 (9 * 26418770874358066 - 1) =
      iter 64 23612454010390149783554194 from by decide +kernel]
  ring

/-- Q-consumer: buyer comparison from the two helper comparisons.
Shield/norm/buy2 instantiation at actual rank remains explicit. -/
theorem q_of_helpers (P : Nat → Prop)
    (hP : ∀ x, P x ↔ P (T x)) (k : Nat)
    (hL : P (DL k) ↔ P (9 * DL k - 1))
    (hR : P (DR k) ↔ P (9 * DR k - 1))
    (hNorm : P (9 * DL k - 1) ↔ P (9 * DR k - 1)) :
    P (B k) ↔ P (9 * B k - 1) := by
  have iterP : ∀ n x, P x ↔ P (iter n x) := by
    intro n
    induction n with
    | zero => intro x; simp [iter]
    | succ n ih =>
        intro x
        show P x ↔ P (iter n (T x))
        exact (hP x).trans (ih (T x))
  calc P (B k) ↔ P (iter 10 (B k)) := iterP 10 _
    _ ↔ P (iter 25 (DL k)) := by rw [contact_left]
    _ ↔ P (DL k) := (iterP 25 _).symm
    _ ↔ P (9 * DL k - 1) := hL
    _ ↔ P (9 * DR k - 1) := hNorm
    _ ↔ P (DR k) := hR.symm
    _ ↔ P (iter 64 (DR k)) := iterP 64 _
    _ ↔ P (iter 20 (9 * B k - 1)) := by rw [contact_right]
    _ ↔ P (9 * B k - 1) := (iterP 20 _).symm

#print axioms residues
#print axioms affordable
#print axioms free_norm_relation
#print axioms contact_left
#print axioms contact_right
#print axioms q_of_helpers

end Row314Cell15TopDDPair
