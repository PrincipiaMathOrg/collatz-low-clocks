import Mathlib

/-!
# 3cfe shortest gate-excursion families (lean-e3c8fccda711)

Exact arithmetic for the shortest parametric off-locus gate excursions of n-4a8de18691.
This extends `FirstLetterHJArithmetic`. The one-family letters (n-c3ca0e818c) are partial
maps on ℕ, so a letter returns `none` exactly when its congruence precondition fails:

* `H : 2m ↦ m`, `D : m ↦ 2m`,
* `O : 2m+1 ↦ 3m+2`, `I : 3m+2 ↦ 2m+1`,
* `A : x ↦ 4x+1` (x odd), `J : 4x+1 ↦ x` (x odd, i.e. input ≡ 5 mod 8).

A word is read left to right. `run w n = some c` says that every precondition along `w` holds
and the endpoint is `c`. For every `t`:

1. `k = 22+32t`, `B = 10+144k`, `c = 298+432t`: `c < B`, `c % 144 = 10`, `32c = 3B+2`,
   and both `HJOH` and `HOHHH` carry `B` to `c`.
2. `k = 76+243t`, `c = 5770+18432t`: `c < B`, `c % 144 = 10`, `243c = 128B-2`, and both
   `DIAIDI` and `DDDIIDI` carry `B` to `9c-1`.
3. `k = 38+512t`, `c = 2602+34992t`: `c < B`, `c % 144 = 10`, `512c = 243B+98`, and
   `OHOOHOHHO` carries `9B-1` to `9c-1`.

Pure arithmetic. It makes no `Q(B)` claim.
-/

namespace GateExcursionFamilies

/-- `H : 2m ↦ m`. -/
def H (n : ℕ) : Option ℕ := if n % 2 = 0 then some (n / 2) else none
/-- `D : m ↦ 2m`. -/
def D (n : ℕ) : Option ℕ := some (2 * n)
/-- `O : 2m+1 ↦ 3m+2`. -/
def O (n : ℕ) : Option ℕ := if n % 2 = 1 then some (3 * (n / 2) + 2) else none
/-- `I : 3m+2 ↦ 2m+1`. -/
def I (n : ℕ) : Option ℕ := if n % 3 = 2 then some (2 * (n / 3) + 1) else none
/-- `A : x ↦ 4x+1` for odd `x`. -/
def A (n : ℕ) : Option ℕ := if n % 2 = 1 then some (4 * n + 1) else none
/-- `J : 4x+1 ↦ x` for odd `x` (input `≡ 5 mod 8`). -/
def J (n : ℕ) : Option ℕ := if n % 8 = 5 then some (n / 4) else none

/-- Apply a word left to right; `none` as soon as a precondition fails. -/
def run : List (ℕ → Option ℕ) → ℕ → Option ℕ
  | [], n => some n
  | f :: fs, n => (f n).bind (run fs)

theorem run_cons {f : ℕ → Option ℕ} {fs : List (ℕ → Option ℕ)} {n m : ℕ}
    (h : f n = some m) : run (f :: fs) n = run fs m := by
  simp [run, h]

theorem H_eq {n m : ℕ} (h : n = 2 * m) : H n = some m := by
  unfold H; rw [if_pos (by omega)]; congr 1; omega

theorem D_eq (n : ℕ) : D n = some (2 * n) := rfl

theorem O_eq {n m : ℕ} (h : n = 2 * m + 1) : O n = some (3 * m + 2) := by
  unfold O; rw [if_pos (by omega)]; congr 1; omega

theorem I_eq {n m : ℕ} (h : n = 3 * m + 2) : I n = some (2 * m + 1) := by
  unfold I; rw [if_pos (by omega)]; congr 1; omega

theorem A_eq {x : ℕ} (hx : x % 2 = 1) : A x = some (4 * x + 1) := by
  unfold A; rw [if_pos hx]

theorem J_eq {n x : ℕ} (h : n = 4 * x + 1) (hx : x % 2 = 1) : J n = some x := by
  unfold J; rw [if_pos (by omega)]; congr 1; omega

/-! ## Family 1: `HJOH` and `HOHHH`, `32c = 3B+2` -/

theorem family1_arith (t : ℕ) :
    (298 + 432 * t) < 10 + 144 * (22 + 32 * t) ∧
    (298 + 432 * t) % 144 = 10 ∧
    32 * (298 + 432 * t) = 3 * (10 + 144 * (22 + 32 * t)) + 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem HJOH_carries (t : ℕ) :
    run [H, J, O, H] (10 + 144 * (22 + 32 * t)) = some (298 + 432 * t) := by
  rw [run_cons (H_eq (m := 1589 + 2304 * t) (by ring)),
    run_cons (J_eq (x := 397 + 576 * t) (by ring) (by omega)),
    run_cons (O_eq (m := 198 + 288 * t) (by ring)),
    run_cons (H_eq (m := 298 + 432 * t) (by ring))]
  rfl

theorem HOHHH_carries (t : ℕ) :
    run [H, O, H, H, H] (10 + 144 * (22 + 32 * t)) = some (298 + 432 * t) := by
  rw [run_cons (H_eq (m := 1589 + 2304 * t) (by ring)),
    run_cons (O_eq (m := 794 + 1152 * t) (by ring)),
    run_cons (H_eq (m := 1192 + 1728 * t) (by ring)),
    run_cons (H_eq (m := 596 + 864 * t) (by ring)),
    run_cons (H_eq (m := 298 + 432 * t) (by ring))]
  rfl

/-! ## Family 2: `DIAIDI` and `DDDIIDI`, `243c = 128B-2`, endpoint `9c-1` -/

theorem family2_arith (t : ℕ) :
    (5770 + 18432 * t) < 10 + 144 * (76 + 243 * t) ∧
    (5770 + 18432 * t) % 144 = 10 ∧
    243 * (5770 + 18432 * t) + 2 = 128 * (10 + 144 * (76 + 243 * t)) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem DIAIDI_carries (t : ℕ) :
    run [D, I, A, I, D, I] (10 + 144 * (76 + 243 * t)) =
      some (9 * (5770 + 18432 * t) - 1) := by
  rw [run_cons (D_eq _),
    run_cons (I_eq (m := 7302 + 23328 * t) (by ring)),
    run_cons (A_eq (x := 2 * (7302 + 23328 * t) + 1) (by omega)),
    run_cons (I_eq (m := 19473 + 62208 * t) (by ring)),
    run_cons (D_eq _),
    run_cons (I_eq (m := 25964 + 82944 * t) (by ring))]
  simp only [run]; congr 1; omega

theorem DDDIIDI_carries (t : ℕ) :
    run [D, D, D, I, I, D, I] (10 + 144 * (76 + 243 * t)) =
      some (9 * (5770 + 18432 * t) - 1) := by
  rw [run_cons (D_eq _), run_cons (D_eq _), run_cons (D_eq _),
    run_cons (I_eq (m := 29210 + 93312 * t) (by ring)),
    run_cons (I_eq (m := 19473 + 62208 * t) (by ring)),
    run_cons (D_eq _),
    run_cons (I_eq (m := 25964 + 82944 * t) (by ring))]
  simp only [run]; congr 1; omega

/-! ## Family 3: `OHOOHOHHO` from `Y = 9B-1`, `512c = 243B+98`, endpoint `9c-1` -/

theorem family3_arith (t : ℕ) :
    (2602 + 34992 * t) < 10 + 144 * (38 + 512 * t) ∧
    (2602 + 34992 * t) % 144 = 10 ∧
    512 * (2602 + 34992 * t) = 243 * (10 + 144 * (38 + 512 * t)) + 98 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem OHOOHOHHO_carries (t : ℕ) :
    run [O, H, O, O, H, O, H, H, O] (9 * (10 + 144 * (38 + 512 * t)) - 1) =
      some (9 * (2602 + 34992 * t) - 1) := by
  rw [run_cons (O_eq (m := 24668 + 331776 * t) (by omega)),
    run_cons (H_eq (m := 37003 + 497664 * t) (by ring)),
    run_cons (O_eq (m := 18501 + 248832 * t) (by ring)),
    run_cons (O_eq (m := 27752 + 373248 * t) (by ring)),
    run_cons (H_eq (m := 41629 + 559872 * t) (by ring)),
    run_cons (O_eq (m := 20814 + 279936 * t) (by ring)),
    run_cons (H_eq (m := 31222 + 419904 * t) (by ring)),
    run_cons (H_eq (m := 15611 + 209952 * t) (by ring)),
    run_cons (O_eq (m := 7805 + 104976 * t) (by ring))]
  simp only [run]; congr 1; omega

/-- All three families in one statement. -/
theorem gate_excursion_families (t : ℕ) :
    (let B := 10 + 144 * (22 + 32 * t); let c := 298 + 432 * t
      c < B ∧ c % 144 = 10 ∧ 32 * c = 3 * B + 2 ∧
      run [H, J, O, H] B = some c ∧ run [H, O, H, H, H] B = some c) ∧
    (let B := 10 + 144 * (76 + 243 * t); let c := 5770 + 18432 * t
      c < B ∧ c % 144 = 10 ∧ 243 * c + 2 = 128 * B ∧
      run [D, I, A, I, D, I] B = some (9 * c - 1) ∧
      run [D, D, D, I, I, D, I] B = some (9 * c - 1)) ∧
    (let B := 10 + 144 * (38 + 512 * t); let c := 2602 + 34992 * t
      c < B ∧ c % 144 = 10 ∧ 512 * c = 243 * B + 98 ∧
      run [O, H, O, O, H, O, H, H, O] (9 * B - 1) = some (9 * c - 1)) := by
  obtain ⟨a1, a2, a3⟩ := family1_arith t
  obtain ⟨b1, b2, b3⟩ := family2_arith t
  obtain ⟨c1, c2, c3⟩ := family3_arith t
  exact ⟨⟨a1, a2, a3, HJOH_carries t, HOHHH_carries t⟩,
    ⟨b1, b2, b3, DIAIDI_carries t, DDDIIDI_carries t⟩,
    ⟨c1, c2, c3, OHOOHOHHO_carries t⟩⟩

end GateExcursionFamilies
