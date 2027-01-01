import Mathlib
import Collatz.Community.Ledger.SingleSwapTrinomial

/-!
# Christoffel heights form a permutation; unconditional single-swap trinomials

Discharges the permutation hypothesis of `SingleSwapTrinomial` (norm-floor §1).
Notation of norm-floor.md: the upper Christoffel word of slope `S/K` has path
`t_n = ⌈nS/K⌉` (here `ct S K n = -((-(nS)) / K)`, integer floor division), exponents
`e_n = t_{n+1} − t_n`, and heights `δ_n = K t_n − nS = (−nS) mod K`.

* `path_christoffel`: the path of the exponent word `e` is `t` (telescoping).
* `height_eq_emod`: `K·path e n − nS = (−nS) mod K`.
* `heights_injective`, `heights_lt`: for `gcd(S,K) = 1` the heights `δ_0, …, δ_{K−1}` are
  distinct and lie in `[0, K)`, i.e. they permute `{0, …, K−1}`.
  (`mulMod_bijective`: also the plain map `i ↦ iS mod K` is a bijection of `Fin K`.)
* `swap_diff`: adjacent exponents differ by `−1`, `0` or `+1`.
* `christoffel_swap_zero / _plus / _minus`: for every adjacent swap `e_i ↔ e_{i+1}`
  (`i + 1 < K`) of the Christoffel word, with the actual swapped heights `δ'`, one has
  `(X − 1)·Q_{δ'} = (X^K − 1)·T` with `T = 1`, `1 − X^r + X^{r+1}`, resp.
  `X^s − X + 1` (`r = δ_{i+1}`, `s = K − r`, minus case renormalized by `X^s`);
  no permutation hypothesis.
-/

namespace CollatzConjecture.Ceiling.ChristoffelHeights

open Polynomial Finset CollatzConjecture.Ceiling.SingleSwapTrinomial

/-- `i ↦ i·S mod K` is a bijection of `Fin K` when `gcd(S, K) = 1`. -/
theorem mulMod_bijective {K : ℕ} [NeZero K] (S : ℕ) (h : Nat.Coprime S K) :
    Function.Bijective (fun i : Fin K => (⟨(i.val * S) % K, Nat.mod_lt _ (NeZero.pos K)⟩ : Fin K)) := by
  apply Finite.injective_iff_bijective.1
  intro a b hab
  simp only [Fin.mk.injEq] at hab
  have h1 : a.val ≡ b.val [MOD K] :=
    Nat.ModEq.cancel_right_of_coprime (c := S) (Nat.Coprime.symm h) hab
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h1 a.isLt b.isLt)

/-- The Christoffel path `t_n = ⌈nS/K⌉`. -/
def ct (S K : ℤ) (n : ℕ) : ℤ := -((-((n : ℤ) * S)) / K)

/-- The Christoffel exponent word `e_n = t_{n+1} − t_n`. -/
def ce (S K : ℤ) (n : ℕ) : ℤ := ct S K (n + 1) - ct S K n

theorem path_christoffel (S K : ℤ) (n : ℕ) : path (ce S K) n = ct S K n := by
  unfold path ce
  rw [Finset.sum_range_sub (f := ct S K)]
  simp [ct]

theorem height_eq_emod (S K : ℤ) (n : ℕ) :
    K * path (ce S K) n - n * S = (-((n : ℤ) * S)) % K := by
  rw [path_christoffel, Int.emod_def, ct]; ring

/-- The heights `δ_n = (−nS) mod K` as natural numbers. -/
def heights (S K : ℕ) (n : ℕ) : ℕ := ((-((n : ℤ) * S)) % (K : ℤ)).toNat

theorem heights_cast (S K : ℕ) (hK : 0 < K) (n : ℕ) :
    (heights S K n : ℤ) = K * path (ce S K) n - n * S := by
  rw [height_eq_emod, heights, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]

theorem heights_lt (S K : ℕ) (hK : 0 < K) (n : ℕ) : heights S K n < K := by
  have h := Int.emod_lt_of_pos (-((n : ℤ) * S)) (by omega : (0 : ℤ) < K)
  have h0 := Int.emod_nonneg (-((n : ℤ) * S)) (by omega : (K : ℤ) ≠ 0)
  unfold heights; omega

/-- The Christoffel heights `δ_0, …, δ_{K−1}` are distinct when `gcd(S, K) = 1`. -/
theorem heights_injective (S K : ℕ) (h : Nat.Coprime S K) :
    Function.Injective (fun i : Fin K => heights S K i) := by
  intro a b hab
  have hK : 0 < K := Fin.pos a
  have hab' : ((heights S K a : ℕ) : ℤ) = heights S K b := by simp only at hab; rw [hab]
  rw [heights, heights, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at hab'
  have hd : (K : ℤ) ∣ (-((b : ℕ) : ℤ) * S) - (-((a : ℕ) : ℤ) * S) := by
    have := Int.ModEq.dvd (n := K) hab'
    simpa [neg_mul] using this
  have hd2 : (K : ℤ) ∣ ((a : ℕ) - (b : ℕ) : ℤ) * S := by
    have : (-((b : ℕ) : ℤ) * S) - (-((a : ℕ) : ℤ) * S) = ((a : ℕ) - (b : ℕ) : ℤ) * S := by ring
    rwa [this] at hd
  have hc : IsCoprime (K : ℤ) (S : ℤ) := Nat.isCoprime_iff_coprime.2 h.symm
  have hd3 := hc.dvd_of_dvd_mul_right hd2
  have h0 : ((a : ℕ) - (b : ℕ) : ℤ) = 0 :=
    Int.eq_zero_of_abs_lt_dvd hd3 (by rw [abs_lt]; constructor <;> omega)
  exact Fin.ext (by omega)

/-- The permutation property in the exact form used by `SingleSwapTrinomial`. -/
theorem heights_perm (S K : ℕ) (h : Nat.Coprime S K) :
    (∀ i : Fin K, heights S K i < K) ∧ Function.Injective (fun i : Fin K => heights S K i) :=
  ⟨fun i => heights_lt S K (Fin.pos i) i, heights_injective S K h⟩

theorem christoffel_mul_pathPoly (S K : ℕ) (h : Nat.Coprime S K) :
    (X - 1) * pathPoly (fun i : Fin K => heights S K i) = X ^ K - 1 :=
  mul_pathPoly_of_perm _ (heights_perm S K h).1 (heights_perm S K h).2

/-- `K·e_n = δ_{n+1} − δ_n + S`. -/
theorem K_mul_ce (S K : ℕ) (hK : 0 < K) (n : ℕ) :
    (K : ℤ) * ce S K n = heights S K (n + 1) - heights S K n + S := by
  rw [heights_cast S K hK, heights_cast S K hK, path_christoffel, path_christoffel, ce]
  push_cast; ring

/-- Adjacent Christoffel exponents differ by at most one. -/
theorem swap_diff (S K : ℕ) (hK : 0 < K) (i : ℕ) :
    ce S K (i + 1) - ce S K i = -1 ∨ ce S K (i + 1) - ce S K i = 0 ∨
      ce S K (i + 1) - ce S K i = 1 := by
  have h1 := K_mul_ce S K hK (i + 1)
  have h2 := K_mul_ce S K hK i
  have b0 := heights_lt S K hK i
  have b1 := heights_lt S K hK (i + 1)
  have b2 := heights_lt S K hK (i + 1 + 1)
  have hm : (K : ℤ) * (ce S K (i + 1) - ce S K i) < 2 * K ∧
      -(2 * K : ℤ) < (K : ℤ) * (ce S K (i + 1) - ce S K i) := by
    constructor <;> nlinarith
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  rcases lt_trichotomy (ce S K (i + 1) - ce S K i) 0 with h | h | h
  · left
    by_contra hne
    have : ce S K (i + 1) - ce S K i ≤ -2 := by omega
    nlinarith
  · right; left; exact h
  · right; right
    by_contra hne
    have : 2 ≤ ce S K (i + 1) - ce S K i := by omega
    nlinarith

/-- Heights of the swapped Christoffel word. -/
def swapHeights (S K : ℕ) (i : ℕ) (n : ℕ) : ℤ :=
  K * path (swapAt (ce S K) i) n - n * S

theorem swapHeights_eq (S K : ℕ) (hK : 0 < K) (i n : ℕ) :
    swapHeights S K i n = heights S K n +
      (if n = i + 1 then K * (ce S K (i + 1) - ce S K i) else 0) := by
  rw [swapHeights, height_swap, heights_cast S K hK]

/-- **Zero swap**: equal letters; the word does not change. -/
theorem christoffel_swap_zero (S K : ℕ) (h : Nat.Coprime S K) (i : ℕ)
    (hk : ce S K (i + 1) - ce S K i = 0) :
    (X - 1) * pathPoly (fun n : Fin K => (swapHeights S K i n).toNat) = X ^ K - 1 := by
  have : (fun n : Fin K => (swapHeights S K i n).toNat) = fun n : Fin K => heights S K n := by
    funext n
    rw [swapHeights_eq S K (Fin.pos n), hk]; simp
  rw [this]; exact christoffel_mul_pathPoly S K h

/-- **Plus swap**, unconditional: `(X − 1)·Q' = (X^K − 1)(1 − X^r + X^{r+1})`, `r = δ_{i+1}`. -/
theorem christoffel_swap_plus (S K : ℕ) (h : Nat.Coprime S K) (i : ℕ) (hi : i + 1 < K)
    (hk : ce S K (i + 1) - ce S K i = 1) :
    (X - 1) * pathPoly (fun n : Fin K => (swapHeights S K i n).toNat) =
      (X ^ K - 1) * (1 - X ^ (heights S K (i + 1)) + X ^ (heights S K (i + 1) + 1)) := by
  set a : Fin K := ⟨i + 1, hi⟩
  have : (fun n : Fin K => (swapHeights S K i n).toNat) =
      Function.update (fun n : Fin K => heights S K n) a (heights S K a + K) := by
    funext n
    rw [swapHeights_eq S K (Fin.pos n), hk]
    by_cases hn : (n : ℕ) = i + 1
    · have : n = a := Fin.ext hn
      subst this
      simp only [hn, ite_true, Function.update_self]
      omega
    · have hna : n ≠ a := fun e => hn (by rw [e])
      simp [hn, Function.update_of_ne hna]
  rw [this]
  exact plus_swap _ (heights_perm S K h).1 (heights_perm S K h).2 a

/-- **Minus swap**, unconditional: with `s = K − r`, `r = δ_{i+1}`, the renormalized heights
`δ' + s` satisfy `(X − 1)·Q' = (X^K − 1)(X^s − X + 1)`. -/
theorem christoffel_swap_minus (S K : ℕ) (h : Nat.Coprime S K) (i : ℕ) (hi : i + 1 < K)
    (hk : ce S K (i + 1) - ce S K i = -1) :
    (X - 1) * pathPoly (fun n : Fin K =>
        (swapHeights S K i n + (K - heights S K (i + 1) : ℕ)).toNat) =
      (X ^ K - 1) * (X ^ (K - heights S K (i + 1)) - X + 1) := by
  set a : Fin K := ⟨i + 1, hi⟩
  have hlt := heights_lt S K (by omega) (i + 1)
  have : (fun n : Fin K => (swapHeights S K i n + (K - heights S K (i + 1) : ℕ)).toNat) =
      minusHeights (fun n : Fin K => heights S K n) a (K - heights S K (i + 1)) := by
    funext n
    unfold minusHeights
    rw [swapHeights_eq S K (Fin.pos n), hk]
    by_cases hn : (n : ℕ) = i + 1
    · have : n = a := Fin.ext hn
      subst this
      simp only [hn, ite_true, Function.update_self]
      push_cast [hlt.le]
      omega
    · have hna : n ≠ a := fun e => hn (by rw [e])
      simp only [hn, ite_false, Function.update_of_ne hna]
      push_cast [hlt.le]
      omega
  rw [this]
  exact minus_swap _ (heights_perm S K h).1 (heights_perm S K h).2 a _ (by simp [a]; omega)

end CollatzConjecture.Ceiling.ChristoffelHeights

#print axioms CollatzConjecture.Ceiling.ChristoffelHeights.mulMod_bijective
#print axioms CollatzConjecture.Ceiling.ChristoffelHeights.christoffel_swap_zero
#print axioms CollatzConjecture.Ceiling.ChristoffelHeights.christoffel_swap_plus
#print axioms CollatzConjecture.Ceiling.ChristoffelHeights.christoffel_swap_minus
