import Mathlib

/-! Sparse window incidence for `c = 82 + 576t` (note n-35443675a6).

Formalizes lean-3c3e73e691e3: for every `c = 82 + 576t` with
`c > 73656^2 = 5425206336`, the window `B(k) = c - 72 - 144k`
(subject to `(72 + 144k)^2 < c`) contains a point of the Mersenne
progression `136522 + 73728u` at some `k ≤ 511`: the parent
`m = 4t - k` runs over consecutive integers as `k` varies, every
block of 512 consecutive parents meets `m ≡ 948 [MOD 512]`, and
`72 + 144·511 = 73656`, so the whole block `k ≤ 511` lies in the
window. Window residues satisfy `B(k) % 576 ∈ {10, 154, 298, 442}`
(period 4 in `k`), in particular `B(k) % 144 = 10`.

This proves membership incidence only. Whether the S point pays
as a helper at the original rank (transfer/price/square
obstructions in n-35443675a6) is not claimed. -/
namespace CollatzConjecture.SparseWindowIncidenceForced

/-- The window point `B(k) = c - 72 - 144k`. -/
def windowB (c k : ℕ) : ℕ := c - 72 - 144 * k

/-- The Mersenne progression `136522 + 73728u`
(parent `m ≡ 948 [MOD 512]`, since `10 + 144·948 = 136522` and
`144·512 = 73728`). -/
abbrev MersenneS (B : ℕ) : Prop := ∃ u, B = 136522 + 73728 * u

/-- In parent form: `B(k) = 10 + 144(4t - k)` when `144k ≤ c`. -/
theorem windowB_eq {t k : ℕ} (h : 144 * k ≤ 82 + 576 * t) :
    windowB (82 + 576 * t) k = 10 + 144 * (4 * t - k) := by
  unfold windowB
  omega

/-- Window residues mod 576 cycle through `{10, 154, 298, 442}`. -/
theorem windowB_mod_576 {t k : ℕ} (h : 144 * k ≤ 82 + 576 * t) :
    windowB (82 + 576 * t) k % 576 = 10 ∨
    windowB (82 + 576 * t) k % 576 = 154 ∨
    windowB (82 + 576 * t) k % 576 = 298 ∨
    windowB (82 + 576 * t) k % 576 = 442 := by
  unfold windowB
  omega

/-- Every window point is `10 mod 144`. -/
theorem windowB_mod_144 {t k : ℕ} (h : 144 * k ≤ 82 + 576 * t) :
    windowB (82 + 576 * t) k % 144 = 10 := by
  unfold windowB
  omega

/-- Forced incidence: for `c = 82 + 576t > 73656^2` there is a
window index `k ≤ 511` whose parent satisfies
`m = 4t - k ≡ 436 [MOD 512]` (i.e. `m ≡ 948 [MOD 512]`) and whose
window point lies on the Mersenne progression. -/
theorem forced_incidence {t : ℕ} (hc : 73656 ^ 2 < 82 + 576 * t) :
    ∃ k, k ≤ 511 ∧ (72 + 144 * k) ^ 2 < 82 + 576 * t ∧
      (4 * t - k) % 512 = 436 ∧ MersenneS (windowB (82 + 576 * t) k) := by
  have hnum : 73656 ^ 2 = 5425206336 := by norm_num
  have ht : 2000 ≤ 4 * t := by omega
  refine ⟨(4 * t - 948) % 512, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (show 0 < 512 by norm_num))
  · have hk0 : (4 * t - 948) % 512 ≤ 511 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (show 0 < 512 by norm_num))
    have hle : 72 + 144 * ((4 * t - 948) % 512) ≤ 73656 := by omega
    have hpow : (72 + 144 * ((4 * t - 948) % 512)) ^ 2 ≤ 73656 ^ 2 :=
      Nat.pow_le_pow_left hle 2
    omega
  · omega
  · have hk0 : (4 * t - 948) % 512 ≤ 511 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (show 0 < 512 by norm_num))
    have hle : 72 + 144 * ((4 * t - 948) % 512) ≤ 73656 := by omega
    have hwin : (72 + 144 * ((4 * t - 948) % 512)) ^ 2 < 82 + 576 * t := by
      have hpow : (72 + 144 * ((4 * t - 948) % 512)) ^ 2 ≤ 73656 ^ 2 :=
        Nat.pow_le_pow_left hle 2
      omega
    have h73656 : 73656 ≤ 73656 ^ 2 := by norm_num
    have hBk : windowB (82 + 576 * t) ((4 * t - 948) % 512)
        = 10 + 144 * (4 * t - (4 * t - 948) % 512) := by
      unfold windowB
      omega
    have hm : (4 * t - (4 * t - 948) % 512) % 512 = 436 := by omega
    have hdecomp := Nat.div_add_mod (4 * t - (4 * t - 948) % 512) 512
    have hm2000 : 2000 ≤ 4 * t - (4 * t - 948) % 512 := by omega
    refine ⟨(4 * t - (4 * t - 948) % 512) / 512 - 1, ?_⟩
    rw [hBk]
    omega

/-- First test from n-35443675a6: `c = 5425206418` (which is
`82 + 576·9418761 > 73656^2`) hits at `k = 112` with
`B = 5425190218 = 136522 + 73728·73582`. -/
theorem first_test :
    windowB 5425206418 112 = 5425190218 ∧
    MersenneS (windowB 5425206418 112) ∧
    (72 + 144 * 112) ^ 2 < 5425206418 ∧
    (4 * 9418761 - 112) % 512 = 436 := by
  refine ⟨by norm_num [windowB], ⟨73582, by norm_num [windowB]⟩,
    by norm_num, by norm_num⟩

#print axioms windowB_eq
#print axioms windowB_mod_576
#print axioms windowB_mod_144
#print axioms forced_incidence
#print axioms first_test

end CollatzConjecture.SparseWindowIncidenceForced
