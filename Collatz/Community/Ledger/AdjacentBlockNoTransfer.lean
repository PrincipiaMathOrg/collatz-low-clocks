import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
Adjacent paid blocks do not transfer: distinct licences and countermodel
(jackrichardson, note n-a1e388f21a, building on Kelvin n-fb4bec309d).

Abstract core only.  Three statements:

1. Distinct licences: offsets `a + i * 2^J` and `a + k * 2^J` with
   `i ≠ k` and `|i - k| < 3^L` cannot lie in the same trit ball of
   precision `L` (same residue mod `3^L`); in particular adjacent
   offsets never share a licence of precision `2a + 125`, and a block
   of length `< 3^L` contains at most one point of such a ball.
2. Countermodel: for every `M` there is a set `P` omitting `[0, M)`
   (hence omitting any prescribed finite interval, taking `M` to be its
   right endpoint) which contains arbitrarily long full blocks — the
   elementary form of upper Banach density `1` — and has natural
   density `0` in the elementary form `∀ k, eventually k * count ≤ N`.
   So block existence plus density alone cannot purchase a specified
   omitted caller.
3. Fixed-word adjacent merger: a common parity word of length `s` at
   both `B` and `B + 288` forces `2^s ∣ 288`, hence `s ≤ 5`; and a
   same-word affine merger `T^s (B + 288) = T^s B` for all `B` of the
   form `82 + 288h` is impossible, since the intercept gap is
   `288 * 3^o ≠ 0`.  Slope equality `2^t * 3^o = 2^s * 3^o'` forces
   `s = t` and `o = o'`.

Connection: this rules out density/block transfer as a mechanism for
`Q(B)` on remaining Source callers in the row-314 callback route
(`Row314Ray40ThreeGates.open_steps_iff` at
`Row314ResidualBuyerRank.rank`).  It does not prove `noDivergentOrbit`
or `noNontrivialCycle`, and neither callback is discharged.  Explicit
remaining links: identification of the trit balls / offsets with the
actual licence balls of n-fb4bec309d, identification of the affine word
data with the actual shortcut map, an arithmetic coupling or dependency
edge at omitted callers, both callbacks, ChartAsk.
-/

namespace AdjacentBlockNoTransfer

/-- Same trit ball of precision `L`: same residue mod `3^L`. -/
def SameBall (L x y : ℕ) : Prop := x ≡ y [MOD 3 ^ L]

theorem three_pow_not_dvd_two_pow {L J : ℕ} (hL : 1 ≤ L) :
    ¬ 3 ^ L ∣ 2 ^ J := by
  intro h
  have h3 : 3 ∣ 2 ^ J := dvd_trans (by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    exact ⟨3 ^ m, by simp [pow_succ']⟩) h
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3)
  norm_num at this

/-- Adjacent dyadic offsets never share a licence ball of precision
`L ≥ 1`, in particular precision `2a + 125`. -/
theorem adjacent_not_same_ball {L J a : ℕ} (hL : 1 ≤ L) :
    ¬ SameBall L a (a + 2 ^ J) := by
  intro h
  have hdvd : 3 ^ L ∣ (a + 2 ^ J) - a :=
    (Nat.modEq_iff_dvd' (Nat.le_add_right a _)).mp h
  rw [Nat.add_sub_cancel_left] at hdvd
  exact three_pow_not_dvd_two_pow hL hdvd

theorem adjacent_not_same_licence {a J x : ℕ} :
    ¬ SameBall (2 * a + 125) x (x + 2 ^ J) :=
  adjacent_not_same_ball (by omega)

/-- General form: offsets `a + i * 2^J`, `a + k * 2^J` in the same ball
of precision `L` with `k - i < 3^L` force `i = k`.  Hence a block of
length `< 3^L` contains at most one point of the ball: a fully paid
block is paid by distinct licences, one per offset. -/
theorem eq_of_same_ball {L J a i k : ℕ} (hik : i ≤ k)
    (hgap : k - i < 3 ^ L)
    (h : SameBall L (a + i * 2 ^ J) (a + k * 2 ^ J)) : i = k := by
  have hle : a + i * 2 ^ J ≤ a + k * 2 ^ J := by
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul_right _ hik
  have hdvd : 3 ^ L ∣ (a + k * 2 ^ J) - (a + i * 2 ^ J) :=
    (Nat.modEq_iff_dvd' hle).mp h
  have hdiff : (a + k * 2 ^ J) - (a + i * 2 ^ J) = (k - i) * 2 ^ J := by
    rw [Nat.add_sub_add_left, Nat.sub_mul]
  rw [hdiff] at hdvd
  have hcop : Nat.Coprime (3 ^ L) (2 ^ J) :=
    Nat.Coprime.pow L J (by decide)
  have hdvd' : 3 ^ L ∣ k - i := hcop.dvd_of_dvd_mul_right hdvd
  have : k - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hgap
  omega

/-- The countermodel paid set: blocks `[M + n^4, M + n^4 + n)` for all
`n`.  It omits `[0, M)`. -/
def blockSet (M : ℕ) : Set ℕ :=
  {x | ∃ n, M + n ^ 4 ≤ x ∧ x < M + n ^ 4 + n}

theorem blockSet_omits {M x : ℕ} (hx : x < M) : x ∉ blockSet M := by
  rintro ⟨n, h1, -⟩
  omega

/-- Arbitrarily long full blocks: the elementary form of upper Banach
density `1`. -/
theorem blockSet_long_blocks (M n : ℕ) :
    ∀ i < n, M + n ^ 4 + i ∈ blockSet M := by
  intro i hi
  exact ⟨n, by omega, by omega⟩

/-- Counting function `|P ∩ [0, N]|`. -/
noncomputable def count (P : Set ℕ) (N : ℕ) : ℕ :=
  letI : DecidablePred (· ∈ P) := Classical.decPred _
  (Finset.filter (· ∈ P) (Finset.range (N + 1))).card

theorem count_blockSet_le (M N : ℕ) :
    count (blockSet M) N ≤
      (Nat.sqrt (Nat.sqrt N) + 1) * Nat.sqrt (Nat.sqrt N) := by
  classical
  set t := Nat.sqrt (Nat.sqrt N) with ht
  have hsub : Finset.filter (· ∈ blockSet M) (Finset.range (N + 1)) ⊆
      (Finset.range (t + 1)).biUnion
        (fun n => Finset.Ico (M + n ^ 4) (M + n ^ 4 + n)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxN, n, hn1, hn2⟩ := hx
    have hn4 : n ^ 4 ≤ N := by omega
    have hn2le : n ^ 2 ≤ Nat.sqrt N := by
      by_contra hcon
      have h1 : Nat.sqrt N + 1 ≤ n ^ 2 := by omega
      have h2 : N < (Nat.sqrt N + 1) ^ 2 := by
        simpa [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt N
      have h3 : (Nat.sqrt N + 1) ^ 2 ≤ (n ^ 2) ^ 2 :=
        Nat.pow_le_pow_left h1 2
      have h4 : (n ^ 2) ^ 2 = n ^ 4 := by ring
      omega
    have hnt : n ≤ t := by
      by_contra hcon
      have h1 : t + 1 ≤ n := by omega
      have h2 : Nat.sqrt N < (t + 1) ^ 2 := by
        simpa [pow_two, Nat.succ_eq_add_one, ht] using Nat.lt_succ_sqrt (Nat.sqrt N)
      have h3 : (t + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
    exact ⟨n, by omega, hn1, hn2⟩
  calc count (blockSet M) N
      ≤ ((Finset.range (t + 1)).biUnion
          (fun n => Finset.Ico (M + n ^ 4) (M + n ^ 4 + n))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ n ∈ Finset.range (t + 1),
          (Finset.Ico (M + n ^ 4) (M + n ^ 4 + n)).card :=
        Finset.card_biUnion_le
    _ = ∑ n ∈ Finset.range (t + 1), n := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Nat.card_Ico]
        omega
    _ ≤ ∑ _n ∈ Finset.range (t + 1), t :=
        Finset.sum_le_sum (fun n hn => by
          simp only [Finset.mem_range] at hn; omega)
    _ = (t + 1) * t := by simp [Finset.sum_const, Finset.card_range]

/-- Natural density `0`, elementary form: for every `k`, eventually
`k * count ≤ N`. -/
theorem blockSet_density_zero (M k : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, k * count (blockSet M) N ≤ N := by
  refine ⟨max (4 * k ^ 2) 1, fun N hN => ?_⟩
  have hN1 : 4 * k ^ 2 ≤ N := le_trans (le_max_left _ _) hN
  set t := Nat.sqrt (Nat.sqrt N) with ht
  have ht2 : t ^ 2 ≤ Nat.sqrt N := by
    simpa [pow_two, ht] using Nat.sqrt_le (Nat.sqrt N)
  have hs2 : Nat.sqrt N ^ 2 ≤ N := by
    simpa [pow_two] using Nat.sqrt_le N
  have hcount : count (blockSet M) N ≤ 2 * Nat.sqrt N := by
    have h := count_blockSet_le M N
    rw [← ht] at h
    have hle : (t + 1) * t ≤ 2 * t ^ 2 := by
      cases t with
      | zero => simp
      | succ t =>
        have : (t + 1 + 1) * (t + 1) ≤ 2 * (t + 1) ^ 2 := by
          nlinarith [Nat.zero_le t]
        exact this
    omega
  have hsqrt : 2 * k ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    nlinarith [hN1]
  calc k * count (blockSet M) N ≤ k * (2 * Nat.sqrt N) :=
        Nat.mul_le_mul_left k hcount
    _ = (2 * k) * Nat.sqrt N := by ring
    _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul_right _ hsqrt
    _ = Nat.sqrt N ^ 2 := by ring
    _ ≤ N := hs2

/-- Countermodel package: a paid set with arbitrarily long blocks and
density zero omitting a prescribed finite interval `[A, B)`.  Hence
block/density data alone cannot purchase a specified omitted caller. -/
theorem exists_countermodel (A B : ℕ) :
    ∃ P : Set ℕ,
      (∀ x, A ≤ x → x < B → x ∉ P) ∧
      (∀ n, ∃ a, ∀ i < n, a + i ∈ P) ∧
      (∀ k, ∃ N₀, ∀ N ≥ N₀, k * count P N ≤ N) := by
  refine ⟨blockSet B, fun x _ hxB => blockSet_omits hxB,
    fun n => ⟨B + n ^ 4, blockSet_long_blocks B n⟩,
    fun k => blockSet_density_zero B k⟩

/-- A common parity word of length `s` at both `B` and `B + 288`
(same residue `r` mod `2^s`) forces `2^s ∣ 288`. -/
theorem two_pow_dvd_288_of_common_word {s B r : ℕ}
    (h1 : B ≡ r [MOD 2 ^ s]) (h2 : B + 288 ≡ r [MOD 2 ^ s]) :
    2 ^ s ∣ 288 := by
  have h : B ≡ B + 288 [MOD 2 ^ s] := h1.trans h2.symm
  have hdvd : 2 ^ s ∣ (B + 288) - B :=
    (Nat.modEq_iff_dvd' (Nat.le_add_right B 288)).mp h
  rwa [Nat.add_sub_cancel_left] at hdvd

theorem le_five_of_two_pow_dvd_288 {s : ℕ} (h : 2 ^ s ∣ 288) : s ≤ 5 := by
  by_contra hcon
  have h6 : 6 ≤ s := by omega
  have h64 : 2 ^ 6 ∣ 2 ^ s := Nat.pow_dvd_pow 2 h6
  have : 2 ^ 6 ∣ 288 := dvd_trans h64 h
  norm_num at this

/-- Fixed-word adjacent merger impossibility: same word length `s`,
same odd count `o`, same intercept `c` cannot merge `B + 288` with `B`
for `B = 82 + 288h`, at any `h` — the intercept gap is `288 * 3^o`. -/
theorem no_fixed_word_merger {s o c h : ℕ} {Y : ℕ}
    (h1 : 2 ^ s * Y = 3 ^ o * (82 + 288 * h + 288) + c)
    (h2 : 2 ^ s * Y = 3 ^ o * (82 + 288 * h) + c) : False := by
  have h3 : 0 < 3 ^ o := pow_pos (by norm_num) o
  nlinarith [h1, h2, h3]

/-- Slope equality forces equal word lengths and odd counts. -/
theorem slope_eq {s t o o' : ℕ}
    (h : 2 ^ t * 3 ^ o = 2 ^ s * 3 ^ o') : s = t ∧ o = o' := by
  have h2 : (2 ^ t * 3 ^ o).factorization 2 =
      (2 ^ s * 3 ^ o').factorization 2 := by rw [h]
  have h3 : (2 ^ t * 3 ^ o).factorization 3 =
      (2 ^ s * 3 ^ o').factorization 3 := by rw [h]
  have e22 : Nat.factorization 2 2 = 1 :=
    Nat.Prime.factorization_self (by norm_num)
  have e33 : Nat.factorization 3 3 = 1 :=
    Nat.Prime.factorization_self (by norm_num)
  have e32 : Nat.factorization 3 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have e23 : Nat.factorization 2 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp [Nat.factorization_mul, e22, e33, e32, e23] at h2 h3
  omega

#print axioms adjacent_not_same_licence
#print axioms eq_of_same_ball
#print axioms exists_countermodel
#print axioms le_five_of_two_pow_dvd_288
#print axioms no_fixed_word_merger
#print axioms slope_eq

end AdjacentBlockNoTransfer
