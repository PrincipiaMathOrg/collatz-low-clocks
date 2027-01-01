import Mathlib
import Collatz.Community.Ledger.TwoLevelWindowCycle
import Collatz.Community.Ledger.TwoLevelZeroBound

/-!
# Two-level cycles: at most `2L` zeros of `E` on the rank model (part 29, §2)

Rank model as in `TwoLevelOneSign`, `K + 3 ≤ S < 2K`, `D = ∂Y` nonzero with `|D_r| < 3^L`.
If `E_e = 0` and the predecessors `back e m` (`1 ≤ m ≤ L`) avoid the two cut ranks `K-2, K-1`,
the zero pulls back along the chain (`3E_j = -(∂²F)_j`, `|∂²F_j| ≤ 2`), every digit on the
chain vanishes, and `3^L ∣ D_e` (`TwoLevelZeroBound.pow3_dvd`), contradicting `0 < |D_e| < 3^L`.
So each zero `e` is `(v + cut m) mod K` for some `1 ≤ m ≤ L`, `v ∈ {K-2, K-1}`, and
`#{e < K : E_e = 0} ≤ 2L` (`zero_count`).
-/

namespace CollatzConjecture.TwoLevelZeroCount

open Finset TwoLevelOneSign TwoLevelWindowCycle

theorem e_rel {K S : ℕ} (hK : 0 < K) {Y F : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hFd : ∀ n, F (n + K) = 2 * F n) (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (r : ℕ) :
    2 ^ ((r + S) / K) * dif (dif Y) ((r + S) % K) = 3 * dif (dif Y) r + dif (dif F) r := by
  have hall := rec_all hK hYd hFd hrec
  have := rank_rel (dif_dbl (dif_dbl hYd)) (dif_rec (dif_rec hall)) r
  unfold tr at this
  exact this

/-- One pull-back step off the cuts: a zero of `E` at `T j` gives `E_j = 0` and `c_j = 0`. -/
theorem pull {K S : ℕ} (hK : 0 < K) {Y F : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hFd : ∀ n, F (n + K) = 2 * F n) (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) {j : ℕ} (hj : j + 3 ≤ K)
    (h0 : dif (dif Y) ((j + S) % K) = 0) : dif (dif Y) j = 0 ∧ dif F j = 0 := by
  have hr := e_rel hK hYd hFd hrec j
  rw [h0, mul_zero] at hr
  have a := hF j (by omega)
  have b := hF (j + 1) (by omega)
  have c := hF (j + 2) (by omega)
  have hE : dif (dif Y) j = 0 := by
    have hf := f_ord hF hj
    unfold dif at hf hr ⊢
    omega
  refine ⟨hE, ?_⟩
  rw [hE] at hr
  unfold dif at hr ⊢
  rw [show j + 1 + 1 = j + 2 by ring] at hr
  omega

theorem chain_zero {K S : ℕ} (hK : 0 < K) (hS : S ≤ 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2) {e : ℕ}
    (he : e < K) (h0 : dif (dif Y) e = 0) {L : ℕ}
    (hav : ∀ m, 1 ≤ m → m ≤ L → back K S e m + 3 ≤ K) :
    ∀ m ≤ L, dif (dif Y) (back K S e m) = 0 ∧ (1 ≤ m → dif F (back K S e m) = 0)
  | 0, _ => by rw [back_zero he]; exact ⟨h0, fun h => absurd h (by omega)⟩
  | m + 1, hm => by
    have ih := chain_zero hK hS hYd hFd hrec hF he h0 hav m (by omega)
    have := pull hK hYd hFd hrec hF (hav (m + 1) (by omega) hm)
      (by rw [back_succ (K := K) (S := S) hS]; exact ih.1)
    exact ⟨this.1, fun _ => this.2⟩

theorem zero_off_cuts {K S L : ℕ} (hK : 0 < K) (hS : S ≤ 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hDne : ∀ r < K, dif Y r ≠ 0) (hDL : ∀ r < K, |dif Y r| < 3 ^ L) {e : ℕ} (he : e < K)
    (h0 : dif (dif Y) e = 0) : ∃ m, 1 ≤ m ∧ m ≤ L ∧ K < back K S e m + 3 := by
  by_contra hno
  have hav : ∀ m, 1 ≤ m → m ≤ L → back K S e m + 3 ≤ K := by
    intro m h1 h2
    by_contra h
    exact hno ⟨m, h1, h2, by omega⟩
  have hc := chain_zero hK hS hYd hFd hrec hF he h0 hav
  have hd : ∀ k < L, 2 ^ ((back K S e (L - k) + S) / K) * dif Y (back K S e (L - (k + 1)))
      = 3 * dif Y (back K S e (L - k)) := by
    intro k hk
    have hLk : L - k = (L - (k + 1)) + 1 := by omega
    have hr := d_rel hK hYd hFd hrec (back K S e (L - k))
    rw [(hc (L - k) (by omega)).2 (by omega), add_zero] at hr
    rw [hLk, back_succ (K := K) (S := S) hS] at hr
    rw [hLk]; exact hr
  have h3 := TwoLevelZeroBound.pow3_dvd (d := fun k => dif Y (back K S e (L - k)))
    (b := fun k => (back K S e (L - k) + S) / K) hd L le_rfl
  have h3' : (3 : ℤ) ^ L ∣ dif Y e := by
    have : (3 : ℤ) ^ L ∣ dif Y (back K S e (L - L)) := h3
    rwa [Nat.sub_self, back_zero he] at this
  have hne := hDne e he
  have hlt := hDL e he
  obtain ⟨q, hq⟩ := h3'
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne hq
  have : (3 : ℤ) ^ L ≤ |dif Y e| := by
    rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ L)]
    have : 1 ≤ |q| := Int.one_le_abs hq0
    nlinarith [show (0 : ℤ) < 3 ^ L by positivity]
  linarith

/-- **At most `2L` zeros of `E`.** -/
theorem zero_count {K S L : ℕ} (hK : 0 < K) (hS : S ≤ 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hDne : ∀ r < K, dif Y r ≠ 0) (hDL : ∀ r < K, |dif Y r| < 3 ^ L) :
    ((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card ≤ 2 * L := by
  classical
  have hsub : (range K).filter (fun j => dif Y (j + 1) = dif Y j) ⊆
      ((Icc 1 L) ×ˢ ({K - 2, K - 1} : Finset ℕ)).image
        (fun p => (p.2 + cut K S p.1) % K) := by
    intro e he
    rw [mem_filter, mem_range] at he
    have h0 : dif (dif Y) e = 0 := by unfold dif; unfold dif at he; linarith [he.2]
    obtain ⟨m, h1, h2, h3⟩ := zero_off_cuts hK hS hYd hFd hrec hF hDne hDL he.1 h0
    have hb := back_lt (S := S) hK e m
    apply mem_image.2
    refine ⟨(m, back K S e m), mem_product.2 ⟨mem_Icc.2 ⟨h1, h2⟩, ?_⟩, ?_⟩
    · simp only [mem_insert, mem_singleton]; omega
    · rcases decomp hK hS he.1 m with h | h
      · simp only; rw [h, Nat.mod_eq_of_lt he.1]
      · simp only; rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt he.1]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((Icc 1 L) ×ˢ ({K - 2, K - 1} : Finset ℕ)).card := card_image_le
    _ ≤ L * 2 := by
      rw [card_product]
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (card_le_two)
    _ = 2 * L := by ring

end CollatzConjecture.TwoLevelZeroCount
