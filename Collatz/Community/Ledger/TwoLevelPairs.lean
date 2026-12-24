import Mathlib
import Collatz.Community.Ledger.TwoLevelWindowCycle
import Collatz.Community.Ledger.TwoLevelPairCount

/-!
# Two-level cycles: the window count (*) with the seven-pair saving (part 29, §3)

Rank model as in `TwoLevelOneSign`, `K + 3 ≤ S < 2K`, `3K ≤ 2S`, and the cycle fact
`hup : (j+S)/K = 1 → F_j ≤ F_{Tj}` (no advance rises on a gap-1 edge since `e_i ≥ 1`).
On a gap-1 edge `j → Tj` whose neighbor `j+1 → Tj+1` stays adjacent, the digits `c_j` and
`c_{Tj}` are not opposite (`no_opposite`). For a retained endpoint the constrained window edges
are the gap-1 edges among the first `n - 1` (template `tau`); no two are consecutive (`adj`), and
by telescoping the template their number is at least `k` when `K k + (n-1) S ≤ 2 (n-1) K`
(`ones_ge`). So the digit lists of one cut class lie in `TwoLevelPairCount.C n tau`, of size at most
`N = 7^k 3^{n-2k}`, and `K - n ≤ N((D_K - D_0)/3^n + n + 1) + #{j < K : E_j = 0}`
(`window_cycle7`).
-/

namespace CollatzConjecture.TwoLevelPairs

open Finset TwoLevelOneSign TwoLevelWindowCycle TwoLevelPairCount

theorem prod_ne (a b c d : ℤ) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
    (hd : d = 1 ∨ d = 2) (h1 : a ≤ c) (h2 : b ≤ d) : (b - a) * (d - c) ≠ -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> norm_num at *

theorem no_opposite {K S : ℕ} (hK : 0 < K) {F : ℕ → ℤ} (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hup : ∀ j < K, (j + S) / K = 1 → F j ≤ F ((j + S) % K)) {j : ℕ} (hj : j + 1 < K)
    (hT : (j + S) % K + 1 < K) (hb : (j + S) / K = 1) :
    dif F j * dif F ((j + S) % K) ≠ -1 := by
  have e1 := Nat.mod_add_div (j + S) K
  rw [hb, mul_one] at e1
  have e2 : j + 1 + S = ((j + S) % K + 1) + K * 1 := by omega
  have hb' : (j + 1 + S) / K = 1 := by
    rw [e2, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hT]
  have hm' : (j + 1 + S) % K = (j + S) % K + 1 := by
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hT]
  have u1 := hup j (by omega) hb
  have u2 := hup (j + 1) hj hb'
  rw [hm'] at u2
  unfold dif
  exact prod_ne _ _ _ _ (hF j (by omega)) (hF (j + 1) hj) (hF _ (by omega)) (hF _ hT) u1 u2

/-- Template of the window ending at `x`: edge `t` (out of `back x (n-t)`) has gap 1. -/
def tau (K S n x : ℕ) : ℕ → Bool := fun t => decide (S - K ≤ back K S x (n - 1 - t))

theorem tele {K S : ℕ} (hK : 0 < K) (hS : S ≤ 2 * K) (x a : ℕ) : ∀ M,
    K * (∑ u ∈ range M, (back K S x (a + u + 1) + S) / K) + back K S x a =
      back K S x (a + M) + M * S
  | 0 => by simp
  | M + 1 => by
    have ih := tele hK hS x a M
    have e1 := Nat.mod_add_div (back K S x (a + M + 1) + S) K
    rw [back_succ (K := K) (S := S) hS] at e1
    rw [sum_range_succ, mul_add, show a + (M + 1) = a + M + 1 by ring]
    nlinarith

theorem ones_ge {K S n k : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) (x : ℕ)
    (hk : K * k + (n - 1) * S ≤ 2 * (n - 1) * K) : k ≤ ones n (tau K S n x) := by
  have ht := tele (S := S) hK (by omega) x 1 (n - 1)
  have hsplit : ∀ u, (back K S x (1 + u + 1) + S) / K +
      (if S - K ≤ back K S x (1 + u) then 1 else 0) = 2 := by
    intro u
    have v := b_val hK h1 hS (back_lt (S := S) hK x (1 + u + 1))
    rw [back_succ (K := K) (S := S) (by omega)] at v
    split_ifs <;> omega
  have hsum : ∑ u ∈ range (n - 1), (back K S x (1 + u + 1) + S) / K +
      ∑ u ∈ range (n - 1), (if S - K ≤ back K S x (1 + u) then 1 else 0) = 2 * (n - 1) := by
    rw [← sum_add_distrib, sum_congr rfl (fun u _ => hsplit u), sum_const, card_range,
      smul_eq_mul, mul_comm]
  have hones : ones n (tau K S n x) =
      ∑ u ∈ range (n - 1), (if S - K ≤ back K S x (1 + u) then 1 else 0) := by
    unfold ones
    rw [card_filter, ← sum_range_reflect]
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    simp only [tau, decide_eq_true_eq]
    rw [show n - 1 - (n - 1 - 1 - t) = 1 + t by omega]
  have hb1 := back_lt (S := S) hK x (1 + (n - 1))
  have hb0 : 0 ≤ back K S x 1 := Nat.zero_le _
  rw [hones]
  set A := ∑ u ∈ range (n - 1), (back K S x (1 + u + 1) + S) / K
  set B := ∑ u ∈ range (n - 1), (if S - K ≤ back K S x (1 + u) then 1 else 0)
  have hKA : K * A + K * B = K * (2 * (n - 1)) := by rw [← mul_add, hsum]
  by_contra hlt
  push_neg at hlt
  have : K * B + K ≤ K * k := by nlinarith
  nlinarith

theorem adj {K S n x : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) (h32 : 3 * K ≤ 2 * S)
    (t : ℕ) (ht : t + 2 < n) (h0 : tau K S n x t = true) : tau K S n x (t + 1) = false := by
  simp only [tau, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at h0 ⊢
  have hm : n - 1 - t = (n - 1 - (t + 1)) + 1 := by omega
  rw [hm] at h0
  have v := b_val hK h1 hS (back_lt (S := S) hK x (n - 1 - (t + 1) + 1 + 1))
  have w := b_val hK h1 hS (back_lt (S := S) hK x (n - 1 - (t + 1) + 1))
  rw [back_succ (K := K) (S := S) (by omega)] at v w
  have e1 := Nat.mod_add_div (back K S x (n - 1 - (t + 1) + 1 + 1) + S) K
  have e2 := Nat.mod_add_div (back K S x (n - 1 - (t + 1) + 1) + S) K
  rw [back_succ (K := K) (S := S) (by omega)] at e1 e2
  have hb := back_lt (S := S) hK x (n - 1 - (t + 1) + 1 + 1)
  have hb' := back_lt (S := S) hK x (n - 1 - (t + 1) + 1)
  have hb'' := back_lt (S := S) hK x (n - 1 - (t + 1))
  by_contra hc
  push_neg at hc
  rcases v with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;> rcases w with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;>
    rw [v1] at e1 <;> rw [w1] at e2 <;> omega

theorem key_C {K S n : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {F : ℕ → ℤ}
    (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hup : ∀ j < K, (j + S) / K = 1 → F j ≤ F ((j + S) % K))
    {e : ℕ} (he : e ∈ retained K S n) : key K S n F e ∈ C n (tau K S n e) := by
  rw [C, mem_filter, Fintype.mem_piFinset]
  have hm := key_mem hK (by omega) hF he
  rw [Fintype.mem_piFinset] at hm
  refine ⟨fun t => ?_, ?_⟩
  · have := hm t
    simp only [mem_insert, mem_singleton] at this
    rw [mem_Icc]; omega
  · intro t ht hτ
    simp only [tau, decide_eq_true_eq] at hτ
    have hnt : n - t = (n - (t + 1)) + 1 := by omega
    have r1 := retained_back hK (by omega) he (m := n - t) (mem_Icc.2 ⟨by omega, by omega⟩)
    have r2 := retained_back hK (by omega) he (m := n - (t + 1)) (mem_Icc.2 ⟨by omega, by omega⟩)
    have hb := back_lt (S := S) hK e (n - t)
    have hb2 := back_lt (S := S) hK e (n - (t + 1))
    have hT : (back K S e (n - t) + S) % K = back K S e (n - (t + 1)) := by
      rw [hnt, back_succ (K := K) (S := S) (by omega)]
    have v := b_val hK h1 hS hb
    rw [hT] at v
    have hq : (back K S e (n - t) + S) / K = 1 := by
      rw [show n - 1 - t = n - (t + 1) by omega] at hτ; omega
    have := no_opposite hK hF hup (j := back K S e (n - t)) (by omega) (by rw [hT]; omega) hq
    rw [hT] at this
    simpa [key] using this

theorem pow_anti {k a n : ℕ} (hka : k ≤ a) (ha : 2 * a ≤ n) :
    7 ^ a * 3 ^ (n - 2 * a) ≤ 7 ^ k * 3 ^ (n - 2 * k) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = k + d := ⟨a - k, by omega⟩
  have h7 : 7 ^ d ≤ 9 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have e1 : n - 2 * k = (n - 2 * (k + d)) + 2 * d := by omega
  rw [e1, pow_add, pow_add, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num]
  calc 7 ^ k * 7 ^ d * 3 ^ (n - 2 * (k + d)) = 7 ^ k * 3 ^ (n - 2 * (k + d)) * 7 ^ d := by ring
    _ ≤ 7 ^ k * 3 ^ (n - 2 * (k + d)) * 9 ^ d := Nat.mul_le_mul_left _ h7
    _ = _ := by ring

theorem C_card {K S n k : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) (h32 : 3 * K ≤ 2 * S)
    (hk : K * k + (n - 1) * S ≤ 2 * (n - 1) * K) (x : ℕ) :
    (C n (tau K S n x)).card ≤ 7 ^ k * 3 ^ (n - 2 * k) := by
  have h := card_C n (tau K S n x)
  have he := kk_eq n (tau K S n x) (fun t ht h0 => adj hK h1 hS h32 t ht h0)
  have hge := ones_ge (n := n) hK h1 hS x hk
  rw [he] at h
  have hle := kk_le n (tau K S n x)
  rw [he] at hle
  exact le_trans h (pow_anti hge hle)

/-- The window count with per-class key sets of size at most `N`. -/
theorem window_count2 {α : Type*} [DecidableEq α] {K r : ℕ} (R : Finset ℕ) (D : ℕ → ℤ)
    (key : ℕ → α) (P : ℕ → Finset α) (p : ℕ → ℕ) {m W N : ℤ} (hm : 0 < m) (hN : 0 ≤ N)
    (hmono : ∀ i j, i ≤ j → j ≤ K → D i ≤ D j) (hR : ∀ e ∈ R, e < K)
    (hP : ∀ i < r, ∀ e ∈ R, p i ≤ e → e < p (i + 1) → key e ∈ P i)
    (hPc : ∀ i < r, ((P i).card : ℤ) ≤ N) (hp0 : p 0 = 0) (hpr : p r = K)
    (hpm : ∀ i < r, p i ≤ p (i + 1)) (hpK : ∀ i ≤ r, p i ≤ K) (hW : D K - D 0 ≤ W)
    (hcls : ∀ i < r, ∀ e ∈ R, ∀ e' ∈ R, p i ≤ e → e < p (i + 1) → p i ≤ e' → e' < p (i + 1) →
      key e = key e' → D e ≡ D e' [ZMOD m]) :
    (R.card : ℤ) ≤ N * (W / m + r) +
      ((range K).filter (fun j => D (j + 1) = D j)).card := by
  classical
  set Ri : ℕ → Finset ℕ := fun i => R.filter (fun e => p i ≤ e ∧ e < p (i + 1)) with hRi
  have hsub : R.image D ⊆ (range r).biUnion (fun i => (Ri i).image D) := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    obtain ⟨i, hi, h1, h2⟩ := TwoLevelCount.cover hp0 hpr (hR e he)
    exact mem_biUnion.2 ⟨i, mem_range.2 hi, mem_image.2 ⟨e, mem_filter.2 ⟨he, h1, h2⟩, rfl⟩⟩
  have hV : ((R.image D).card : ℤ) ≤ ∑ i ∈ range r, (((Ri i).image D).card : ℤ) := by
    exact_mod_cast le_trans (card_le_card hsub) card_biUnion_le
  have hci : ∀ i < r, (((Ri i).image D).card : ℤ) ≤
      N * ((D (p (i + 1)) - D (p i)) / m + 1) := by
    intro i hi
    have hw : 0 ≤ D (p (i + 1)) - D (p i) := by
      have := hmono (p i) (p (i + 1)) (hpm i hi) (hpK (i + 1) (by omega)); linarith
    have hq : 0 ≤ (D (p (i + 1)) - D (p i)) / m + 1 := by
      have := Int.ediv_nonneg hw hm.le; linarith
    have hcc := TwoLevelCount.class_count (Ri i) D key (P i)
      (fun e he => hP i hi e (mem_filter.1 he).1 (mem_filter.1 he).2.1 (mem_filter.1 he).2.2)
      (a := D (p i)) hm hw
      (by
        intro e he
        obtain ⟨heR, h1, h2⟩ := mem_filter.1 he
        have a1 := hmono (p i) e h1 (le_of_lt (hR e heR))
        have a2 := hmono e (p (i + 1)) h2.le (hpK (i + 1) (by omega))
        constructor <;> linarith)
      (by
        intro e he e' he' hk
        obtain ⟨heR, h1, h2⟩ := mem_filter.1 he
        obtain ⟨he'R, h1', h2'⟩ := mem_filter.1 he'
        exact hcls i hi e heR e' he'R h1 h2 h1' h2' hk)
    have := mul_le_mul_of_nonneg_right (hPc i hi) hq
    linarith
  have hsumw : ∑ i ∈ range r, (D (p (i + 1)) - D (p i)) ≤ W := by
    rw [sum_range_sub (fun i => D (p i)) r, hpr, hp0]; exact hW
  have hstar := TwoLevelStar.sum_count hN hm
    (fun i => D (p (i + 1)) - D (p i)) (fun i => (((Ri i).image D).card : ℤ)) hsumw hci
  have hval := TwoLevelCount.values_le R D hmono hR
  have hval' : (R.card : ℤ) ≤ ((R.image D).card : ℤ) +
      (((range K).filter (fun j => D (j + 1) = D j)).card : ℤ) := by exact_mod_cast hval
  linarith

/-- **The window count (*) with the seven-pair saving** on the rank model. -/
theorem window_cycle7 {K S n k : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K)
    (h32 : 3 * K ≤ 2 * S) (hk : K * k + (n - 1) * S ≤ 2 * (n - 1) * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hup : ∀ j < K, (j + S) / K = 1 → F j ≤ F ((j + S) % K))
    (hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j) :
    (K : ℤ) - n ≤ (7 ^ k * 3 ^ (n - 2 * k) : ℕ) * ((dif Y K - dif Y 0) / 3 ^ n + (n + 1)) +
      ((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card := by
  classical
  set R := retained K S n
  set p : ℕ → ℕ := fun i => ((range K).filter (fun j => cnt K S n j < i)).card with hp
  have hseg : ∀ i, ∀ e < K, (cnt K S n e < i ↔ e < p i) := by
    intro i e he
    constructor
    · intro hlt
      have : range (e + 1) ⊆ (range K).filter (fun j => cnt K S n j < i) := by
        intro j hj
        rw [mem_range] at hj
        exact mem_filter.2 ⟨mem_range.2 (by omega),
          lt_of_le_of_lt (cnt_mono (by omega)) hlt⟩
      have := card_le_card this
      simp only [card_range] at this
      simp only [hp]; omega
    · intro hlt
      by_contra hn
      push_neg at hn
      have : (range K).filter (fun j => cnt K S n j < i) ⊆ range e := by
        intro j hj
        rw [mem_filter, mem_range] at hj
        rw [mem_range]
        by_contra hje
        push_neg at hje
        have := cnt_mono (K := K) (S := S) (n := n) hje
        omega
      have := card_le_card this
      simp only [card_range] at this
      simp only [hp] at hlt; omega
  have hp0 : p 0 = 0 := by simp [hp]
  have hpr : p (n + 1) = K := by
    simp only [hp]
    rw [filter_true_of_mem (fun j _ => Nat.lt_succ_of_le cnt_le), card_range]
  have hpK : ∀ i, p i ≤ K := fun i => by
    simp only [hp]; exact le_trans (card_filter_le _ _) (by simp)
  have hpm : ∀ i, p i ≤ p (i + 1) := fun i => by
    simp only [hp]
    apply card_le_card
    intro j hj; rw [mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩
  have hR : ∀ e ∈ R, e < K := fun e he => retained_lt he
  have hcls_of : ∀ i e, e < K → p i ≤ e → e < p (i + 1) → cnt K S n e = i := by
    intro i e he a1 a2
    have x := (hseg i e he).not.2 (by omega)
    have y := (hseg (i + 1) e he).2 a2
    omega
  have hm3 : (0 : ℤ) < 3 ^ n := by positivity
  have hwc := window_count2 (r := n + 1) R (dif Y) (key K S n F)
    (fun i => C n (tau K S n (p i))) p (W := dif Y K - dif Y 0)
    (N := ((7 ^ k * 3 ^ (n - 2 * k) : ℕ) : ℤ)) hm3 (by positivity) hmono hR
    (by
      intro i _ e he a1 a2
      have hc := key_C hK h1 hS hF hup he
      have hpi : p i < K := lt_of_le_of_lt a1 (hR e he)
      have hce := hcls_of i e (hR e he) a1 a2
      have hcp := hcls_of i (p i) hpi le_rfl (by omega)
      have hτ : ∀ t, t + 1 < n → tau K S n e t = tau K S n (p i) t := by
        intro t ht
        have := template hK h1 hS a1 (hR e he) (hcp.trans hce.symm) (m := n - 1 - t) (by omega)
        simp only [tau]
        rw [decide_eq_decide]
        omega
      show key K S n F e ∈ C n (tau K S n (p i))
      rw [C, mem_filter] at hc ⊢
      refine ⟨hc.1, fun t ht h0 => hc.2 t ht ?_⟩
      rw [hτ t ht]; exact h0)
    (fun i _ => by
      show ((C n (tau K S n (p i))).card : ℤ) ≤ _
      exact_mod_cast C_card hK h1 hS h32 hk (p i)) hp0 hpr (fun i _ => hpm i)
    (fun i _ => hpK i) le_rfl (by
      intro i _ e he e' he' a1 a2 a3 a4 hkey
      have c1 := hcls_of i e (hR e he) a1 a2
      have c2 := hcls_of i e' (hR e' he') a3 a4
      rcases le_total e e' with hle | hle
      · have := residue hK h1 hS hYd hFd hrec hle (hR e' he') (c1.trans c2.symm) hkey
        exact (Int.modEq_iff_dvd.2 (by rw [← neg_sub]; exact (dvd_neg).2 this))
      · have := residue hK h1 hS hYd hFd hrec hle (hR e he) (c2.trans c1.symm) hkey.symm
        exact (Int.modEq_iff_dvd.2 this))
  have hRc := retained_card (K := K) (S := S) (n := n)
  have hRc' : (K : ℤ) ≤ (R.card : ℤ) + n := by exact_mod_cast hRc
  push_cast at hwc ⊢
  linarith

end CollatzConjecture.TwoLevelPairs
