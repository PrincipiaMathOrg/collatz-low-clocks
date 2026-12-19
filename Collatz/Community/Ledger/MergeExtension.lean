import Collatz.Community.Ledger.SurvivorModFour
import Collatz.Community.Ledger.ShadowSlopeBridge

/-!
# Merging witnesses for `τ = 20, 24` and the extension injection `J_H(τ) ≥ W_{H-L}`

`T = shortcutStep`, `A`, `W`, `J` as in `SurvivorModFour`.

* `odd_congr`: `x ≡ y [MOD 2^n]`, `j ≤ n` ⇒ `odd j x = odd j y`.
* `iter_shift`: `T^L (a + 2^L s) = T^L a + 3^{o_L(a)} s`.
* `extend_mem`: a survivor `a ∈ A L` with `2^L < 3^{o_L(a)}`, extended by `s < 2^{H-L}` whose
  image `(T^L a + 3^{o_L(a)} s) mod 2^{H-L}` survives in `A (H-L)`, survives in `A H`.
* `J_ge_W`: a merging pair `a, a + τ ∈ A L` (same `T^L` value, same odd count `o`, `2^L < 3^o`)
  gives `W (H - L) ≤ J H τ` for every `H ≥ L`.
* `merge20`, `J20_ge`: the length-164 witness of n-a30077753a, so `J_H(20) ≥ W_{H-164}`.
* `merge24`, `J24_ge`: the length-188 witness of n-4b34007729, so `J_H(24) ≥ W_{H-188}`.

The word-level concatenation lemma for affine constants `c_b` is not stated here.
-/

namespace CollatzConjecture.MergeExtension

open ShadowClockFArithmetic (odd odd_add)
open PhiReachBound (step_even step_odd)
open SurvivorModFour (A W J)

theorem half_congr {m a b : ℕ} (h : a ≡ b [MOD 2 ^ (m + 1)]) : a / 2 ≡ b / 2 [MOD 2 ^ m] := by
  unfold Nat.ModEq at *
  rw [pow_succ'] at h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]

theorem step_congr {m x y : ℕ} (h : x ≡ y [MOD 2 ^ (m + 1)]) :
    shortcutStep x ≡ shortcutStep y [MOD 2 ^ m] ∧ x % 2 = y % 2 := by
  have h2 : x % 2 = y % 2 := Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero m)) h
  refine ⟨?_, h2⟩
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · rw [step_even hx, step_even (x := y) (by omega)]
    exact half_congr h
  · rw [step_odd hx, step_odd (x := y) (by omega)]
    exact half_congr ((h.mul_left 3).add_right 1)

theorem odd_congr (j : ℕ) : ∀ n x y, j ≤ n → x ≡ y [MOD 2 ^ n] → odd j x = odd j y := by
  induction j with
  | zero => intro n x y _ _; simp [odd]
  | succ j ih =>
    intro n x y hj h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hT, h2⟩ := step_congr h
    rw [odd.eq_2, odd.eq_2, h2, ih m _ _ (by omega) hT]

theorem iter_shift (L a s : ℕ) :
    shortcutStep^[L] (a + 2 ^ L * s) = shortcutStep^[L] a + 3 ^ odd L a * s := by
  rw [shortcutIterate_add_pow, ShadowSlopeBridge.slope_eq]

theorem extend_mem {H L a s : ℕ} (hLH : L ≤ H) (ha : a ∈ A L) (hgrow : 2 ^ L < 3 ^ odd L a)
    (hs : s < 2 ^ (H - L))
    (hy : (shortcutStep^[L] a + 3 ^ odd L a * s) % 2 ^ (H - L) ∈ A (H - L)) :
    a + 2 ^ L * s ∈ A H := by
  have ha' := Finset.mem_filter.mp ha
  have hy' := Finset.mem_filter.mp hy
  have hcong : a + 2 ^ L * s ≡ a [MOD 2 ^ L] := Nat.add_mul_mod_self_left a (2 ^ L) s
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · have haL := Finset.mem_range.mp ha'.1
    have h1 : 2 ^ L * (s + 1) ≤ 2 ^ L * 2 ^ (H - L) := Nat.mul_le_mul_left _ hs
    rw [← pow_add, Nat.add_sub_cancel' hLH, mul_add_one] at h1
    exact Finset.mem_range.mpr (by omega)
  · intro j hj1 hjH
    by_cases hjL : j ≤ L
    · rw [odd_congr j L _ a hjL hcong]
      exact ha'.2 j hj1 hjL
    · obtain ⟨k, rfl⟩ : ∃ k, j = L + k := ⟨j - L, by omega⟩
      rw [odd_add, odd_congr L L _ a le_rfl hcong, iter_shift]
      have hk := hy'.2 k (by omega) (by omega)
      set v := shortcutStep^[L] a + 3 ^ odd L a * s
      rw [odd_congr k (H - L) (v % 2 ^ (H - L)) v (by omega) (Nat.mod_modEq _ _)] at hk
      rw [pow_add, pow_add]
      first
        | exact Nat.mul_lt_mul'' hgrow hk
        | exact Nat.mul_lt_mul_of_lt_of_lt hgrow hk
        | nlinarith

theorem J_ge_W {H L a τ : ℕ} (hLH : L ≤ H) (ha : a ∈ A L) (hb : a + τ ∈ A L)
    (hmerge : shortcutStep^[L] a = shortcutStep^[L] (a + τ))
    (hodd : odd L a = odd L (a + τ)) (hgrow : 2 ^ L < 3 ^ odd L a) :
    W (H - L) ≤ J H τ := by
  let f : ℕ → ℕ := fun s => (shortcutStep^[L] a + 3 ^ odd L a * s) % 2 ^ (H - L)
  let S := (Finset.range (2 ^ (H - L))).filter (fun s => f s ∈ A (H - L))
  have hinj : ∀ s1 ∈ Finset.range (2 ^ (H - L)), ∀ s2 ∈ Finset.range (2 ^ (H - L)),
      f s1 = f s2 → s1 = s2 := by
    intro s1 h1 s2 h2 he
    have hc : 3 ^ odd L a * s1 ≡ 3 ^ odd L a * s2 [MOD 2 ^ (H - L)] :=
      Nat.ModEq.add_left_cancel' (shortcutStep^[L] a) he
    have hcop : Nat.gcd (2 ^ (H - L)) (3 ^ odd L a) = 1 :=
      Nat.Coprime.pow (H - L) (odd L a) (by norm_num)
    have hm := Nat.ModEq.cancel_left_of_coprime hcop hc
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp h1), Nat.mod_eq_of_lt (Finset.mem_range.mp h2)]
      at hm
  have hsub : A (H - L) ⊆ S.image f := by
    intro y hy
    have hyr : y ∈ Finset.range (2 ^ (H - L)) := (Finset.mem_filter.mp hy).1
    obtain ⟨s, hs, hfs⟩ := Finset.surj_on_of_inj_on_of_card_le
      (s := Finset.range (2 ^ (H - L))) (t := Finset.range (2 ^ (H - L)))
      (fun s _ => f s) (fun s _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))
      (fun s1 s2 h1 h2 he => hinj s1 h1 s2 h2 he) le_rfl y hyr
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, ?_⟩, hfs.symm⟩
    rw [← hfs]; exact hy
  have h1 : W (H - L) ≤ S.card := le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have h2 : S.card ≤ J H τ := by
    unfold J
    apply Finset.card_le_card_of_injOn (fun s => a + 2 ^ L * s)
    · intro s hs
      have hs' : s ∈ S := by first | exact hs | exact Finset.mem_coe.mp hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs'
      have hsl := Finset.mem_range.mp hs1
      have hmem := extend_mem hLH ha hgrow hsl hs2
      have hmem2 : a + τ + 2 ^ L * s ∈ A H := by
        apply extend_mem hLH hb (by rw [← hodd]; exact hgrow) hsl
        rw [← hmerge, ← hodd]; exact hs2
      have hfin : a + 2 ^ L * s ∈ (A H).filter (fun x => x + τ ∈ A H) := by
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        rwa [show a + 2 ^ L * s + τ = a + τ + 2 ^ L * s by ring]
      first | exact hfin | exact Finset.mem_coe.mpr hfin
    · intro s1 _ s2 _ he
      have he' : a + 2 ^ L * s1 = a + 2 ^ L * s2 := he
      exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel he')
  exact le_trans h1 h2

/-- Finite survivor check: `a ∈ A L` from a bounded decidable statement. -/
theorem mem_A_of_check {L a : ℕ} (hlt : a < 2 ^ L)
    (hc : ∀ j < L + 1, j = 0 ∨ 2 ^ j < 3 ^ odd j a) : a ∈ A L := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, fun j hj1 hjL => ?_⟩
  rcases hc j (by omega) with h | h
  · omega
  · exact h

/-- Seed of the `τ = 20` merging pair (length 164, `o = 104`). -/
def a20 : ℕ := 14343077289448107708600382123316392259610078621787

theorem merge20 :
    shortcutStep^[164] a20 = 25605516501288008063306469877747431942897586602284 ∧
      shortcutStep^[164] (a20 + 20) = 25605516501288008063306469877747431942897586602284 ∧
      odd 164 a20 = 104 ∧ odd 164 (a20 + 20) = 104 := by
  decide +kernel

theorem a20_mem : a20 ∈ A 164 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a20_add_mem : a20 + 20 ∈ A 164 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J20_ge {H : ℕ} (hH : 164 ≤ H) : W (H - 164) ≤ J H 20 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge20
  exact J_ge_W hH a20_mem a20_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

/-- Seed of the `τ = 24` merging pair (length 188, `o = 119`). -/
def a24 : ℕ := 92852230546005100403170064451561347640522822550937512423

theorem merge24 :
    shortcutStep^[188] a24 = 141769389075904475725433489047388142099897049268043475106 ∧
      shortcutStep^[188] (a24 + 24) =
        141769389075904475725433489047388142099897049268043475106 ∧
      odd 188 a24 = 119 ∧ odd 188 (a24 + 24) = 119 := by
  decide +kernel

theorem a24_mem : a24 ∈ A 188 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a24_add_mem : a24 + 24 ∈ A 188 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J24_ge {H : ℕ} (hH : 188 ≤ H) : W (H - 188) ≤ J H 24 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge24
  exact J_ge_W hH a24_mem a24_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeExtension
