import Collatz.Ledger.ShortcutMarkedPhase
import Collatz.Ledger.ShortcutEndpointChildren

/-! # Counting marked visits across a window containing an anchor hit -/

namespace CollatzConjecture

open Finset Function Erdos1135.Tao

set_option maxHeartbeats 1000000 in
/-- When the observed sequence agrees with an anchor sequence after a hit,
the losses from early and late hits have different coefficients. -/
theorem firstHit_window_mark_sum_lower {observed anchor : ℕ → ℝ} {h c m : ℕ}
    {θ B : ℝ} (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hobs : ∀ j, 0 ≤ observed j) (hmark : ∀ j, anchor j ≤ 1)
    (hhit : ∀ j, observed (h+j) = anchor j)
    (hprefix : ∀ k, θ * k - B ≤ ∑ j ∈ range k, anchor j) :
    θ * m - B - min (θ * m) ((1-θ) * ((c-h : ℕ) : ℝ) + θ * ((h-c : ℕ) : ℝ)) ≤
      ∑ j ∈ range m, observed (c+j) := by
  let S := ∑ j ∈ range m, observed (c+j)
  let L := (1-θ) * ((c-h : ℕ) : ℝ) + θ * ((h-c : ℕ) : ℝ)
  have hS : 0 ≤ S := sum_nonneg (fun _ _ => hobs _)
  have hlo : θ * m - B - L ≤ S := by
    by_cases hc : h ≤ c
    · let d := c-h
      have hdecomp : (∑ j ∈ range (d+m), anchor j) = (∑ j ∈ range d, anchor j) + S := by
        rw [sum_range_add]
        congr 1
        apply sum_congr rfl
        intro j _
        rw [← hhit]
        congr 1
        dsimp [d]
        omega
      have hle : (∑ j ∈ range d, anchor j) ≤ (d : ℝ) := by
        simpa using (sum_le_sum (s := range d) (fun j _ => hmark j))
      have h := hprefix (d+m)
      rw [hdecomp, Nat.cast_add] at h
      dsimp only [L]
      rw [Nat.sub_eq_zero_of_le hc, Nat.cast_zero, mul_zero, add_zero]
      change θ * m - B - (1-θ) * (d : ℝ) ≤ S
      linarith only [h, hle]
    · have hch : c ≤ h := Nat.le_of_lt (Nat.lt_of_not_ge hc)
      let d := h-c
      dsimp only [L]
      rw [Nat.sub_eq_zero_of_le hch, Nat.cast_zero, mul_zero, zero_add]
      change θ * m - B - θ * (d : ℝ) ≤ S
      by_cases hd : d ≤ m
      · let r := m-d
        have hm : m = d+r := by dsimp [r]; omega
        have hdecomp : S = (∑ j ∈ range d, observed (c+j)) + ∑ j ∈ range r, anchor j := by
          calc
            S = ∑ j ∈ range (d+r), observed (c+j) := congrArg
              (fun k => ∑ j ∈ range k, observed (c+j)) hm
            _ = _ := by
              rw [sum_range_add]
              congr 1
              apply sum_congr rfl
              intro j _
              rw [← hhit]
              congr 1
              dsimp [d]
              omega
        have h := hprefix r
        have hnon : 0 ≤ ∑ j ∈ range d, observed (c+j) := sum_nonneg (fun _ _ => hobs _)
        rw [hdecomp, hm, Nat.cast_add]
        linarith only [h, hnon]
      · have hmul : θ * (m : ℝ) ≤ θ * (d : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hd)) hθ
        linarith only [hmul, hB, hS]
  change θ * m - B - min (θ * m) L ≤ S
  rcases le_total (θ * m) L with h | h
  · rw [min_eq_left h]
    linarith only [hS, hB]
  · rwa [min_eq_right h]

/-- The marked phase reads only the four consecutive shortcut input bits. -/
theorem markedModSixteen_iff_four_shortcut_bits (n : ℕ) :
    (n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15) ↔
      Odd n ∧ Odd (shortcutStep n) ∧ (Odd (shortcutStep^[2] n) ∨ Odd (shortcutStep^[3] n)) := by
  let r := n % 16
  have hr : r < 16 := Nat.mod_lt _ (by decide)
  have hn : n = r + 2 ^ 4 * (n / 16) := (Nat.mod_add_div n 16).symm
  have hp (j : ℕ) (hj : j < 4) : Odd (shortcutStep^[j] n) ↔ Odd (shortcutStep^[j] r) := by
    have h := not_congr (shortcut_parity_before_of_add_pow hj r (n / 16))
    rw [← hn] at h
    simpa only [Nat.not_even_iff_odd] using h
  have h₀ := hp 0 (by decide)
  have h₁ := hp 1 (by decide)
  simp only [iterate_zero_apply, iterate_one] at h₀ h₁
  change (r = 7 ∨ r = 11 ∨ r = 15) ↔ _
  rw [h₀, h₁, hp 2 (by decide), hp 3 (by decide)]
  interval_cases r <;> decide

/-- The finite mod-sixteen test transfers to any observation window on a
source trajectory that reaches a forward-critical odd anchor. -/
theorem markedModSixteen_window_lower_of_anchor_hit {n a h c m : ℕ}
    (ha : Odd a) (hcritical : ∀ t, (2 : ℕ)^t ≤ 3^shortcutOddCount t a)
    (hhit : syracuse^[h] n = a) :
    let mark (x : ℕ) : ℝ := if x % 16 = 7 ∨ x % 16 = 11 ∨ x % 16 = 15 then 1 else 0
    (41/100 : ℝ) * m - 1 - min ((41/100 : ℝ) * m)
      ((59/100 : ℝ) * ((c-h : ℕ) : ℝ) + (41/100 : ℝ) * ((h-c : ℕ) : ℝ)) ≤
      ∑ j ∈ range m, mark (syracuse^[c+j] n) := by
  let mark (x : ℕ) : ℝ := if x % 16 = 7 ∨ x % 16 = 11 ∨ x % 16 = 15 then 1 else 0
  change _ ≤ ∑ j ∈ range m, mark (syracuse^[c+j] n)
  have h := firstHit_window_mark_sum_lower (h := h) (c := c) (m := m) (θ := 41/100) (B := 1)
    (observed := fun j => mark (syracuse^[j] n)) (anchor := fun j => mark (syracuse^[j] a))
    (by norm_num) (by norm_num) (fun j => by dsimp [mark]; split_ifs <;> norm_num)
    (fun j => by dsimp [mark]; split_ifs <;> norm_num)
    (fun j => by rw [Nat.add_comm h j, iterate_add_apply, hhit])
    (fun k => by
      by_cases hk : k = 0
      · simp [hk]
      · have hcount := forward_critical_markedModSixteen_lower ha hcritical (Nat.pos_of_ne_zero hk)
        let count := ((range k).filter (fun j => let r := syracuse^[j] a % 16;
          r = 7 ∨ r = 11 ∨ r = 15)).card
        change 41*k < 100*(count+1) at hcount
        have hcount' : (41 : ℝ)*k < 100*((count : ℝ)+1) := by exact_mod_cast hcount
        have hmark : (∑ j ∈ range k, mark (syracuse^[j] a)) = (count : ℝ) := by
          dsimp [mark, count]
          rw [← sum_filter]
          simp
        rw [hmark]
        linarith only [hcount'])
  norm_num at h ⊢
  exact h

#print axioms firstHit_window_mark_sum_lower
#print axioms markedModSixteen_iff_four_shortcut_bits
#print axioms markedModSixteen_window_lower_of_anchor_hit

end CollatzConjecture
