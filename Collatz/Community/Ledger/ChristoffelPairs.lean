import Mathlib
import Collatz.Community.Ledger.PositiveWeights

/-! # Theorem H: products of neighbouring Christoffel words (Plasma AI)

Completes, with `PositiveWeights`, Plasma AI's Theorem H ("Products of neighboring Christoffel
words", `thm_christoffel_pairs`, and its swap lemma `lem_cycles_christoffel_swap`) from
"Limit laws, the backward tree and orbit constraints for the Collatz map"
(github.com/plasma-ai/collatz, `paper/parts/p05_non_reaching_orbits/cycles.tex`, 2026; flagged by
@erichou's coordinator).

* `chris l k`: the lower Christoffel word, letters `⌊(i+1)k/l⌋ - ⌊ik/l⌋`, `0 ≤ i < l`
  (as `decide (i*k/l < (i+1)*k/l)`; the letter is `0` or `1` when `k ≤ l`).
* `chris_append`: for `l_a k_b - k_a l_b = 1`, `chris l_a k_a ++ chris l_b k_b = chris (l_a+l_b) (k_a+k_b)`.
* `christoffel_W`: then `W a b = 2^{l_b - 1} 3^{k_a}` (the swap `01 ↦ 10` at positions `l_b-1, l_b`);
  `christoffel_W_neg`: for `l_a k_b - k_a l_b = -1`, `W a b = -(2^{l_a-1} 3^{k_b})`.
* `theorem_H`: for Farey neighbours (`|l_a k_b - k_a l_b| = 1`) with `D a D b > 0`, every product
  `cat a b s` using both blocks, in any order, has `q = |D a| Ξ_a/g + |D b| Ξ_b/g`,
  `q ≥ max 5 (|D a| + |D b| + 1)` and `q` prime to 6.
Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.ChristoffelPairs

open CollatzConjecture.PositiveWeights

/-- The lower Christoffel word of slope `k/l`. -/
def chris (l k : ℕ) : List Bool :=
  (List.range l).map (fun i => decide (i * k / l < (i + 1) * k / l))

theorem chris_length (l k : ℕ) : (chris l k).length = l := by simp [chris]

theorem chris_get (l k i : ℕ) (h : i < (chris l k).length) :
    (chris l k)[i] = decide (i * k / l < (i + 1) * k / l) := by
  simp [chris]

theorem ones_chris_prefix (l k t : ℕ) (hk : k ≤ l) (ht : t ≤ l) :
    ones ((List.range t).map (fun i => decide (i * k / l < (i + 1) * k / l))) = t * k / l := by
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    have hl : 0 < l := by omega
    rw [List.range_succ, List.map_append, ones_append, ih (by omega)]
    have h1 : t * k / l ≤ (t + 1) * k / l := Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_succ t) le_rfl)
    have h2 : (t + 1) * k / l ≤ t * k / l + 1 := by
      have h3 : (t + 1) * k ≤ t * k + 1 * l := by nlinarith
      calc (t + 1) * k / l ≤ (t * k + 1 * l) / l := Nat.div_le_div_right h3
        _ = t * k / l + 1 := Nat.add_mul_div_right _ _ hl
    simp only [List.map_cons, List.map_nil]
    by_cases h : t * k / l < (t + 1) * k / l
    · simp [h, ones, bn]; omega
    · simp [h, ones, bn]; omega

theorem ones_chris (l k : ℕ) (hk : k ≤ l) : ones (chris l k) = k := by
  unfold chris
  rw [ones_chris_prefix l k l hk le_rfl]
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; simp; omega
  · exact Nat.mul_div_cancel_left k h

/-- `D (chris l k) = 2^l - 3^k`. -/
theorem D_chris (l k : ℕ) (hk : k ≤ l) : D (chris l k) = 2 ^ l - 3 ^ k := by
  unfold D
  rw [chris_length, ones_chris l k hk]

/-! ### Floor arithmetic for Farey neighbours -/

theorem div_eq_of_mul {m l q c : ℕ} (hc : 0 < c) (h1 : q * l * c ≤ m * c)
    (h2 : m * c < (q + 1) * l * c) : m / l = q := by
  have h1' : q * l ≤ m := Nat.le_of_mul_le_mul_right h1 hc
  have h2' : m < (q + 1) * l := Nat.lt_of_mul_lt_mul_right h2
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; simp at h2'
    · exact h
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hl).mpr h2')
  · exact (Nat.le_div_iff_mul_le hl).mpr h1'

theorem la_pos {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) : 0 < la := by
  rcases Nat.eq_zero_or_pos la with h | h
  · subst h; rw [Nat.zero_mul] at hF; omega
  · exact h

theorem kb_pos {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) : 0 < kb := by
  rcases Nat.eq_zero_or_pos kb with h | h
  · subst h; rw [Nat.mul_zero] at hF; omega
  · exact h

theorem not_dvd_b {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) {t : ℕ} (h0 : 0 < t)
    (ht : t < lb) : ¬ lb ∣ t * kb := by
  intro h
  have h' : t * (la * kb) = t * (ka * lb + 1) := by rw [hF]
  have e : t * ka * lb + t = la * (t * kb) := by nlinarith [h']
  have h2 : lb ∣ t * ka * lb + t := by rw [e]; exact Dvd.dvd.mul_left h la
  have h3 : lb ∣ t := by
    first
      | exact (Nat.dvd_add_right (dvd_mul_left lb (t * ka))).mp h2
      | exact (Nat.dvd_add_iff_right (dvd_mul_left lb (t * ka))).mpr h2
      | simpa using Nat.dvd_sub h2 (dvd_mul_left lb (t * ka))
  exact absurd (Nat.le_of_dvd h0 h3) (by omega)

theorem not_dvd_a {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) {s : ℕ} (h0 : 0 < s)
    (hs : s < la) : ¬ la ∣ s * ka := by
  intro h
  have h' : s * (la * kb) = s * (ka * lb + 1) := by rw [hF]
  have e : s * ka * lb + s = la * (s * kb) := by nlinarith [h']
  have h2 : la ∣ s * ka * lb + s := by rw [e]; exact dvd_mul_right la _
  have h3 : la ∣ s := by
    first
      | exact (Nat.dvd_add_right (Dvd.dvd.mul_right h lb)).mp h2
      | exact (Nat.dvd_add_iff_right (Dvd.dvd.mul_right h lb)).mpr h2
      | simpa using Nat.dvd_sub h2 (Dvd.dvd.mul_right h lb)
  exact absurd (Nat.le_of_dvd h0 h3) (by omega)

/-- Prefixes inside the first block of `ab`. -/
theorem L1 {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) (hlb : 1 ≤ lb) {t : ℕ} (ht : t ≤ la) :
    t * (ka + kb) / (la + lb) = t * ka / la := by
  have hla := la_pos hF
  have hqr := Nat.div_add_mod (t * ka) la
  have hr := Nat.mod_lt (t * ka) hla
  set qq := t * ka / la
  set rr := t * ka % la
  have h' : t * (la * kb) = t * (ka * lb + 1) := by rw [hF]
  have hid : t * (ka + kb) * la = (la * qq + rr) * (la + lb) + t := by
    rw [hqr]; nlinarith [h']
  apply div_eq_of_mul hla
  · nlinarith [hid, Nat.zero_le (rr * (la + lb))]
  · have h3 : (rr + 1) * (la + lb) ≤ la * (la + lb) := Nat.mul_le_mul hr le_rfl
    nlinarith [hid, h3]

/-- Prefixes inside the second block of `ab`. -/
theorem L2 {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) (hla : 1 ≤ la) (hlb : 1 ≤ lb) {s : ℕ}
    (hs : s ≤ lb) : (la + s) * (ka + kb) / (la + lb) = ka + s * kb / lb := by
  have hqr := Nat.div_add_mod (s * kb) lb
  have hr := Nat.mod_lt (s * kb) hlb
  set qq := s * kb / lb
  set rr := s * kb % lb
  have h1 : la * kb * lb = (ka * lb + 1) * lb := by rw [hF]
  have h2 : s * (la * kb) = s * (ka * lb + 1) := by rw [hF]
  have hid : (la + s) * (ka + kb) * lb + s = (la + lb) * (lb * (ka + qq) + rr) + lb := by
    have e : (la + lb) * (lb * (ka + qq) + rr) = (la + lb) * (lb * ka) + (la + lb) * (s * kb) := by
      rw [show s * kb = lb * qq + rr from hqr.symm]; ring
    rw [e]; nlinarith [h1, h2]
  apply div_eq_of_mul hlb
  · nlinarith [hid, Nat.zero_le (rr * (la + lb))]
  · have h3 : (rr + 1) * (la + lb) ≤ lb * (la + lb) := Nat.mul_le_mul hr le_rfl
    nlinarith [hid, h3]

/-- Prefixes inside the first block of `ba`, before the join. -/
theorem L3 {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) {t : ℕ} (ht : t < lb) :
    t * (ka + kb) / (la + lb) = t * kb / lb := by
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0; simp
  have hlb : 0 < lb := by omega
  have hqr := Nat.div_add_mod (t * kb) lb
  have hr := Nat.mod_lt (t * kb) hlb
  have hr1 : 1 ≤ t * kb % lb :=
    Nat.pos_of_ne_zero (fun h => not_dvd_b hF h0 ht (Nat.dvd_of_mod_eq_zero h))
  set qq := t * kb / lb
  set rr := t * kb % lb
  have h' : t * (la * kb) = t * (ka * lb + 1) := by rw [hF]
  have hid : t * (ka + kb) * lb + t = (la + lb) * (lb * qq + rr) := by
    rw [hqr]; nlinarith [h']
  apply div_eq_of_mul hlb
  · have h3 : 1 * (la + lb) ≤ rr * (la + lb) := Nat.mul_le_mul hr1 le_rfl
    nlinarith [hid, h3]
  · have h3 : (rr + 1) * (la + lb) ≤ lb * (la + lb) := Nat.mul_le_mul hr le_rfl
    nlinarith [hid, h3]

/-- The prefix of length `l_b` of `ab` has `k_b - 1` ones. -/
theorem L3' {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) :
    lb * (ka + kb) / (la + lb) + 1 = kb := by
  have hkb := kb_pos hF
  have hla := la_pos hF
  obtain ⟨n, rfl⟩ : ∃ n, kb = n + 1 := ⟨kb - 1, by omega⟩
  have hid : lb * (ka + (n + 1)) + 1 = (n + 1) * (la + lb) := by nlinarith [hF]
  have : lb * (ka + (n + 1)) / (la + lb) = n := by
    apply div_eq_of_mul (c := 1) one_pos
    · nlinarith [hid]
    · nlinarith [hid]
  omega

/-- Prefixes reaching into the second block of `ba`. -/
theorem L4 {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) {s : ℕ} (hs0 : 0 < s) (hs : s ≤ la) :
    (lb + s) * (ka + kb) / (la + lb) = kb + s * ka / la := by
  have hla : 0 < la := by omega
  have hqr := Nat.div_add_mod (s * ka) la
  have hr := Nat.mod_lt (s * ka) hla
  have hr1 : s < la → 1 ≤ s * ka % la := fun hlt =>
    Nat.pos_of_ne_zero (fun h => not_dvd_a hF hs0 hlt (Nat.dvd_of_mod_eq_zero h))
  set qq := s * ka / la
  set rr := s * ka % la
  have h1 : la * kb * la = (ka * lb + 1) * la := by rw [hF]
  have h2 : s * (la * kb) = s * (ka * lb + 1) := by rw [hF]
  have hid : (lb + s) * (ka + kb) * la + la = (la + lb) * (la * (kb + qq) + rr) + s := by
    have e : (la + lb) * (la * (kb + qq) + rr) = (la + lb) * (la * kb) + (la + lb) * (s * ka) := by
      rw [show s * ka = la * qq + rr from hqr.symm]; ring
    rw [e]; nlinarith [h1, h2]
  apply div_eq_of_mul hla
  · rcases Nat.lt_or_ge s la with hlt | hge
    · have h3 : 1 * (la + lb) ≤ rr * (la + lb) := Nat.mul_le_mul (hr1 hlt) le_rfl
      nlinarith [hid, h3]
    · nlinarith [hid, Nat.zero_le (rr * (la + lb))]
  · have h3 : (rr + 1) * (la + lb) ≤ la * (la + lb) := Nat.mul_le_mul hr le_rfl
    nlinarith [hid, h3]

theorem V_lemma {p kb : ℕ} (h1 : 1 ≤ kb) (h2 : kb ≤ p + 1) : p * kb / (p + 1) + 1 = kb := by
  obtain ⟨n, rfl⟩ : ∃ n, kb = n + 1 := ⟨kb - 1, by omega⟩
  have : p * (n + 1) / (p + 1) = n := by
    apply div_eq_of_mul (c := 1) one_pos
    · nlinarith
    · nlinarith
  omega

/-! ### The swap lemma -/

theorem chris_append {la ka lb kb : ℕ} (hF : la * kb = ka * lb + 1) (hla : 1 ≤ la) (hlb : 1 ≤ lb) :
    chris la ka ++ chris lb kb = chris (la + lb) (ka + kb) := by
  apply List.ext_getElem (by simp [chris_length])
  intro i h1 h2
  rw [chris_get]
  have hi : i < la + lb := by simpa [chris_length] using h2
  rcases Nat.lt_or_ge i la with hil | hil
  · rw [List.getElem_append_left (by rw [chris_length]; exact hil), chris_get,
      L1 hF hlb (le_of_lt hil), L1 hF hlb hil]
  · obtain ⟨s, rfl⟩ : ∃ s, i = la + s := ⟨i - la, by omega⟩
    have hs : s < lb := by omega
    rw [List.getElem_append_right (by rw [chris_length]; omega), chris_get]
    simp only [chris_length, Nat.add_sub_cancel_left]
    rw [L2 hF hla hlb (le_of_lt hs), show la + s + 1 = la + (s + 1) by ring, L2 hF hla hlb hs]
    simp

theorem W_eq_N_sub (a b : List Bool) : W a b = N (a ++ b) - N (b ++ a) := by
  unfold W D
  rw [N_append, N_append]
  ring

theorem W_swap (a b : List Bool) : W a b = -W b a := by
  unfold W
  ring

theorem N_swap (u v : List Bool) :
    N (u ++ false :: true :: v) - N (u ++ true :: false :: v) = 2 ^ u.length * 3 ^ ones v := by
  rw [N_append, N_append]
  simp only [N, ones, bn]
  push_cast
  ring

theorem split_two (w : List Bool) (p : ℕ) (x y : Bool) (h : p + 1 < w.length) (hx : w[p] = x)
    (hy : w[p + 1] = y) : w = w.take p ++ x :: y :: w.drop (p + 2) := by
  subst hx hy
  have h1 : p < w.length := by omega
  have e : w.drop p = w[p] :: w[p + 1] :: w.drop (p + 2) := by
    rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h]
  calc w = w.take p ++ w.drop p := (List.take_append_drop p w).symm
    _ = _ := by rw [e]

/-- Two words that differ by `01 ↦ 10` at positions `p, p+1`. -/
theorem N_sub_of_swap (w w' : List Bool) (p : ℕ) (hlen : w'.length = w.length)
    (hp : p + 1 < w.length)
    (heq : ∀ i (h : i < w.length), i ≠ p → i ≠ p + 1 → w[i] = w'[i]'(by omega))
    (h1 : w[p] = false) (h2 : w[p + 1] = true) (h1' : w'[p]'(by omega) = true)
    (h2' : w'[p + 1]'(by omega) = false) :
    N w - N w' = 2 ^ p * 3 ^ ones (w'.drop (p + 2)) := by
  have hp' : p + 1 < w'.length := by omega
  have e1 := split_two w p false true hp h1 h2
  have e2 := split_two w' p true false hp' h1' h2'
  have ht : w'.take p = w.take p := by
    apply List.ext_getElem (by simp only [List.length_take]; omega)
    intro i hi hi'
    have hi2 := hi
    simp only [List.length_take] at hi2
    simp only [List.getElem_take]
    exact (heq i (by omega) (by omega) (by omega)).symm
  have hd : w.drop (p + 2) = w'.drop (p + 2) := by
    apply List.ext_getElem (by simp only [List.length_drop]; omega)
    intro i hi hi'
    have hi2 := hi
    simp only [List.length_drop] at hi2
    simp only [List.getElem_drop]
    exact heq (p + 2 + i) (by omega) (by omega) (by omega)
  rw [ht] at e2
  rw [hd] at e1
  have key : N w - N w' = N (w.take p ++ false :: true :: w'.drop (p + 2)) -
      N (w.take p ++ true :: false :: w'.drop (p + 2)) := by
    rw [← e1, ← e2]
  rw [key, N_swap, List.length_take, Nat.min_eq_left (by omega)]

/-- **Plasma's swap lemma / Theorem H (a), first case.** For lower Christoffel words with
`l_a k_b - k_a l_b = 1`: `W a b = 2^{l_b - 1} 3^{k_a}`. -/
theorem christoffel_W {la ka lb kb : ℕ} (hka : ka ≤ la) (hkb : kb ≤ lb)
    (hF : la * kb = ka * lb + 1) :
    W (chris la ka) (chris lb kb) = 2 ^ (lb - 1) * 3 ^ ka := by
  have hla : 1 ≤ la := la_pos hF
  have hlb : 1 ≤ lb := by
    rcases Nat.eq_zero_or_pos lb with h | h
    · subst h
      have : kb = 0 := by omega
      subst this; rw [Nat.mul_zero] at hF; omega
    · exact h
  have hkb1 : 1 ≤ kb := kb_pos hF
  have hka' : ka < la := by
    rcases Nat.lt_or_ge ka la with h | h
    · exact h
    · have he : ka = la := le_antisymm hka h
      have hm : la * kb ≤ la * lb := Nat.mul_le_mul le_rfl hkb
      rw [he] at hF
      omega
  have hab := chris_append hF hla hlb
  have h3 := L3' hF
  have h4 := L4 hF (s := 1) one_pos hla
  rw [one_mul, Nat.div_eq_of_lt hka', Nat.add_zero] at h4
  obtain ⟨p, rfl⟩ : ∃ p, lb = p + 1 := ⟨lb - 1, by omega⟩
  have hV : p * kb / (p + 1) + 1 = kb := V_lemma hkb1 hkb
  have hL3p := L3 hF (t := p) (by omega)
  rw [W_eq_N_sub, hab, show p + 1 - 1 = p by omega]
  have hlen : (chris (p + 1) kb ++ chris la ka).length = (chris (la + (p + 1)) (ka + kb)).length := by
    simp only [List.length_append, chris_length]; omega
  have hp : p + 1 < (chris (la + (p + 1)) (ka + kb)).length := by rw [chris_length]; omega
  have key : N (chris (la + (p + 1)) (ka + kb)) - N (chris (p + 1) kb ++ chris la ka) =
      2 ^ p * 3 ^ ones ((chris (p + 1) kb ++ chris la ka).drop (p + 2)) := by
    apply N_sub_of_swap _ _ p hlen hp
    · intro i h hi1 hi2
      rw [chris_get]
      have hi : i < la + (p + 1) := by simpa [chris_length] using h
      rcases Nat.lt_or_ge i p with hlt | hge
      · rw [List.getElem_append_left (by rw [chris_length]; omega), chris_get,
          L3 hF (t := i) (by omega), L3 hF (t := i + 1) (by omega)]
      · obtain ⟨s, rfl⟩ : ∃ s, i = p + 1 + s := ⟨i - (p + 1), by omega⟩
        have hs0 : 0 < s := by omega
        rw [List.getElem_append_right (by rw [chris_length]; omega), chris_get]
        simp only [chris_length, Nat.add_sub_cancel_left]
        rw [L4 hF hs0 (by omega), show p + 1 + s + 1 = p + 1 + (s + 1) by ring,
          L4 hF (by omega) (by omega)]
        simp
    · rw [chris_get, hL3p]
      simp only [decide_eq_false_iff_not, not_lt]
      omega
    · rw [chris_get, h4]
      simp only [decide_eq_true_eq]
      omega
    · rw [List.getElem_append_left (by rw [chris_length]; omega), chris_get,
        Nat.mul_div_cancel_left kb (by omega : 0 < p + 1)]
      simp only [decide_eq_true_eq]
      omega
    · rw [List.getElem_append_right (by simp [chris_length]), chris_get]
      simp [chris_length, Nat.div_eq_of_lt hka']
  have hdrop : (chris (p + 1) kb ++ chris la ka).drop (p + 2) = (chris la ka).drop 1 := by
    apply List.ext_getElem (by simp only [List.length_drop, List.length_append, chris_length]; omega)
    intro i h1 h2
    have h1' := h1
    simp only [List.length_drop, List.length_append, chris_length] at h1'
    rw [List.getElem_drop, List.getElem_drop,
      List.getElem_append_right (by rw [chris_length]; omega)]
    congr 1
    rw [chris_length]
    omega
  have h0 : 0 < (chris la ka).length := by rw [chris_length]; omega
  have hz : (chris la ka)[0] = false := by
    rw [chris_get]
    simp [Nat.div_eq_of_lt hka']
  have hones : ones (chris la ka) = ka := ones_chris la ka hka
  have e : ∀ l : List Bool, ∀ h : 0 < l.length, l[0] = false → l = false :: l.drop 1 := by
    intro l h hz
    cases l with
    | nil => simp at h
    | cons x xs =>
      simp only [List.getElem_cons_zero] at hz
      simp [hz]
  rw [e (chris la ka) h0 hz] at hones
  simp only [ones, bn, Nat.zero_add] at hones
  rw [key, hdrop, hones]

/-- **Theorem H (a), second case.** For `k_a l_b - l_a k_b = 1`: `W a b = -(2^{l_a - 1} 3^{k_b})`. -/
theorem christoffel_W_neg {la ka lb kb : ℕ} (hka : ka ≤ la) (hkb : kb ≤ lb)
    (hF : ka * lb = la * kb + 1) :
    W (chris la ka) (chris lb kb) = -(2 ^ (la - 1) * 3 ^ kb) := by
  rw [W_swap, christoffel_W hkb hka (by linarith)]

theorem christoffel_unit {la ka lb kb : ℕ} (hka : ka ≤ la) (hkb : kb ≤ lb)
    (hF : la * kb = ka * lb + 1 ∨ ka * lb = la * kb + 1) :
    ∃ i j : ℕ, W (chris la ka) (chris lb kb) = 2 ^ i * 3 ^ j ∨
      W (chris la ka) (chris lb kb) = -(2 ^ i * 3 ^ j) := by
  rcases hF with h | h
  · exact ⟨lb - 1, ka, Or.inl (christoffel_W hka hkb h)⟩
  · exact ⟨la - 1, kb, Or.inr (christoffel_W_neg hka hkb h)⟩

/-- **Plasma AI's Theorem H (b).** Lower Christoffel words `a = chris l_a k_a`, `b = chris l_b k_b`
that are Farey neighbours (`|l_a k_b - k_a l_b| = 1`) with `D a D b > 0`: every concatenation using
both blocks, in any order, has `q = |D a| Ξ_a/g + |D b| Ξ_b/g ≥ max 5 (|D a| + |D b| + 1)`, and `q`
is prime to 6. -/
theorem theorem_H {la ka lb kb : ℕ} (hka : ka ≤ la) (hkb : kb ≤ lb)
    (hF : la * kb = ka * lb + 1 ∨ ka * lb = la * kb + 1)
    (hsign : 0 < D (chris la ka) * D (chris lb kb)) {s : List Bool} (hsa : true ∈ s)
    (hsb : false ∈ s) :
    (q (cat (chris la ka) (chris lb kb) s) : ℤ) =
        |D (chris la ka)| * (Xa (chris la ka) (chris lb kb) s / gw (cat (chris la ka) (chris lb kb) s)) +
        |D (chris lb kb)| * (Xb (chris la ka) (chris lb kb) s / gw (cat (chris la ka) (chris lb kb) s)) ∧
      max 5 (|D (chris la ka)| + |D (chris lb kb)| + 1) ≤ (q (cat (chris la ka) (chris lb kb) s) : ℤ) ∧
      Nat.Coprime (q (cat (chris la ka) (chris lb kb) s)) 6 :=
  positive_weights hsa hsb (christoffel_unit hka hkb hF) hsign

/-! ### Sanity checks -/

theorem chris_2_1 : chris 2 1 = [false, true] := by decide

theorem chris_5_3 : chris 5 3 = [false, true, false, true, true] := by decide

/-- The in-range irreducible word of n-e01cf08741 is a Theorem H product of `𝔴_{2,1}, 𝔴_{5,3}`. -/
theorem w0_theorem_H : w0 = cat (chris 2 1) (chris 5 3) [true, true, false, true, false, false] := by
  decide

end CollatzConjecture.ChristoffelPairs
