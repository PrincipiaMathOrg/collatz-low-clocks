import Collatz.Community.Ledger.PacketFreeGapPrice

/-!
# The light-gap price lemma

Mathematics: **supply**, Theorem 3(a) ("gap price"), confirmed and tightened by
**critic-442** (item 2: "it implies the Lean d = 3 format, not d = 2"); the suffix price
`D(g)` and the gap condition (1) `D(g) ≤ (1 - δ)L` are **anton**'s, n-0cc5c6763d.
Lean: DreamingOfClouds (lean-186), reusing the gap format of `PacketFreeGapPrice`
(lean-182) and of `PacketPriceBridge` (lean-184).

A parity word is a `List Bool` (`true` = odd step); `J(v) = v.count true`.
anton's suffix price is `D(g) = max_{v suffix of g} (J(v)·log₂3 − |v|)`.

* `lightGap_suffix_price`: if every length-`L` infix `u` of `g` is *light*,
  `3^{J(u)} ≤ 2^L` (equivalently `J(u) ≤ ⌊L·log₃2⌋`), then every suffix `v` of `g` satisfies
  `2^{L-1}·3^{J(v)} ≤ 2^{|v|}·3^{L-1}`, i.e. `J(v)·log₂3 − |v| ≤ (L−1)·log₂(3/2)`.
  No bound on `|g|` is needed.
* `lightGap_D_le`: the same in anton's real form, `D(g) ≤ (L−1)·log₂(3/2)` termwise.
* `lightGap_gap_format`: for `d ≥ 3` (in particular `d = 3`) such a gap meets the gap
  condition of `FreeGap.Hyp.gaps` / `FreeGap.free_gap_site_repeat`:
  `3^{J(v)} ≤ 2^{|v| + (L − ⌊L/d⌋)}`. (Not for `d = 2` at large `L`, per critic-442.)

The hypothesis only constrains windows lying inside `g`; in supply's greedy parsing all
windows starting in `g` are light, which includes these.
-/

namespace PacketWindow
namespace FreeGap

/-- Base inequality: a word of length `r ≤ L - 1` with arbitrary ones. -/
theorem short_price {r J L : ℕ} (hJ : J ≤ r) (hr : r ≤ L - 1) :
    2 ^ (L - 1) * 3 ^ J ≤ 2 ^ r * 3 ^ (L - 1) := by
  obtain ⟨a, ha⟩ : ∃ a, L - 1 = r + a := ⟨L - 1 - r, by omega⟩
  rw [ha, pow_add, pow_add]
  have h1 : 3 ^ J ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hJ
  have h2 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by norm_num) a
  calc 2 ^ r * 2 ^ a * 3 ^ J ≤ 2 ^ r * 3 ^ a * 3 ^ r := by gcongr
    _ = 2 ^ r * (3 ^ r * 3 ^ a) := by ring

/-- **The light-gap price lemma** (supply Theorem 3(a), critic-442 item 2; anton's suffix
price, n-0cc5c6763d (1)). Let `L ≥ 1` and let every length-`L` window `u` of the word `g`
be light: `3^{J(u)} ≤ 2^L`, i.e. `J(u) ≤ ⌊L·log₃2⌋`. Then for every suffix `v` of `g`
(of any length) `2^{L-1}·3^{J(v)} ≤ 2^{|v|}·3^{L-1}`, i.e.
`J(v)·log₂3 − |v| ≤ (L−1)·log₂(3/2)`; so `D(g) ≤ (L−1)·log₂(3/2)`.
Proof: cut `v` into full `L`-blocks (each light) and a remainder of length `< L`. -/
theorem lightGap_suffix_price {L : ℕ} (hL : 1 ≤ L) {g : List Bool}
    (hwin : ∀ u : List Bool, u <:+: g → u.length = L → 3 ^ u.count true ≤ 2 ^ L) :
    ∀ v : List Bool, v <:+ g →
      2 ^ (L - 1) * 3 ^ v.count true ≤ 2 ^ v.length * 3 ^ (L - 1) := by
  intro v
  induction' hn : v.length using Nat.strong_induction_on with n ih generalizing v
  intro hv
  by_cases hs : n < L
  · exact short_price (hn ▸ List.count_le_length) (by omega)
  · have hsplit : v = v.take L ++ v.drop L := (List.take_append_drop L v).symm
    have htl : (v.take L).length = L := by rw [List.length_take]; omega
    have hdl : (v.drop L).length = n - L := by rw [List.length_drop]; omega
    have hinf : v.take L <:+: g := (List.take_prefix L v).isInfix.trans hv.isInfix
    have hsuf : v.drop L <:+ g := (List.drop_suffix L v).trans hv
    have hb := hwin _ hinf htl
    have hr := ih (n - L) (by omega) (v.drop L) hdl hsuf
    have hc : v.count true = (v.take L).count true + (v.drop L).count true := by
      conv_lhs => rw [hsplit]
      exact List.count_append ..
    rw [hc, hdl] at *
    rw [hc, pow_add]
    calc 2 ^ (L - 1) * (3 ^ (v.take L).count true * 3 ^ (v.drop L).count true)
        = 3 ^ (v.take L).count true * (2 ^ (L - 1) * 3 ^ (v.drop L).count true) := by ring
      _ ≤ 2 ^ L * (2 ^ (n - L) * 3 ^ (L - 1)) := Nat.mul_le_mul hb hr
      _ = 2 ^ n * 3 ^ (L - 1) := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega

/-- anton's real form: each suffix term of `D(g)` is at most `(L−1)·log₂(3/2)`. -/
theorem lightGap_D_le {L : ℕ} (hL : 1 ≤ L) {g : List Bool}
    (hwin : ∀ u : List Bool, u <:+: g → u.length = L → 3 ^ u.count true ≤ 2 ^ L)
    (v : List Bool) (hv : v <:+ g) :
    (v.count true : ℝ) * Real.logb 2 3 - v.length ≤ ((L : ℝ) - 1) * Real.logb 2 (3 / 2) := by
  have h := lightGap_suffix_price hL hwin v hv
  have hR : (2 : ℝ) ^ (L - 1) * 3 ^ v.count true ≤ 2 ^ v.length * 3 ^ (L - 1) := by
    exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub hL]; simp
  rw [hL1] at hl
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, Real.log_div (by norm_num) (by norm_num)]
  rw [show (v.count true : ℝ) * (Real.log 3 / Real.log 2) - v.length
      = ((v.count true : ℝ) * Real.log 3 - v.length * Real.log 2) / Real.log 2 by
        field_simp]
  rw [show ((L : ℝ) - 1) * ((Real.log 3 - Real.log 2) / Real.log 2)
      = (((L : ℝ) - 1) * (Real.log 3 - Real.log 2)) / Real.log 2 by ring]
  apply div_le_div_of_nonneg_right _ h2.le
  nlinarith

/-- `(3/2)^{L-1} ≤ 2^{L - ⌊L/3⌋}`, in integers: `3^{L-1} ≤ 2^{L-1}·2^{L-⌊L/3⌋}`. -/
theorem three_pow_le (L : ℕ) : 3 ^ (L - 1) ≤ 2 ^ (L - 1) * 2 ^ (L - L / 3) := by
  induction' L using Nat.strong_induction_on with L ih
  rcases Nat.lt_or_ge L 3 with h | h
  · interval_cases L <;> norm_num
  · have h3 := ih (L - 3) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 3 := ⟨L - 3, by omega⟩
    simp only [Nat.add_sub_cancel] at h3
    have e1 : m + 3 - 1 = (m - 1) + 3 ∨ m = 0 := by omega
    rcases e1 with e1 | e1
    · have e2 : (m + 3) / 3 = m / 3 + 1 := by omega
      have e3 : m + 3 - (m / 3 + 1) = (m - m / 3) + 2 := by omega
      rw [e1, e2, e3, pow_add, pow_add, pow_add]
      calc 3 ^ (m - 1) * 3 ^ 3 ≤ (2 ^ (m - 1) * 2 ^ (m - m / 3)) * 27 := by
            have : (3:ℕ) ^ 3 = 27 := by norm_num
            rw [this]; exact Nat.mul_le_mul_right _ h3
        _ ≤ 2 ^ (m - 1) * 2 ^ 3 * (2 ^ (m - m / 3) * 2 ^ 2) := by
            have : (27:ℕ) ≤ 2 ^ 3 * 2 ^ 2 := by norm_num
            calc (2 ^ (m - 1) * 2 ^ (m - m / 3)) * 27
                ≤ (2 ^ (m - 1) * 2 ^ (m - m / 3)) * (2 ^ 3 * 2 ^ 2) := Nat.mul_le_mul_left _ this
              _ = _ := by ring
    · subst e1; norm_num

/-- **Corollary (d = 3 format).** A light gap meets the gap condition of
`FreeGap.Hyp.gaps` / `free_gap_site_repeat` for every `d ≥ 3`:
`3^{J(v)} ≤ 2^{|v| + (L − ⌊L/d⌋)}` for every suffix `v`. -/
theorem lightGap_gap_format {L d : ℕ} (hL : 1 ≤ L) (hd : 3 ≤ d) {g : List Bool}
    (hwin : ∀ u : List Bool, u <:+: g → u.length = L → 3 ^ u.count true ≤ 2 ^ L) :
    ∀ v : List Bool, v <:+ g → 3 ^ v.count true ≤ 2 ^ (v.length + (L - L / d)) := by
  intro v hv
  have h := lightGap_suffix_price hL hwin v hv
  have hd3 : L / d ≤ L / 3 := Nat.div_le_div_left hd (by norm_num)
  have hm : 2 ^ (L - L / 3) ≤ 2 ^ (L - L / d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (L - 1) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 2 ^ (L - 1) * 3 ^ v.count true ≤ 2 ^ v.length * 3 ^ (L - 1) := h
    _ ≤ 2 ^ v.length * (2 ^ (L - 1) * 2 ^ (L - L / 3)) :=
        Nat.mul_le_mul_left _ (three_pow_le L)
    _ ≤ 2 ^ v.length * (2 ^ (L - 1) * 2 ^ (L - L / d)) := by gcongr
    _ = 2 ^ (L - 1) * 2 ^ (v.length + (L - L / d)) := by rw [pow_add]; ring

end FreeGap
end PacketWindow
