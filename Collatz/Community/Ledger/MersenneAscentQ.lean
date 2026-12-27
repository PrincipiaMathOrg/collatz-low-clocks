import Collatz.Community.Ledger.MersenneAscentE

/-!
# Long odd runs `q·2^H − 1` lie in `E`, and the record `v₂` dichotomy (n-b5a3c343e3)

`E` is `MersenneAscentE.E`: `n ≥ 1` whose shortcut orbit stays `≥ n` for the first
`L(n) = Nat.size n` steps. `mem_E` generalizes `MersenneAscentE.mersenne_mem_E` (`q = 1`).

* `odd_run`: for `j ≤ H`, `T^j(q·2^H − 1) = 3^j·2^{H−j}·q − 1`.
* `ascent_strict`: the first `H` steps strictly increase.
* `mem_E`: if `H ≥ 1`, `q ≥ 1` and `4·q·2^H ≤ 3^H` (i.e. `q ≤ (3/2)^H/4`), then `q·2^H − 1 ∈ E`.
* `congr_solvable_iff`: for `ns = 2^a·o` with `o` odd and `H ≥ a`, the congruence
  `q·2^H ≡ c (mod ns)` is solvable iff `2^a ∣ c` (with `c = n₀ + 1`: iff `v₂(n₀+1) ≥ v₂(ns)`).
* `odd_run_exact`, `no_long_run`: if `v₂(n₀+1) = b` and `2^{b+1} ∣ ns`, then every source
  `n_t = n₀ + ns·t` has `v₂(n_t+1) = b`, so no `n_t` equals `q·2^H − 1` with `q ≥ 1`, `H > b`.
-/

namespace CollatzConjecture.MersenneAscentQ

theorem T_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg]
  rw [Nat.even_iff]
  omega

theorem le_two_mul_T_add_one (x : ℕ) : x ≤ 2 * shortcutStep x + 1 := by
  unfold shortcutStep
  split_ifs <;> omega

/-- One shortcut step at most halves: `x + 1 ≤ 2^i (T^i x + 1)`. -/
theorem half_iterate (x i : ℕ) : x + 1 ≤ 2 ^ i * (shortcutStep^[i] x + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := le_two_mul_T_add_one (shortcutStep^[i] x)
    calc x + 1 ≤ 2 ^ i * (shortcutStep^[i] x + 1) := ih
      _ ≤ 2 ^ i * (2 * (shortcutStep (shortcutStep^[i] x) + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ i * 2 * (shortcutStep (shortcutStep^[i] x) + 1) := by ring

theorem split_pow (q H j : ℕ) (hj : j < H) :
    3 ^ j * 2 ^ (H - j) * q = 2 * (3 ^ j * 2 ^ (H - (j + 1)) * q) ∧
    3 ^ (j + 1) * 2 ^ (H - (j + 1)) * q = 3 * (3 ^ j * 2 ^ (H - (j + 1)) * q) := by
  constructor
  · rw [show H - j = H - (j + 1) + 1 by omega, pow_succ]; ring
  · rw [pow_succ]; ring

theorem odd_run (q H j : ℕ) (hq : 1 ≤ q) (hj : j ≤ H) :
    shortcutStep^[j] (q * 2 ^ H - 1) = 3 ^ j * 2 ^ (H - j) * q - 1 := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.sub_zero]
    rw [Nat.mul_comm]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨e1, e2⟩ := split_pow q H j (by omega)
    have hpos : 0 < 3 ^ j * 2 ^ (H - (j + 1)) * q :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hq
    rw [e1, e2]
    generalize 3 ^ j * 2 ^ (H - (j + 1)) * q = a at hpos ⊢
    rw [T_odd _ (by omega)]
    omega

/-- The first `H` shortcut steps from `q·2^H − 1` strictly increase. -/
theorem ascent_strict (q H j : ℕ) (hq : 1 ≤ q) (hj : j < H) :
    shortcutStep^[j] (q * 2 ^ H - 1) < shortcutStep^[j + 1] (q * 2 ^ H - 1) := by
  rw [odd_run q H j hq hj.le, odd_run q H (j + 1) hq hj]
  obtain ⟨e1, e2⟩ := split_pow q H j hj
  have hpos : 0 < 3 ^ j * 2 ^ (H - (j + 1)) * q :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hq
  rw [e1, e2]
  generalize 3 ^ j * 2 ^ (H - (j + 1)) * q = a at hpos ⊢
  omega

theorem early (q H j : ℕ) (hq : 1 ≤ q) (hj : j ≤ H) :
    q * 2 ^ H - 1 ≤ shortcutStep^[j] (q * 2 ^ H - 1) := by
  rw [odd_run q H j hq hj]
  have h1 : 2 ^ H = 2 ^ j * 2 ^ (H - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  have h2 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have h3 : q * 2 ^ H ≤ 3 ^ j * 2 ^ (H - j) * q := by
    rw [h1]
    calc q * (2 ^ j * 2 ^ (H - j)) = 2 ^ j * 2 ^ (H - j) * q := by ring
      _ ≤ 3 ^ j * 2 ^ (H - j) * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  generalize q * 2 ^ H = A at h3 ⊢
  generalize 3 ^ j * 2 ^ (H - j) * q = B at h3 ⊢
  omega

/-- §1 of n-b5a3c343e3: `q·2^H − 1 ∈ E` whenever `1 ≤ q ≤ (3/2)^H/4`. -/
theorem mem_E (q H : ℕ) (hH : 1 ≤ H) (hq : 1 ≤ q) (hb : 4 * q * 2 ^ H ≤ 3 ^ H) :
    q * 2 ^ H - 1 ∈ MersenneAscentE.E := by
  refine ⟨?_, fun j _ hjL => ?_⟩
  · have h1 : 2 ^ 1 ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH
    have h2 : 2 ^ H ≤ q * 2 ^ H := Nat.le_mul_of_pos_left _ hq
    generalize q * 2 ^ H = Q at h2 ⊢
    omega
  rcases le_or_gt j H with hjH | hjH
  · exact early q H j hq hjH
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + H := ⟨j - H - 1, by omega⟩
    have hsz : 2 ^ (i + H) ≤ q * 2 ^ H - 1 := by
      by_contra hc
      push_neg at hc
      have := Nat.size_le.mpr hc
      omega
    rw [pow_add] at hsz
    have hlt : 2 ^ i < q := by
      by_contra hc
      push_neg at hc
      have h3 : q * 2 ^ H ≤ 2 ^ i * 2 ^ H := Nat.mul_le_mul_right _ hc
      have h4 : 0 < q * 2 ^ H := Nat.mul_pos hq (by positivity)
      generalize 2 ^ i * 2 ^ H = P at hsz h3
      generalize q * 2 ^ H = Q at hsz h3 h4
      omega
    rw [Function.iterate_add_apply, odd_run q H H hq le_rfl, Nat.sub_self, pow_zero, mul_one]
    have hy := half_iterate (3 ^ H * q - 1) (i + 1)
    generalize shortcutStep^[i + 1] (3 ^ H * q - 1) = A at hy ⊢
    have h3q : 1 ≤ 3 ^ H * q := Nat.mul_pos (by positivity) hq
    rw [Nat.sub_add_cancel h3q] at hy
    have h2i : 2 ^ (i + 1) ≤ 2 * q := by rw [pow_succ]; omega
    have k1 : 3 ^ H * q ≤ 2 * q * (A + 1) := hy.trans (Nat.mul_le_mul_right _ h2i)
    have k2 : 4 * q * 2 ^ H * q ≤ 3 ^ H * q := Nat.mul_le_mul_right _ hb
    have k3 : q * (4 * (2 ^ H * q)) ≤ q * (2 * (A + 1)) := by
      calc q * (4 * (2 ^ H * q)) = 4 * q * 2 ^ H * q := by ring
        _ ≤ 2 * q * (A + 1) := k2.trans k1
        _ = q * (2 * (A + 1)) := by ring
    have k4 := Nat.le_of_mul_le_mul_left k3 hq
    rw [Nat.mul_comm q (2 ^ H)]
    generalize 2 ^ H * q = Q at k4 ⊢
    omega

/-- §2 of n-b5a3c343e3: with `ns = 2^a·o`, `o` odd, `H ≥ a`, the congruence
`q·2^H ≡ c (mod ns)` is solvable iff `2^a ∣ c`. -/
theorem congr_solvable_iff (a o H c : ℕ) (ho : o % 2 = 1) (hH : a ≤ H) :
    (∃ q, q * 2 ^ H ≡ c [MOD 2 ^ a * o]) ↔ 2 ^ a ∣ c := by
  constructor
  · rintro ⟨q, hq⟩
    have h1 : 2 ^ a ∣ q * 2 ^ H := Dvd.dvd.mul_left (pow_dvd_pow 2 hH) q
    exact ((Nat.ModEq.of_mul_right o hq).dvd_iff (dvd_refl _)).mp h1
  · rintro ⟨c', rfl⟩
    have hcop : Nat.Coprime (2 ^ (H - a)) o :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (H - a) * m ≡ 1 [MOD o] := by
      have ho0 : 0 < o := by omega
      have ht : 0 < Nat.totient o := by
        first | exact Nat.totient_pos.mpr ho0 | exact Nat.totient_pos ho0
      refine ⟨(2 ^ (H - a)) ^ (Nat.totient o - 1), ?_⟩
      rw [← pow_succ', Nat.sub_add_cancel ht]
      exact Nat.ModEq.pow_totient hcop
    refine ⟨m * c', ?_⟩
    have h3 : 2 ^ (H - a) * m * c' ≡ c' [MOD o] := by simpa using hm.mul_right c'
    have h4 := h3.mul_left' (2 ^ a)
    have hp : 2 ^ H = 2 ^ a * 2 ^ (H - a) := by rw [← pow_add, Nat.add_sub_cancel' hH]
    have e : m * c' * 2 ^ H = 2 ^ a * (2 ^ (H - a) * m * c') := by rw [hp]; ring
    rw [e]
    exact h4

/-- If `v₂(n₀+1) = b` and `2^{b+1} ∣ ns`, every source `n₀ + ns·t` has `v₂(n₀+ns·t+1) = b`. -/
theorem odd_run_exact (n0 ns b t : ℕ) (hb : 2 ^ b ∣ n0 + 1) (hb' : ¬ 2 ^ (b + 1) ∣ n0 + 1)
    (hns : 2 ^ (b + 1) ∣ ns) :
    2 ^ b ∣ n0 + ns * t + 1 ∧ ¬ 2 ^ (b + 1) ∣ n0 + ns * t + 1 := by
  have h1 : 2 ^ (b + 1) ∣ ns * t := Dvd.dvd.mul_right hns t
  have h2 : n0 + ns * t + 1 = (n0 + 1) + ns * t := by ring
  rw [h2]
  refine ⟨dvd_add hb ((pow_dvd_pow 2 (Nat.le_succ b)).trans h1), fun h => hb' ?_⟩
  first
    | exact (Nat.dvd_add_iff_left h1).mpr h
    | exact (Nat.dvd_add_left h1).mp h
    | exact (Nat.dvd_add_right_iff h1).mpr h

/-- Converse of §2: such records contain no point `q·2^H − 1` with `q ≥ 1` and `H > b`
(in particular no Mersenne number `2^H − 1` with `H > b`). -/
theorem no_long_run (n0 ns b t q H : ℕ) (hb : 2 ^ b ∣ n0 + 1) (hb' : ¬ 2 ^ (b + 1) ∣ n0 + 1)
    (hns : 2 ^ (b + 1) ∣ ns) (hq : 1 ≤ q) (hH : b < H) :
    n0 + ns * t ≠ q * 2 ^ H - 1 := by
  intro h
  have hp : 0 < q * 2 ^ H := Nat.mul_pos hq (by positivity)
  have e : n0 + ns * t + 1 = q * 2 ^ H := by
    generalize q * 2 ^ H = Q at h hp
    omega
  exact (odd_run_exact n0 ns b t hb hb' hns).2
    (e ▸ Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) q)

end CollatzConjecture.MersenneAscentQ
