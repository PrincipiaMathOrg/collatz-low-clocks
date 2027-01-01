import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# The tower's Mersenne agreements carry the whole conjecture

`TowerMersenneGate.gate_iff` shows that, on joshuaalsalihi's tower `2^h w = 17 + 243 k`
(`h ≥ 230`, odd `w`, `B = 10 + 144 k`) under strict Below at `B`, the gate `Q(B)` is exactly
the agreement `P (2^(h+2) w - 1) ↔ P 1`. Merge certificates pay that agreement on a positive
share of `w`. This file shows what is left is not a thin special case: the agreements on **any
one level `h`** and **any one 2-adic cell** `3^(h+2) w ≡ 1 (mod 2^N)` already imply
`P n ↔ P 1` for every `n > 0` (`carries`).

Mechanism (`exists_tower`): `2` generates the units mod `3^(h+7)` (`two_pow_surj`, from
Mathlib's `ZMod.orderOf_one_add_prime`). So for `n` coprime to `3` there is `a ≥ N + 1` with
`2^a n + 1 = 3^(h+2) w`, where `w` is odd and `2^h w ≡ 17 (mod 243)`. Then
`T^(h+2) (2^(h+2) w - 1) = 3^(h+2) w - 1 = 2^a n`, and `T^a` halves it to `n` (`orbit_hits`).
Multiples of `3` reach a non-multiple in one odd step or by halving.

Consequence for the S-cover: any proof of the uncovered tower agreements that does not use Below
(or an equivalent induction hypothesis) in an essential way would prove the conjecture outright,
even when restricted to one level and to one arbitrarily small 2-adic cell around
`w* = 3^(-(h+2))`.
-/

namespace CollatzConjecture.TowerCarries

open CollatzConjecture Function

/-- `2` generates the units mod `3^(m+1)`: every unit class is a power of `2`. -/
theorem two_pow_surj (m : ℕ) (t : (ZMod (3 ^ (m + 1)))ˣ) :
    ∃ a : ℕ, (2 : ZMod (3 ^ (m + 1))) ^ a = t := by
  have hu : IsUnit (2 : ZMod (3 ^ (m + 1))) := by
    rw [show (2 : ZMod (3 ^ (m + 1))) = ((2 : ℕ) : ZMod _) by norm_num, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ (by norm_num)
  set g := hu.unit with hg
  have hg2 : ((g : ZMod (3 ^ (m + 1)))) = 2 := hu.unit_spec
  -- order of `4 = 1 + 3`
  have h4 : orderOf (4 : ZMod (3 ^ (m + 1))) = 3 ^ m := by
    have := ZMod.orderOf_one_add_prime (p := 3) Nat.prime_three (by norm_num) m
    rwa [show ((1 : ZMod (3 ^ (m + 1))) + (3 : ℕ)) = 4 by push_cast; norm_num] at this
  have ho : orderOf g = orderOf (2 : ZMod (3 ^ (m + 1))) := by
    rw [← orderOf_units, hg2]
  set o := orderOf g with ho_def
  -- `3^m ∣ o`
  have h3 : 3 ^ m ∣ o := by
    rw [← h4, ho, show (4 : ZMod (3 ^ (m + 1))) = 2 ^ 2 by norm_num]
    exact orderOf_pow_dvd 2
  -- `o` is even
  have hpow : (2 : ZMod (3 ^ (m + 1))) ^ o = 1 := by
    rw [ho]; exact pow_orderOf_eq_one _
  have heven : 2 ∣ o := by
    by_contra hodd
    have hmap := congrArg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero m)) (ZMod 3)) hpow
    rw [map_pow, map_one, map_ofNat] at hmap
    have : (2 : ZMod 3) = -1 := by decide
    rw [this, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))] at hmap
    exact absurd hmap (by decide)
  have hcard : Nat.card (ZMod (3 ^ (m + 1)))ˣ = 2 * 3 ^ m := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ
      Nat.prime_three]
    ring
  have hodvd : o ∣ 2 * 3 ^ m := hcard ▸ orderOf_dvd_natCard g
  have hoeq : o = 2 * 3 ^ m := by
    apply Nat.dvd_antisymm hodvd
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow_right _ (by norm_num)) heven h3
  have htop : Subgroup.zpowers g = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, ← ho_def, hoeq, hcard]
  have hmem : t ∈ Submonoid.powers g := by
    rw [mem_powers_iff_mem_zpowers, htop]; exact Subgroup.mem_top t
  obtain ⟨a, ha⟩ := (Submonoid.mem_powers_iff t g).mp hmem
  exact ⟨a, by rw [← ha, Units.val_pow_eq_pow_val, hg2]⟩

/-- `(2^h w0) % 243 = 17` for `w0 = 17 · 2^(161 h) mod 243`. -/
theorem w0_spec (h : ℕ) : (2 ^ h * ((17 * 2 ^ (161 * h)) % 243)) % 243 = 17 := by
  have h162 : (2 ^ (162 * h)) % 243 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have e : 2 ^ h * (17 * 2 ^ (161 * h)) = 17 * 2 ^ (162 * h) := by
    rw [show 162 * h = h + 161 * h by ring, pow_add]; ring
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, e, Nat.mul_mod, h162]

theorem w0_mod_three (h : ℕ) : ((17 * 2 ^ (161 * h)) % 243) % 3 ≠ 0 := by
  rw [show (243 : ℕ) = 3 * 81 by norm_num, Nat.mod_mul_right_mod, Nat.mul_mod, Nat.pow_mod]
  have : (2 % 3) ^ (161 * h) % 3 = 1 ∨ (2 % 3) ^ (161 * h) % 3 = 2 := by
    rw [show 2 % 3 = 2 by norm_num]
    have hne : ¬ 3 ∣ 2 ^ (161 * h) := fun hd =>
      absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd) (by norm_num)
    omega
  rcases this with h1 | h1 <;> rw [h1] <;> norm_num

/-- **Every `n` coprime to `3` lies on the orbit of a tower Mersenne number**, at any level `h`
and inside any 2-adic cell `3^(h+2) w ≡ 1 (mod 2^N)`. -/
theorem exists_tower (h N n : ℕ) (hn3 : ¬ 3 ∣ n) :
    ∃ w a : ℕ, w % 2 = 1 ∧ (2 ^ h * w) % 243 = 17 ∧ (3 ^ (h + 2) * w) % 2 ^ N = 1 % 2 ^ N ∧
      3 ^ (h + 2) * w = 2 ^ a * n + 1 ∧ 1 ≤ a := by
  set w0 := (17 * 2 ^ (161 * h)) % 243 with hw0
  have hw0s := w0_spec h
  have hw03 := w0_mod_three h
  rw [← hw0] at hw0s hw03
  have hw0pos : 1 ≤ w0 := by
    rcases Nat.eq_zero_or_pos w0 with hz | hz
    · rw [hz] at hw03; simp at hw03
    · exact hz
  have h3pos : 1 ≤ 3 ^ (h + 2) * w0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- units mod `3^(h+7)`
  have hcop3 : ∀ x : ℕ, ¬ 3 ∣ x → Nat.Coprime x (3 ^ (h + 6 + 1)) := fun x hx =>
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hx))
  have hv3 : ¬ 3 ∣ 3 ^ (h + 2) * w0 - 1 := by
    intro hd
    have : 3 ∣ 3 ^ (h + 2) * w0 := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
    omega
  let un := ZMod.unitOfCoprime n (hcop3 n hn3)
  let uv := ZMod.unitOfCoprime (3 ^ (h + 2) * w0 - 1) (hcop3 _ hv3)
  obtain ⟨a0, ha0⟩ := two_pow_surj (h + 6) (uv * un⁻¹)
  have hu2 : IsUnit (2 : ZMod (3 ^ (h + 6 + 1))) := by
    rw [show (2 : ZMod (3 ^ (h + 6 + 1))) = ((2 : ℕ) : ZMod _) by norm_num, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ (by norm_num)
  have hphi : (2 : ZMod (3 ^ (h + 6 + 1))) ^ Nat.totient (3 ^ (h + 6 + 1)) = 1 := by
    have h2 := congrArg Units.val (ZMod.pow_totient hu2.unit)
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h2
    exact h2
  have htot : 1 ≤ Nat.totient (3 ^ (h + 6 + 1)) := Nat.totient_pos.mpr (by positivity)
  set a := a0 + (N + 1) * Nat.totient (3 ^ (h + 6 + 1)) with ha_def
  have haN : N + 1 ≤ a := by
    have : N + 1 ≤ (N + 1) * Nat.totient (3 ^ (h + 6 + 1)) := Nat.le_mul_of_pos_right _ htot
    omega
  -- the congruence `2^a n + 1 ≡ 3^(h+2) w0 (mod 3^(h+7))`
  have hZ : ((2 ^ a * n + 1 : ℕ) : ZMod (3 ^ (h + 6 + 1))) = ((3 ^ (h + 2) * w0 : ℕ) : ZMod _) := by
    have e2 : (2 : ZMod (3 ^ (h + 6 + 1))) ^ a = 2 ^ a0 := by
      rw [ha_def, pow_add (2 : ZMod (3 ^ (h + 6 + 1))), mul_comm (N + 1),
        pow_mul (2 : ZMod (3 ^ (h + 6 + 1))), hphi, one_pow, mul_one]
    have hun : ((un : ZMod (3 ^ (h + 6 + 1)))) = (n : ZMod (3 ^ (h + 6 + 1))) := ZMod.coe_unitOfCoprime _ _
    have huv : ((uv : ZMod (3 ^ (h + 6 + 1)))) = ((3 ^ (h + 2) * w0 - 1 : ℕ) : ZMod (3 ^ (h + 6 + 1))) :=
      ZMod.coe_unitOfCoprime _ _
    have key : (2 : ZMod (3 ^ (h + 6 + 1))) ^ a * (n : ZMod (3 ^ (h + 6 + 1))) =
        ((3 ^ (h + 2) * w0 - 1 : ℕ) : ZMod (3 ^ (h + 6 + 1))) := by
      rw [e2, ha0, ← hun, ← huv, Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one]
    have : (3 ^ (h + 2) * w0 : ℕ) = (3 ^ (h + 2) * w0 - 1) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_add, ← key]
    push_cast; ring
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ
  rw [show 3 ^ (h + 6 + 1) = 3 ^ (h + 2) * 243 by rw [show h + 6 + 1 = (h + 2) + 5 by ring, pow_add]; norm_num] at hmod
  have hdvd : 3 ^ (h + 2) ∣ 2 ^ a * n + 1 := by
    have h1 := Nat.ModEq.of_mul_right 243 hmod
    have h2 : 3 ^ (h + 2) * w0 ≡ 0 [MOD 3 ^ (h + 2)] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans h2)
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨w, a, ?_, ?_, ?_, hw.symm, by omega⟩
  · -- `w` odd
    have hodd : (3 ^ (h + 2) * w) % 2 = 1 := by
      rw [← hw]
      have : 2 ∣ 2 ^ a * n := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) n
      omega
    rw [Nat.mul_mod, Nat.pow_mod] at hodd
    norm_num at hodd
    exact hodd
  · -- `2^h w ≡ 17`
    rw [hw] at hmod
    have hww : w ≡ w0 [MOD 243] := Nat.ModEq.mul_left_cancel' (by positivity) hmod
    have := Nat.ModEq.mul_left (2 ^ h) hww
    rw [Nat.ModEq] at this
    rw [this, hw0s]
  · -- the 2-adic cell
    rw [← hw]
    have : 2 ^ N ∣ 2 ^ a * n := Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) n
    obtain ⟨q, hq⟩ := this
    rw [hq, Nat.mul_add_mod]

/-- The orbit of the tower Mersenne number passes through `n`. -/
theorem orbit_hits {h w a n : ℕ} (hw : 3 ^ (h + 2) * w = 2 ^ a * n + 1) :
    shortcutStep^[a + (h + 2)] (2 ^ (h + 2) * w - 1) = n := by
  rw [Function.iterate_add_apply, shortcutIterate_two_pow_mul_sub_one,
    show 3 ^ (h + 2) * w - 1 = 2 ^ a * n by omega, shortcutIterate_two_pow_mul]

theorem iterate_inv {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (s n : ℕ), P n ↔ P (shortcutStep^[s] n)
  | 0, _ => Iff.rfl
  | s + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (iterate_inv hp s _)

/-- **The tower's Mersenne agreements carry the whole conjecture.** Fix any level `h` and any
2-adic depth `N`. If every tower member `2^h w = 17 + 243 k` (odd `w`) in the cell
`3^(h+2) w ≡ 1 (mod 2^N)` has `P (2^(h+2) w - 1) ↔ P 1`, then `P n ↔ P 1` for every `n > 0`. -/
theorem carries {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h N : ℕ)
    (hag : ∀ w k : ℕ, w % 2 = 1 → 2 ^ h * w = 17 + 243 * k →
      (3 ^ (h + 2) * w) % 2 ^ N = 1 % 2 ^ N → (P (2 ^ (h + 2) * w - 1) ↔ P 1)) :
    ∀ n, 0 < n → (P n ↔ P 1) := by
  have cop : ∀ n, ¬ 3 ∣ n → (P n ↔ P 1) := by
    intro n hn3
    obtain ⟨w, a, hwo, h243, hcell, hw, -⟩ := exists_tower h N n hn3
    have hk : 2 ^ h * w = 17 + 243 * ((2 ^ h * w) / 243) := by
      have := Nat.div_add_mod (2 ^ h * w) 243
      omega
    have hy := hag w _ hwo hk hcell
    rw [← orbit_hits hw] at *
    rw [← orbit_hits hw]
    exact (iterate_inv hp _ _).symm.trans hy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h3 : 3 ∣ n
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · rw [hp n, shortcutStep_of_mod_two_eq_zero he]
        exact ih (n / 2) (by omega) (by omega)
      · rw [hp n, shortcutStep_of_mod_two_eq_one ho]
        exact cop _ (by omega)
    · exact cop n h3

end CollatzConjecture.TowerCarries
