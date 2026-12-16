import Collatz.Community.Ledger.SbProgressionRun
import Collatz.Community.Ledger.SbHorizon
import Mathlib

/-!
# CRT counterexample family for `sb = 39 + 576k` (part lean-f243a7ed92b7)

For every `G`, there is a residue class `k ≡ a [MOD 3^56 * 2^(G+1+L G)]`
(where `L = SbHorizon.L`) such that every member `k` has `v2(17 + 243k) = G`
exactly, `k ≡ 1 [MOD 3^56]`, the class has relative density `2^-L` inside the
base class `{v2 = G, k ≡ 1 [MOD 3^56]}`, and arbitrarily large members satisfy:
no drop of `sb = 39 + 576k` at any clock `≤ H G` (with `H = SbHorizon.H`),
and a strict drop exactly at clock `H G + 1 ≤ Nat.size sb`.

Mechanism: `SbProgressionRun.sb_run` gives `T^(G+6) sb = 3^(G+2) u - 1` for
`u = (17 + 243k) / 2^G`. The CRT class pins `u ≡ u0 [MOD 2^(L+1)]` with
`3^(G+2) u0 ≡ 1 + 2^L`, so `v2(3^(G+2) u - 1) = L` exactly. The next `L` steps
are halvings; minimality of `L` (`SbHorizon.L_spec`) gives no drop before
clock `G+6+L = H G + 1`, and `L_spec.1` plus largeness of `u` gives the drop
there. Hence the size cap `2^bitlen(sb) ≤ 3^(G+5)` in the size-capped
`oorWitness` regime (`SbOorHorizon.horizon`) cannot be dropped.
-/

namespace CollatzConjecture.SbCounterexample

open Function SbProgressionRun

/-- A coprime residue can be solved in any modulus: `∃ x, a * x ≡ b [MOD n]`. -/
theorem exists_mul_modEq {a n : ℕ} (hn : 0 < n) (h : Nat.Coprime a n) (b : ℕ) :
    ∃ x : ℕ, a * x ≡ b [MOD n] := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨(↑((ZMod.unitOfCoprime a h)⁻¹) * (b : ZMod n)).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_val,
    ← ZMod.coe_unitOfCoprime, ZMod.cast_id, ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]
  exact h

theorem step_even {x : ℕ} (h : Even x) : shortcutStep x = x / 2 := by
  rw [shortcutStep, if_pos h]

/-- Iterating the shortcut step over an even run of halvings. -/
theorem iter_div_two_pow (m : ℕ) : ∀ x : ℕ, 0 < x → 2^m ∣ x →
    shortcutStep^[m] x = x / 2^m := by
  induction m with
  | zero => intro x _ _; simp
  | succ m ih =>
    intro x hx hd
    have hd2 : 2 ∣ x := dvd_trans (dvd_pow_self 2 (by omega)) hd
    obtain ⟨y, rfl⟩ := hd2
    have hy : 0 < y := by omega
    have hd' : 2^m ∣ y := by
      obtain ⟨z, hz⟩ := hd
      refine ⟨z, ?_⟩
      apply Nat.mul_left_cancel (show 0 < 2 by norm_num)
      rw [hz, pow_succ]; ring
    rw [iterate_succ_apply, step_even ⟨y, two_mul y⟩,
      Nat.mul_div_cancel_left y (show 0 < 2 by norm_num), ih y hy hd']
    rw [pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left y (show 0 < 2 by norm_num)]

theorem L_pos (G : ℕ) : 0 < SbHorizon.L G := by
  rcases Nat.eq_zero_or_pos (SbHorizon.L G) with h0 | hpos
  · exfalso
    have h1 := (SbHorizon.L_spec G).1
    rw [h0] at h1
    have h2 : (2 : ℕ)^(G + 6) ≤ 3^(G + 5) := by
      calc (2 : ℕ)^(G + 6) = 64 * 2^G := by rw [pow_add]; ring
        _ ≤ 243 * 3^G :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) G)
        _ = 3^(G + 5) := by rw [pow_add]; ring
    simp only [add_zero] at h1
    omega
  · exact hpos

/-- Minimality of `L`: the previous exponent still does not exceed `3^(G+5)`. -/
theorem L_min (G : ℕ) : (2 : ℕ)^(G + SbHorizon.L G + 5) ≤ 3^(G + 5) := by
  have hL := L_pos G
  have h := (SbHorizon.L_spec G).2 (SbHorizon.L G - 1) (by omega)
  have e : G + (SbHorizon.L G - 1) + 6 = G + SbHorizon.L G + 5 := by omega
  rwa [e] at h

/-- Core drop statement for one member whose cofactor satisfies the pinned
congruence `hX`: `v2(3^(G+2) u - 1) = L G` exactly (packaged as `∃ q` form
proved inside from `hu`/`hu0`), together with largeness `hbig` of `u`. -/
theorem first_drop {k G u0 : ℕ}
    (ht2 : 2^G ∣ 17 + 243 * k)
    (hu : (17 + 243 * k) / 2^G ≡ u0 [MOD 2^(SbHorizon.L G + 1)])
    (hu0 : 3^(G + 2) * u0 ≡ 1 + 2^(SbHorizon.L G) [MOD 2^(SbHorizon.L G + 1)])
    (hbig : 35 * 2^(SbHorizon.L G) < (17 + 243 * k) / 2^G) :
    (∀ i ≤ SbHorizon.H G, 39 + 576 * k ≤ shortcutStep^[i] (39 + 576 * k)) ∧
    shortcutStep^[SbHorizon.H G + 1] (39 + 576 * k) < 39 + 576 * k := by
  set L := SbHorizon.L G with hLdef
  have hL1 : 0 < L := L_pos G
  have hH : SbHorizon.H G = G + 5 + L := rfl
  have ht2c : 2^G ∣ 17 + 243 * k := ht2
  obtain ⟨u, hu2⟩ := ht2c
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hu2; omega
    · exact h
  have hu_div : (17 + 243 * k) / 2^G = u :=
    by rw [hu2, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) G)]
  rw [hu_div] at hu hbig
  -- `v2 (3^(G+2) * u - 1) = L` exactly, in explicit form.
  have hmod : 3^(G + 2) * u ≡ 1 + 2^L [MOD 2^(L + 1)] :=
    (Nat.ModEq.mul_left _ hu).trans hu0
  obtain ⟨q, hq⟩ : ∃ q, 3^(G + 2) * u - 1 = 2^(L + 1) * q + 2^L := by
    have hM : (1 + 2^L) < 2^(L + 1) := by
      have hp : 0 < (2 : ℕ)^L := pow_pos (by norm_num) L
      have h2L : 2 ≤ (2 : ℕ)^L := by
        calc (2 : ℕ) = 2^1 := by norm_num
          _ ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hL1
      have e : (2 : ℕ)^(L + 1) = 2^L + 2^L := by rw [pow_succ]; ring
      omega
    have h1 : (3^(G + 2) * u) % 2^(L + 1) = 1 + 2^L := by
      have h1' : (3^(G + 2) * u) % 2^(L + 1) = (1 + 2^L) % 2^(L + 1) := hmod
      rwa [Nat.mod_eq_of_lt hM] at h1'
    refine ⟨(3^(G + 2) * u) / 2^(L + 1), ?_⟩
    have hdiv := Nat.div_add_mod (3^(G + 2) * u) (2^(L + 1))
    rw [h1] at hdiv
    have hge : 1 ≤ 3^(G + 2) * u :=
      Nat.mul_pos (pow_pos (by norm_num) _) hu_pos
    omega
  set w := 2 * q + 1 with hwdef
  have hX0 : 3^(G + 2) * u - 1 = 2^L * w := by
    rw [hq, hwdef, pow_succ]; ring
  have hXpos : 0 < 3^(G + 2) * u - 1 := by
    have hgt : 1 < 3^(G + 2) * u := by
      calc (1 : ℕ) < 3^(G + 2) := Nat.one_lt_pow (by omega) (by norm_num)
        _ ≤ 3^(G + 2) * u := by
            have h := Nat.mul_le_mul_left (3^(G + 2)) hu_pos
            simpa using h
    omega
  have hdvd : ∀ r ≤ L, 2^r ∣ (3^(G + 2) * u - 1) := by
    intro r hr
    refine ⟨2^(L + 1 - r) * q + 2^(L - r), ?_⟩
    rw [hq]
    have e1 : (2 : ℕ)^(L + 1) = 2^r * 2^(L + 1 - r) := by
      rw [← pow_add]; congr 1; omega
    have e2 : (2 : ℕ)^L = 2^r * 2^(L - r) := by
      rw [← pow_add]; congr 1; omega
    rw [e1, e2]; ring
  have hident : 27 * (39 + 576 * k) + 35 = 64 * (2^G * u) := by omega
  have hrun : shortcutStep^[G + 6] (39 + 576 * k) = 3^(G + 2) * u - 1 := by
    rw [sb_run ht2, hu_div]
  have hmin : (2 : ℕ)^(G + L + 5) ≤ 3^(G + 5) := by
    have h := L_min G
    rwa [← hLdef] at h
  have hspec1 : 3^(G + 5) < 64 * 2^(G + L) := by
    have h1 := (SbHorizon.L_spec G).1
    rw [← hLdef] at h1
    have e : (2 : ℕ)^(G + L + 6) = 64 * 2^(G + L) := by
      rw [pow_add (2 : ℕ) (G + L) 6]; ring
    rwa [e] at h1
  have e27 : (27 : ℕ) * (39 + 576 * k) * 2^L
      = 64 * 2^(G + L) * u - 35 * 2^L := by
    have h27 : 27 * (39 + 576 * k) = 64 * (2^G * u) - 35 := by omega
    calc 27 * (39 + 576 * k) * 2^L = (64 * (2^G * u) - 35) * 2^L := by rw [h27]
      _ = 64 * 2^(G + L) * u - 35 * 2^L := by
        rw [tsub_mul]
        congr 1
        rw [pow_add (2 : ℕ) G L]; ring
  have h54 : (54 : ℕ) * 3^(G + 2) = 2 * 3^(G + 5) := by
    have e : (3 : ℕ)^(G + 5) = 3^(G + 2) * 27 := by
      rw [pow_add (3 : ℕ) (G + 2) 3]; norm_num
    rw [e]; ring
  have e54 : 27 * (2 * w) * 2^L = 2 * (3^(G + 5)) * u - 54 := by
    have hge : 1 ≤ 3^(G + 2) * u :=
      Nat.mul_pos (pow_pos (by norm_num) _) hu_pos
    have h54' : 27 * (3^(G + 2) * u) = 3^(G + 5) * u := by
      have h27p : (27 : ℕ) * 3^(G + 2) = 3^(G + 5) := by
        have e : (3 : ℕ)^(G + 5) = 3^(G + 2) * 27 := by
          rw [pow_add (3 : ℕ) (G + 2) 3]; norm_num
        rw [e]; ring
      rw [← mul_assoc, h27p]
    calc 27 * (2 * w) * 2^L = 27 * (2^L * w) * 2 := by ring
      _ = 2 * (27 * (3^(G + 2) * u - 1)) := by rw [← hX0]; ring
      _ = 2 * (3^(G + 5)) * u - 54 := by
        have h1 : 27 * (3^(G + 2) * u - 1) = 3^(G + 5) * u - 27 := by omega
        rw [h1]
        have hge2 : 27 ≤ 3^(G + 5) * u := by
          have e5 : (3 : ℕ)^5 ≤ 3^(G + 5) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at e5
          calc (27 : ℕ) ≤ 243 := by norm_num
            _ ≤ 3^(G + 5) := e5
            _ ≤ 3^(G + 5) * u := by
                have h := Nat.mul_le_mul_left (3^(G + 5)) hu_pos
                simpa using h
        have er : (2 : ℕ) * 3^(G + 5) * u = 2 * (3^(G + 5) * u) := by ring
        rw [er]
        omega
  have h2w : 39 + 576 * k ≤ 2 * w := by
    have key : 64 * 2^(G + L) * u ≤ 2 * (3^(G + 5)) * u := by
      have e : (2 : ℕ) * 2^(G + L + 5) = 64 * 2^(G + L) := by
        rw [pow_add (2 : ℕ) (G + L) 5]; ring
      calc 64 * 2^(G + L) * u = 2 * (2^(G + L + 5)) * u := by rw [e]
        _ ≤ 2 * (3^(G + 5)) * u :=
          Nat.mul_le_mul_right u (Nat.mul_le_mul_left 2 hmin)
    have hle : 27 * (39 + 576 * k) * 2^L ≤ 27 * (2 * w) * 2^L := by
      rw [e27, e54]
      have h2L : (2 : ℕ) ≤ 2^L := by
        calc (2 : ℕ) = 2^1 := by norm_num
          _ ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hL1
      omega
    have hpos : 0 < 27 * 2^L := by positivity
    apply le_of_mul_le_mul_left (a := 27 * 2^L) _ hpos
    calc (27 * 2^L) * (39 + 576 * k) = 27 * (39 + 576 * k) * 2^L := by ring
      _ ≤ 27 * (2 * w) * 2^L := hle
      _ = (27 * 2^L) * (2 * w) := by ring
  have hdrop : w < 39 + 576 * k := by
    have hw27 : 27 * (w * 2^L) = 3^(G + 5) * u - 27 := by
      have hge : 1 ≤ 3^(G + 2) * u :=
        Nat.mul_pos (pow_pos (by norm_num) _) hu_pos
      have h27p : (27 : ℕ) * 3^(G + 2) = 3^(G + 5) := by
        have e : (3 : ℕ)^(G + 5) = 3^(G + 2) * 27 := by
          rw [pow_add (3 : ℕ) (G + 2) 3]; norm_num
        rw [e]; ring
      have h54m : 27 * (3^(G + 2) * u) = 3^(G + 5) * u := by
        rw [← mul_assoc, h27p]
      calc 27 * (w * 2^L) = 27 * (2^L * w) := by ring
        _ = 27 * (3^(G + 2) * u - 1) := by rw [← hX0]
        _ = 3^(G + 5) * u - 27 := by omega
    have hlt : 27 * (w * 2^L) < 27 * (39 + 576 * k) * 2^L := by
      rw [hw27, e27]
      have hle1 : 3^(G + 5) * u + u ≤ 64 * 2^(G + L) * u := by
        calc 3^(G + 5) * u + u = (3^(G + 5) + 1) * u := by ring
          _ ≤ 64 * 2^(G + L) * u := Nat.mul_le_mul_right u hspec1
      have hge2 : 27 ≤ 3^(G + 5) * u := by
        have e5 : (3 : ℕ)^5 ≤ 3^(G + 5) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at e5
        calc (27 : ℕ) ≤ 243 := by norm_num
          _ ≤ 3^(G + 5) := e5
          _ ≤ 3^(G + 5) * u := by
              have h := Nat.mul_le_mul_left (3^(G + 5)) hu_pos
              simpa using h
      omega
    have hpos : 0 < 27 * 2^L := by positivity
    have hlt2 : (27 * 2^L) * w < (27 * 2^L) * (39 + 576 * k) := by
      calc (27 * 2^L) * w = 27 * (w * 2^L) := by ring
        _ < 27 * (39 + 576 * k) * 2^L := hlt
        _ = (27 * 2^L) * (39 + 576 * k) := by ring
    exact (Nat.mul_lt_mul_left hpos).mp hlt2
  constructor
  · intro i hi
    rw [hH] at hi
    rcases (show i ≤ G + 6 ∨ G + 6 < i by omega) with h1 | h1
    · exact sb_no_drop ht2 i h1
    · obtain ⟨r, rfl⟩ : ∃ r, i = r + (G + 6) := ⟨i - (G + 6), by omega⟩
      have hr1 : r + 1 ≤ L := by omega
      rw [iterate_add_apply, hrun,
        iter_div_two_pow r _ hXpos (hdvd r (by omega))]
      have hdiv : (3^(G + 2) * u - 1) / 2^r = 2^(L - r) * w := by
        rw [hX0]
        have e : (2 : ℕ)^L = 2^r * 2^(L - r) := by
          rw [← pow_add]; congr 1; omega
        rw [e, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) r)]
      rw [hdiv]
      have h2le : (2 : ℕ) ≤ 2^(L - r) := by
        calc (2 : ℕ) = 2^1 := by norm_num
          _ ≤ 2^(L - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans h2w (Nat.mul_le_mul_right w h2le)
  · have eH : SbHorizon.H G + 1 = L + (G + 6) := by rw [hH]; omega
    rw [eH, iterate_add_apply, hrun,
      iter_div_two_pow L _ hXpos (hdvd L le_rfl)]
    have hdiv : (3^(G + 2) * u - 1) / 2^L = w := by
      rw [hX0, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) L)]
    rw [hdiv]; exact hdrop

/-- Consequences of the two class congruences for one member `k`. -/
theorem class_props {G u0 k : ℕ}
    (hu0 : 3^(G + 2) * u0 ≡ 1 + 2^(SbHorizon.L G) [MOD 2^(SbHorizon.L G + 1)])
    (hk2 : 17 + 243 * k ≡ 2^G * u0 [MOD 2^(G + SbHorizon.L G + 1)]) :
    2^G ∣ (17 + 243 * k) ∧ ¬ 2^(G + 1) ∣ (17 + 243 * k) ∧
    (17 + 243 * k) / 2^G ≡ u0 [MOD 2^(SbHorizon.L G + 1)] := by
  set L := SbHorizon.L G with hLdef
  have hL1 : 0 < L := L_pos G
  have hdvdG : 2^G ∣ (17 + 243 * k) := by
    have h := hk2.of_dvd (show (2 : ℕ)^G ∣ 2^(G + L + 1) from
      ⟨2^(L + 1), by rw [← pow_add]; congr 1⟩)
    have hmod : (17 + 243 * k) % 2^G = (2^G * u0) % 2^G := h
    rw [Nat.mul_mod_right] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hdvdGc : 2^G ∣ (17 + 243 * k) := hdvdG
  obtain ⟨u, hu2⟩ := hdvdGc
  have hu_div : (17 + 243 * k) / 2^G = u :=
    by rw [hu2, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) G)]
  have hu_mod : u ≡ u0 [MOD 2^(L + 1)] := by
    have hM : (2 : ℕ)^(G + L + 1) = 2^G * 2^(L + 1) := pow_add (2 : ℕ) G (L + 1)
    rcases le_total (17 + 243 * k) (2^G * u0) with hle | hle
    · have hdvd := (Nat.modEq_iff_dvd' hle).mp hk2
      obtain ⟨q, hq⟩ := hdvd
      have h1 : 2^G * u0 = (17 + 243 * k) + 2^(G + L + 1) * q := by omega
      have hEq : 2^G * u0 = 2^G * (u + 2^(L + 1) * q) := by
        rw [h1, hu2, hM]; ring
      have hEq2 : u0 = u + 2^(L + 1) * q :=
        Nat.mul_left_cancel (pow_pos (by norm_num) G) hEq
      rw [hEq2]
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right u _)).mpr
        ⟨q, by rw [Nat.add_sub_cancel_left]⟩
    · have hdvd := (Nat.modEq_iff_dvd' hle).mp hk2.symm
      obtain ⟨q, hq⟩ := hdvd
      have h1 : 17 + 243 * k = 2^G * u0 + 2^(G + L + 1) * q := by omega
      have hEq : 2^G * u = 2^G * (u0 + 2^(L + 1) * q) := by
        rw [← hu2, h1, hM]; ring
      have hEq2 : u = u0 + 2^(L + 1) * q :=
        Nat.mul_left_cancel (pow_pos (by norm_num) G) hEq
      rw [hEq2]
      exact ((Nat.modEq_iff_dvd' (Nat.le_add_right u0 _)).mpr
        ⟨q, by rw [Nat.add_sub_cancel_left]⟩).symm
  have hu0odd : Odd u0 := by
    have h2L0 : 2^L % 2 = 0 := by
      have hdvd2 : 2 ∣ 2^L := dvd_pow_self 2 (by omega)
      omega
    have hprod : Odd (3^(G + 2) * u0) := by
      have hmod2 : 3^(G + 2) * u0 ≡ 1 + 2^L [MOD 2] :=
        hu0.of_dvd ⟨2^L, by rw [pow_succ]; ring⟩
      have hmod2' : (3^(G + 2) * u0) % 2 = (1 + 2^L) % 2 := hmod2
      exact Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp hprod).2
  have huodd : Odd u := by
    have hmod2 : u ≡ u0 [MOD 2] :=
      hu_mod.of_dvd ⟨2^L, by rw [pow_succ]; ring⟩
    have hmod2' : u % 2 = u0 % 2 := hmod2
    rw [Nat.odd_iff] at hu0odd ⊢
    omega
  refine ⟨hdvdG, ?_, by rw [hu_div]; exact hu_mod⟩
  intro hcon
  have h2u : 2 ∣ u := by
    have e : (2 : ℕ)^(G + 1) = 2^G * 2 := by rw [pow_succ]
    rw [hu2, e] at hcon
    exact (mul_dvd_mul_iff_left (pow_pos (by norm_num) G).ne').mp hcon
  have hodd1 : u % 2 = 1 := Nat.odd_iff.mp huodd
  have heven0 : u % 2 = 0 := by omega
  omega

/-- The CRT residue class: `u0` pinning `v2 (3^(G+2) u - 1) = L`, and `a`
pinning `17 + 243k ≡ 2^G * u0 [MOD 2^(G+L+1)]` together with `k ≡ 1 [MOD 3^56]`. -/
theorem exists_class (G : ℕ) :
    ∃ a u0 : ℕ,
      3^(G + 2) * u0 ≡ 1 + 2^(SbHorizon.L G) [MOD 2^(SbHorizon.L G + 1)] ∧
      ∀ k : ℕ, k ≡ a [MOD 3^56 * 2^(G + SbHorizon.L G + 1)] →
        k ≡ 1 [MOD 3^56] ∧
        17 + 243 * k ≡ 2^G * u0 [MOD 2^(G + SbHorizon.L G + 1)] := by
  set L := SbHorizon.L G with hLdef
  have hL1 : 0 < L := L_pos G
  obtain ⟨x, hx⟩ := exists_mul_modEq (a := 3^(G + 2)) (n := 2^(L + 1))
    (pow_pos (by norm_num) _) (by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.pow_right
      decide) (1 + 2^L)
  set u0 := x % 2^(L + 1) with hu0def
  have hu0mod : 3^(G + 2) * u0 ≡ 1 + 2^L [MOD 2^(L + 1)] :=
    (Nat.ModEq.mul_left _ (Nat.mod_modEq x (2^(L + 1)))).trans hx
  obtain ⟨k0, hk0⟩ := exists_mul_modEq (a := 243) (n := 2^(G + L + 1))
    (pow_pos (by norm_num) _) (by
      apply Nat.Coprime.pow_right
      decide) (2^G * u0 + 17 * 2^(G + L + 1) - 17)
  have hk0' : 17 + 243 * k0 ≡ 2^G * u0 [MOD 2^(G + L + 1)] := by
    have h1 : 243 * k0 + 17
        ≡ (2^G * u0 + 17 * 2^(G + L + 1) - 17) + 17 [MOD 2^(G + L + 1)] :=
      Nat.ModEq.add_right _ hk0
    have h2 : (2^G * u0 + 17 * 2^(G + L + 1) - 17) + 17
        = 2^G * u0 + 17 * 2^(G + L + 1) := by
      have hge : 17 ≤ 2^G * u0 + 17 * 2^(G + L + 1) := by
        have hp : 0 < (2 : ℕ)^(G + L + 1) := pow_pos (by norm_num) _
        omega
      omega
    have h3 : 2^G * u0 + 17 * 2^(G + L + 1) ≡ 2^G * u0 [MOD 2^(G + L + 1)] := by
      show (2^G * u0 + 17 * 2^(G + L + 1)) % 2^(G + L + 1)
        = (2^G * u0) % 2^(G + L + 1)
      rw [mul_comm 17 (2^(G + L + 1)), Nat.add_mul_mod_self_left]
    have h23 : (2^G * u0 + 17 * 2^(G + L + 1) - 17) + 17
        ≡ 2^G * u0 [MOD 2^(G + L + 1)] := by rw [h2]; exact h3
    have h4 := h1.trans h23
    rw [add_comm 17 (243 * k0)]
    exact h4
  obtain ⟨z, hz⟩ := exists_mul_modEq (a := 2^(G + L + 1)) (n := 3^56)
    (pow_pos (by norm_num) _) (by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.pow_right
      decide) (1 + 3^56 * (k0 + 1) - k0)
  refine ⟨k0 + 2^(G + L + 1) * z, u0, hu0mod, ?_⟩
  intro k hk
  have hk3M : k ≡ k0 + 2^(G + L + 1) * z [MOD 3^56] :=
    hk.of_dvd (dvd_mul_right _ _)
  have hk2M : k ≡ k0 + 2^(G + L + 1) * z [MOD 2^(G + L + 1)] :=
    hk.of_dvd ⟨3^56, by ring⟩
  constructor
  · have e1 : k0 + 2^(G + L + 1) * z ≡ 1 [MOD 3^56] := by
      have h1 : k0 + 2^(G + L + 1) * z
          ≡ k0 + (1 + 3^56 * (k0 + 1) - k0) [MOD 3^56] :=
        Nat.ModEq.add_left _ hz
      have h2 : k0 + (1 + 3^56 * (k0 + 1) - k0) = 1 + 3^56 * (k0 + 1) := by
        have hge : k0 ≤ 1 + 3^56 * (k0 + 1) := by
          have hp : 0 < (3 : ℕ)^56 := pow_pos (by norm_num) _
          have hle : k0 + 1 ≤ 3^56 * (k0 + 1) :=
            Nat.le_mul_of_pos_left _ hp
          omega
        omega
      rw [h2] at h1
      have h3 : 1 + 3^56 * (k0 + 1) ≡ 1 [MOD 3^56] := by
        show (1 + 3^56 * (k0 + 1)) % 3^56 = 1 % 3^56
        rw [Nat.add_mul_mod_self_left]
      exact h1.trans h3
    exact hk3M.trans e1
  · have e2 : k ≡ k0 [MOD 2^(G + L + 1)] := by
      have h1 : k0 + 2^(G + L + 1) * z ≡ k0 [MOD 2^(G + L + 1)] := by
        show (k0 + 2^(G + L + 1) * z) % 2^(G + L + 1) = k0 % 2^(G + L + 1)
        rw [Nat.add_mul_mod_self_left]
      exact hk2M.trans h1
    have h2 : 243 * k ≡ 243 * k0 [MOD 2^(G + L + 1)] := Nat.ModEq.mul_left _ e2
    have h3 : 17 + 243 * k ≡ 17 + 243 * k0 [MOD 2^(G + L + 1)] :=
      Nat.ModEq.add_left _ h2
    exact h3.trans hk0'

theorem size_ge_of_pow_le {n B : ℕ} (h : 2^B ≤ n) : B ≤ n.size := by
  rcases B with _ | B
  · exact Nat.zero_le _
  · by_contra hc
    push_neg at hc
    have hle : n.size ≤ B := by omega
    have h1 : n < 2^B := Nat.size_le.mp hle
    have h2 : (2 : ℕ)^B ≤ 2^(B + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- The CRT counterexample family: for every `G`, a progression of `k` with
`v2(17 + 243k) = G` exactly, `k ≡ 1 [MOD 3^56]`, relative density `2^-L G`
inside the base class `{v2 = G, k ≡ 1 [MOD 3^56]}` (modulus ratio
`(3^56 * 2^(G+1)) / (3^56 * 2^(G+1+L G)) = 1 / 2^(L G)`), bit length unbounded
along the progression, no drop of `sb = 39 + 576k` through clock `H G`, and a
strict drop at clock `H G + 1 ≤ Nat.size sb`. -/
theorem counterexample_family (G : ℕ) :
    ∃ a u0 M : ℕ,
      M = 3^56 * 2^(G + SbHorizon.L G + 1) ∧ 0 < M ∧
      ((3^56 * 2^(G + 1) : ℕ) : ℚ) / (M : ℚ)
        = 1 / ((2 : ℚ)^(SbHorizon.L G)) ∧
      (∀ k : ℕ, k ≡ a [MOD M] →
        k ≡ 1 [MOD 3^56] ∧ 2^G ∣ (17 + 243 * k) ∧
        ¬ 2^(G + 1) ∣ (17 + 243 * k) ∧
        (17 + 243 * k) / 2^G ≡ u0 [MOD 2^(SbHorizon.L G + 1)]) ∧
      ∀ j0 B : ℕ, ∃ j : ℕ, j0 ≤ j ∧ ∃ k : ℕ, k ≡ a [MOD M] ∧
        B ≤ Nat.size (39 + 576 * k) ∧
        SbHorizon.H G + 1 ≤ Nat.size (39 + 576 * k) ∧
        (∀ i ≤ SbHorizon.H G, 39 + 576 * k ≤ shortcutStep^[i] (39 + 576 * k)) ∧
        shortcutStep^[SbHorizon.H G + 1] (39 + 576 * k) < 39 + 576 * k := by
  obtain ⟨a, u0, hu0mod, hclass⟩ := exists_class G
  set L := SbHorizon.L G with hLdef
  set M := 3^56 * 2^(G + L + 1) with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  refine ⟨a, u0, M, hMdef, hMpos, ?_, ?_, ?_⟩
  · rw [hMdef]
    push_cast
    have e : (2 : ℚ)^(G + L + 1) = 2^(G + 1) * 2^L := by
      have ei : G + L + 1 = (G + 1) + L := by omega
      rw [ei, pow_add]
    rw [e]
    have h1 : ((3 : ℚ)^56 * 2^(G + 1)) ≠ 0 := by positivity
    have h2 : (2 : ℚ)^L ≠ 0 := by positivity
    field_simp
  · intro k hk
    rw [hMdef] at hk
    obtain ⟨hk3, hk2⟩ := hclass k hk
    obtain ⟨hd1, hd2, hd3⟩ := class_props hu0mod hk2
    exact ⟨hk3, hd1, hd2, hd3⟩
  · intro j0 B
    set j := max (max j0 (max (2^B) (2^(SbHorizon.H G + 1))))
      (35 * 2^(G + L) + 1) with hjdef
    have hj0 : j0 ≤ j := le_max_of_le_left (le_max_left _ _)
    have hjB : 2^B ≤ j :=
      le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
    have hjH : 2^(SbHorizon.H G + 1) ≤ j :=
      le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    have hjbig : 35 * 2^(G + L) + 1 ≤ j := le_max_right _ _
    have hMj : j ≤ M * j := Nat.le_mul_of_pos_left j hMpos
    have hkmod : a + M * j ≡ a [MOD M] := by
      show (a + M * j) % M = a % M
      rw [Nat.add_mul_mod_self_left]
    obtain ⟨hk3, hk2⟩ := hclass (a + M * j) (by rw [hMdef] at hkmod; exact hkmod)
    obtain ⟨hd1, hd2, hd3⟩ := class_props hu0mod hk2
    have htbig : 35 * 2^(G + L) < 17 + 243 * (a + M * j) := by omega
    have htu : 2^G * ((17 + 243 * (a + M * j)) / 2^G)
        = 17 + 243 * (a + M * j) := Nat.mul_div_cancel' hd1
    have hlt : 2^G * (35 * 2^L) < 2^G * ((17 + 243 * (a + M * j)) / 2^G) := by
      rw [htu]
      have e : (2 : ℕ)^G * (35 * 2^L) = 35 * 2^(G + L) := by
        rw [pow_add (2 : ℕ) G L]; ring
      rw [e]; exact htbig
    have hbig : 35 * 2^L < (17 + 243 * (a + M * j)) / 2^G :=
      (Nat.mul_lt_mul_left (pow_pos (by norm_num) G)).mp hlt
    obtain ⟨hnd, hdr⟩ := first_drop hd1 hd3 hu0mod hbig
    rw [hMdef] at hkmod
    refine ⟨j, hj0, a + M * j, hkmod, ?_, ?_, hnd, hdr⟩
    · apply size_ge_of_pow_le; omega
    · apply size_ge_of_pow_le; omega

end CollatzConjecture.SbCounterexample
