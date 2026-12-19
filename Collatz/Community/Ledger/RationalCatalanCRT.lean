import Collatz.Community.Ledger.RationalCatalanMembership
import Collatz.Community.Ledger.ItineraryBijection
import Mathlib.Data.ZMod.Basic

/-!
CRT layer of Principia part `lean-cc4683a5f0f8`, formalizing
jackrichardson's `n-88b3126571` §1-2 following the spec in
`n-92d4ada8ac`, on top of the landed stages
(`RationalCatalan.card_good`, `RationalCatalanStages`, and
`RationalCatalanMembership.InE` / `mem_E_of_ratios`).

Contents: CRT representatives `rep_spec` (a residue mod `2^H` agreeing
mod `2^a` with `n1` lifts to a representative `< odd * 2^H` in the
progression `n1 mod odd * 2^a`), `rep_injective`, the counting bound
`card_rep_nonzero` (at least `#residues - 1` nonzero representatives,
discarding the possible zero), `word_rep_injective` via
`ItineraryBijection.phi`, and the dyadic asymptotic pair
`dyadic_asymptotic` / `not_mem_E_of_few_odd` from
`RationalCatalanStages.dyadic_ineq`.

The entropy layer (`n-c1642e8691`) and asymptotic packaging
(`n-74c8df0c8c`) are not included. Neither row-314 callback is
discharged; Collatz is not proved.
-/

namespace RationalCatalanCRT

open RationalCatalanStages RationalCatalanMembership

/-- Powers of two are coprime to any odd number. -/
private lemma coprime_two_pow_of_odd {odd H : ℕ} (hodd : Odd odd) :
    Nat.Coprime (2 ^ H) odd := by
  obtain ⟨ko, hko⟩ := hodd
  have hcop2 : Nat.Coprime 2 odd := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    rintro ⟨k, hk⟩
    omega
  exact Nat.Coprime.pow_left H hcop2

/-- CRT representative: if `x` agrees with `n1` modulo `2^a` and
`a ≤ H`, there is a representative `< odd * 2^H` congruent to `x`
modulo `2^H` and to `n1` modulo `odd * 2^a`. -/
theorem rep_spec {odd a H n1 x : ℕ} (hodd : Odd odd) (haH : a ≤ H)
    (hagree : x % 2 ^ a = n1 % 2 ^ a) :
    ∃ n, n < odd * 2 ^ H ∧ n % 2 ^ H = x % 2 ^ H ∧
      n % (odd * 2 ^ a) = n1 % (odd * 2 ^ a) := by
  obtain ⟨ko, hko⟩ := hodd
  have hoddpos : 0 < odd := by omega
  haveI : NeZero odd := ⟨by omega⟩
  have hcopH : Nat.Coprime (2 ^ H) odd := coprime_two_pow_of_odd ⟨ko, hko⟩
  have hcopA : Nat.Coprime odd (2 ^ a) :=
    (coprime_two_pow_of_odd (H := a) ⟨ko, hko⟩).symm
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (2 ^ H) odd).mpr hcopH
  have hu2 : (2 : ZMod odd) ^ H = (u : ZMod odd) := by
    have h := hu.symm
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have huu : (u : ZMod odd) * ((u⁻¹ : (ZMod odd)ˣ) : ZMod odd) = 1 := by
    exact_mod_cast Units.mul_inv u
  set x' := x % 2 ^ H with hx'
  set tz : ZMod odd :=
    ((n1 : ZMod odd) - (x' : ZMod odd)) * ((u⁻¹ : (ZMod odd)ˣ) : ZMod odd) with htz
  have hx'lt : x' < 2 ^ H := by
    rw [hx']
    exact Nat.mod_lt _ (pow_pos (by norm_num) H)
  refine ⟨x' + 2 ^ H * tz.val, ?_, ?_, ?_⟩
  · calc x' + 2 ^ H * tz.val < 2 ^ H + 2 ^ H * tz.val :=
          Nat.add_lt_add_right hx'lt _
      _ = 2 ^ H * (1 + tz.val) := by ring
      _ ≤ 2 ^ H * odd :=
          Nat.mul_le_mul_left _ (by have := ZMod.val_lt tz; omega)
      _ = odd * 2 ^ H := mul_comm _ _
  · rw [hx', Nat.add_mul_mod_self_left, Nat.mod_mod]
  · have hcast : ((x' + 2 ^ H * tz.val : ℕ) : ZMod odd) = (n1 : ZMod odd) := by
      push_cast
      rw [ZMod.natCast_zmod_val, htz, hu2]
      have hstep : (u : ZMod odd) *
            (((n1 : ZMod odd) - (x' : ZMod odd)) *
              ((u⁻¹ : (ZMod odd)ˣ) : ZMod odd))
          = (n1 : ZMod odd) - (x' : ZMod odd) := by
        calc (u : ZMod odd) *
              (((n1 : ZMod odd) - (x' : ZMod odd)) *
                ((u⁻¹ : (ZMod odd)ˣ) : ZMod odd))
            = ((n1 : ZMod odd) - (x' : ZMod odd)) *
                ((u : ZMod odd) * ((u⁻¹ : (ZMod odd)ˣ) : ZMod odd)) := by ring
          _ = ((n1 : ZMod odd) - (x' : ZMod odd)) * 1 := by rw [huu]
          _ = (n1 : ZMod odd) - (x' : ZMod odd) := mul_one _
      rw [hstep, add_comm, sub_add_cancel]
    have hmododd : (x' + 2 ^ H * tz.val) ≡ n1 [MOD odd] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hmod2a : (x' + 2 ^ H * tz.val) ≡ n1 [MOD 2 ^ a] := by
      have e1 : (x' + 2 ^ H * tz.val) % 2 ^ H = x' := by
        rw [hx', Nat.add_mul_mod_self_left, Nat.mod_mod]
      show (x' + 2 ^ H * tz.val) % 2 ^ a = n1 % 2 ^ a
      rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 haH), e1, hx',
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 haH)]
      exact hagree
    have hcomb : (x' + 2 ^ H * tz.val) ≡ n1 [MOD Nat.lcm odd (2 ^ a)] :=
      (Nat.modEq_and_modEq_iff_modEq_lcm).mp ⟨hmododd, hmod2a⟩
    rw [Nat.Coprime.lcm_eq_mul hcopA] at hcomb
    exact hcomb

/-- The CRT representative attached to an agreeing residue (by choice). -/
noncomputable def repOf {odd a H : ℕ} (n1 : ℕ) (hodd : Odd odd) (haH : a ≤ H)
    (r : ℕ) : ℕ :=
  if h : r % 2 ^ a = n1 % 2 ^ a then Classical.choose (rep_spec hodd haH h) else 0

lemma repOf_spec {odd a H n1 : ℕ} (hodd : Odd odd) (haH : a ≤ H) {r : ℕ}
    (h : r % 2 ^ a = n1 % 2 ^ a) :
    repOf n1 hodd haH r < odd * 2 ^ H ∧ repOf n1 hodd haH r % 2 ^ H = r % 2 ^ H ∧
      repOf n1 hodd haH r % (odd * 2 ^ a) = n1 % (odd * 2 ^ a) := by
  unfold repOf
  rw [dif_pos h]
  exact Classical.choose_spec (rep_spec hodd haH h)

/-- Representatives of equal numbers have equal residues mod `2^H`. -/
theorem rep_injective {odd a H x y n m : ℕ}
    (hn2 : n % 2 ^ H = x % 2 ^ H) (hm2 : m % 2 ^ H = y % 2 ^ H)
    (h : n = m) : x % 2 ^ H = y % 2 ^ H := by
  rw [← hn2, ← hm2, h]

/-- Counting: a finite set of residues agreeing with `n1` modulo `2^a`
yields at least `#residues - 1` nonzero representatives below
`odd * 2^H` in the progression `n1 mod odd * 2^a` (discard the
possible zero representative). -/
theorem card_rep_nonzero {odd a H n1 : ℕ} (hodd : Odd odd) (haH : a ≤ H)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x % 2 ^ a = n1 % 2 ^ a) :
    ∃ T : Finset ℕ, (S.image (· % 2 ^ H)).card - 1 ≤ T.card ∧
      ∀ n ∈ T, n < odd * 2 ^ H ∧ n % (odd * 2 ^ a) = n1 % (odd * 2 ^ a) ∧
        n ≠ 0 := by
  classical
  set R := S.image (· % 2 ^ H) with hR
  have hRlt : ∀ r ∈ R, r < 2 ^ H := by
    intro r hr
    rw [hR] at hr
    obtain ⟨x, -, hrx⟩ := Finset.mem_image.mp hr
    rw [← hrx]
    exact Nat.mod_lt _ (pow_pos (by norm_num) H)
  have hR2a : ∀ r ∈ R, r % 2 ^ a = n1 % 2 ^ a := by
    intro r hr
    have hrx : ∃ x ∈ S, x % 2 ^ H = r := by
      rw [hR] at hr
      exact Finset.mem_image.mp hr
    obtain ⟨x, hxS, hrx⟩ := hrx
    rw [← hrx, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 haH)]
    exact hS x hxS
  have hinj : Set.InjOn (repOf n1 hodd haH) ↑R := by
    intro r₁ hr₁ r₂ hr₂ hr
    have hr₁R : r₁ ∈ R := Finset.mem_coe.mp hr₁
    have hr₂R : r₂ ∈ R := Finset.mem_coe.mp hr₂
    have h1 := (repOf_spec hodd haH (hR2a r₁ hr₁R)).2.1
    have h2 := (repOf_spec hodd haH (hR2a r₂ hr₂R)).2.1
    rw [Nat.mod_eq_of_lt (hRlt r₁ hr₁R)] at h1
    rw [Nat.mod_eq_of_lt (hRlt r₂ hr₂R)] at h2
    rw [← h1, ← h2, hr]
  refine ⟨(R.image (repOf n1 hodd haH)).erase 0, ?_, ?_⟩
  · have hcard : (R.image (repOf n1 hodd haH)).card = R.card :=
      Finset.card_image_of_injOn hinj
    by_cases h0 : (0 : ℕ) ∈ R.image (repOf n1 hodd haH)
    · have hce := Finset.card_erase_add_one h0
      omega
    · rw [Finset.erase_eq_self.mpr h0, hcard]
      omega
  · intro n hn
    rw [Finset.mem_erase] at hn
    obtain ⟨r, hrR, hrn⟩ := Finset.mem_image.mp hn.2
    have hspec := repOf_spec hodd haH (hR2a r hrR)
    subst hrn
    exact ⟨hspec.1, hspec.2.2, hn.1⟩

/-- Words with the same representative are equal, via
`ItineraryBijection.phi`: equal representatives give equal residues
mod `2^H`, hence equal words. -/
theorem word_rep_injective {H : ℕ} {w₁ w₂ : Fin H → Bool} {x y : Fin (2 ^ H)}
    (hx : ItineraryBijection.phi H x = w₁) (hy : ItineraryBijection.phi H y = w₂)
    {n₁ n₂ : ℕ} (hn₁ : n₁ % 2 ^ H = x.val) (hn₂ : n₂ % 2 ^ H = y.val)
    (hn : n₁ = n₂) : w₁ = w₂ := by
  have hxy : x = y := Fin.ext (by rw [← hn₁, ← hn₂, hn])
  rw [← hx, ← hy, hxy]

/-- Dyadic asymptotic contrapositive: if `n ≥ 2^(H' + d - 1)` and
`H' < 2^(d-1)`, survival `n ≤ T^[H'] n` forces
`2^H' < 2 * 3^oddSteps n H'`. -/
theorem dyadic_asymptotic {n H' d : ℕ} (hd : 1 ≤ d)
    (hge : 2 ^ (H' + d - 1) ≤ n) (hH' : H' < 2 ^ (d - 1))
    (hsurv : n ≤ T^[H'] n) : 2 ^ H' < 2 * 3 ^ oddSteps n H' := by
  by_contra hcon
  push_neg at hcon
  have hineq := dyadic_ineq hsurv
  have hstep1 : 2 * (2 ^ H' * n) ≤ 2 ^ H' * n + H' * 2 ^ H' * 2 ^ H' := by
    calc 2 * (2 ^ H' * n)
        ≤ 2 * (3 ^ oddSteps n H' * n + H' * 2 ^ H' * 3 ^ oddSteps n H') :=
          Nat.mul_le_mul_left 2 hineq
      _ = (2 * 3 ^ oddSteps n H') * n + H' * 2 ^ H' * (2 * 3 ^ oddSteps n H') := by ring
      _ ≤ 2 ^ H' * n + H' * 2 ^ H' * 2 ^ H' :=
          Nat.add_le_add (Nat.mul_le_mul_right n hcon) (Nat.mul_le_mul_left _ hcon)
  have hnle : 2 ^ H' * n ≤ H' * 2 ^ H' * 2 ^ H' := by omega
  have hnle2 : n ≤ H' * 2 ^ H' :=
    Nat.le_of_mul_le_mul_left (by
      calc 2 ^ H' * n ≤ H' * 2 ^ H' * 2 ^ H' := hnle
        _ = 2 ^ H' * (H' * 2 ^ H') := by ring) (pow_pos (by norm_num) H')
  have hlt : H' * 2 ^ H' < 2 ^ (d - 1) * 2 ^ H' :=
    Nat.mul_lt_mul_of_pos_right hH' (pow_pos (by norm_num) H')
  have hpow : 2 ^ (d - 1) * 2 ^ H' = 2 ^ (H' + d - 1) := by
    rw [← pow_add]
    congr 1
    omega
  omega

/-- Few odd steps exclude membership in `E`: under the dyadic size
and window hypotheses, `2 * 3^oddSteps n H' ≤ 2^H'` implies
`n ∉ E`. -/
theorem not_mem_E_of_few_odd {n H' d : ℕ} (hd : 1 ≤ d) (hn1 : 1 ≤ n)
    (hge : 2 ^ (H' + d - 1) ≤ n) (hH' : H' < 2 ^ (d - 1))
    (hfew : 2 * 3 ^ oddSteps n H' ≤ 2 ^ H') : ¬ InE n := by
  intro hnE
  rcases Nat.eq_zero_or_pos H' with hH0 | hHpos
  · subst hH0
    have h0 : oddSteps n 0 = 0 := by simp [oddSteps]
    rw [h0] at hfew
    norm_num at hfew
  · have hpowle : 2 ^ H' ≤ n :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hge
    have hE2 : ∀ j, 1 ≤ j → j ≤ Nat.log 2 n + 1 → n ≤ T^[j] n := hnE.2
    have hsurv : n ≤ T^[H'] n := hE2 H' hHpos (by
      by_contra hgt
      push_neg at hgt
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := by
        have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
        rwa [Nat.succ_eq_add_one] at h
      have hle2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ H' :=
        Nat.pow_le_pow_right (by norm_num) hgt.le
      omega)
    have hgt2 := dyadic_asymptotic hd hge hH' hsurv
    omega

end RationalCatalanCRT
