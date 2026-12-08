import Mathlib
import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.TriplingRevisedRank

/-! Forward contact exclusions in the two physical centered A = 4q charts.

This bounds the forward trace that starts on each displayed arm or at q.
The interval and ranked pair claims concern the individual paid vertices. -/

namespace MinusTenCRT

private theorem exists_affine_modEq {a b c m : ℕ} (hm : 0< m) (hc : b.Coprime m) :
    ∃ t : ℕ, a+b*t ≡ c [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let unit := ZMod.unitOfCoprime b hc
  let target : ZMod m := ((c:ZMod m)-(a:ZMod m)) * (↑(unit⁻¹):ZMod m)
  refine ⟨target.val, (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hb : (b:ZMod m) = ↑unit := (ZMod.coe_unitOfCoprime b hc).symm
  have hunit : (↑unit:ZMod m) * (↑(unit⁻¹):ZMod m) = 1 := by
    exact congrArg (fun x : (ZMod m)ˣ => (x : ZMod m)) (mul_inv_cancel unit)
  rw [hb, show target = ((c:ZMod m)-(a:ZMod m)) * (↑(unit⁻¹):ZMod m) by rfl]
  rw [← mul_assoc, mul_comm ((↑unit):ZMod m), mul_assoc, hunit, mul_one]
  exact add_sub_cancel _ _

/-- The modular solutions to an affine congruence with an invertible coefficient are
unbounded among natural parameters. -/
theorem affine_modEq_unbounded {a b c m : ℕ} (hm : 0< m) (hc : b.Coprime m)
    (R : ℕ) : ∃ t > R, a+b*t ≡ c [MOD m] := by
  obtain ⟨t₀, ht₀⟩ := exists_affine_modEq hm hc
  let t := t₀+m*(R+1)
  have hge : R+1 ≤ m*(R+1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (R+1) (show 1 ≤ m from hm)
  have hlarge : R< t := by dsimp [t]; omega
  have hmod : t ≡ t₀ [MOD m] := by
    dsimp [t]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  exact ⟨t, hlarge, ((hmod.mul_left b).add_left a).trans ht₀⟩

/-- Fixing the height H, choose arbitrarily large parameters whose cofactor is
odd and lies in the required phase modulo four. -/
theorem fixed_height_refinement {q₀ D : ℕ} (hD : Odd D) (h R : ℕ) :
    ∃ t > R, ∃ u : ℕ, Odd u ∧
      9*(q₀+D*t)-1 = 2^h*u ∧ (3^h*u)%4=1 := by
  let m := 2^(h+2)
  let u₀ := 3^h%4
  have hm : 0< m := Nat.pow_pos (by decide)
  have hcop : (9*D).Coprime m := by
    have hbase : (9*D).Coprime 2 :=
      Nat.coprime_two_right.mpr ((by decide : Odd 9).mul hD)
    simpa only [pow_one] using Nat.Coprime.pow 1 (h+2) hbase
  obtain ⟨t, ht, htmod⟩ :=
    affine_modEq_unbounded (a:=9*q₀) (c:=1+2^h*u₀) hm hcop R
  have htpos : 0< t := Nat.zero_lt_of_lt ht
  have hqpos : 0 < q₀+D*t := by
    have hprod : 0 < D*t := Nat.mul_pos hD.pos htpos
    omega
  have hmain : 9*(q₀+D*t) ≡ 1+2^h*u₀ [MOD m] := by
    simpa only [Nat.mul_add, ← Nat.mul_assoc] using htmod
  have hsub : 9*(q₀+D*t)-1 ≡ 2^h*u₀ [MOD m] := by
    have hcancel := Nat.ModEq.sub_right
      (show 1≤9*(q₀+D*t) by omega) (Nat.le_add_right _ _) hmain
    simpa only [Nat.add_sub_cancel_left] using hcancel
  have hsmall : 2^h ∣ m := Nat.pow_dvd_pow 2 (by omega)
  have hdvd : 2^h ∣ 9*(q₀+D*t)-1 := by
    exact Nat.modEq_zero_iff_dvd.mp ((hsub.of_dvd hsmall).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^h) u₀)))
  obtain ⟨u, hu⟩ := hdvd
  have hu_mod : u ≡ u₀ [MOD 4] := by
    rw [hu, show m=2^h*4 by dsimp [m]; rw [pow_add]; rfl] at hsub
    exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (Nat.pow_pos (by decide))) hsub
  have hu3 : u ≡ 3^h [MOD 4] := hu_mod.trans (Nat.mod_modEq _ _)
  have h3odd : Odd ((3:ℕ)^h) := (by decide : Odd (3:ℕ)).pow
  have h3mod : 3^h ≡ 1 [MOD 2] := Nat.odd_iff.mp h3odd
  have hu21 : u%2=1 := (hu3.of_dvd (by decide : 2∣4)).trans h3mod
  have hphase : 3^h*u ≡ 1 [MOD 4] := calc
    3^h*u ≡ 3^h*3^h [MOD 4] := hu3.mul_left _
    _ ≡ (3*3)^h [MOD 4] := by rw [mul_pow]
    _ ≡ 1^h [MOD 4] := (by decide : (3:ℕ)*3 ≡ 1 [MOD 4]).pow h
    _ ≡ 1 [MOD 4] := by rw [one_pow]
  exact ⟨t, ht, u, Nat.odd_iff.mpr hu21, hu, hphase⟩

/-- The required witness may always use the single height N+4. -/
theorem exponent_refinement {q₀ D : ℕ} (hD : Odd D) (N R : ℕ) :
    ∃ t > R, ∃ h u : ℕ, N+3 < h ∧ Odd u ∧
      9*(q₀+D*t)-1 = 2^h*u ∧ (3^h*u)%4=1 := by
  obtain ⟨t, ht, u, hodd, hshape, hphase⟩ := fixed_height_refinement hD (N+4) R
  exact ⟨t, ht, N+4, u, by omega, hodd, hshape, hphase⟩

end MinusTenCRT

namespace CollatzConjecture.MinusTenArms

open Function

private theorem odd_step_plus {x v : ℕ} (hx : x+1=2*v) :
    shortcutStep x+1=3*v := by
  have ho : ¬ Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep, ite_eq_right ho]
  omega

/-- Each of the first `p` shortcuts is odd while the starting value plus one
still supplies a factor of two for that step. -/
theorem iterate_odd_plus {p h u x : ℕ} (hp : p≤ h) (hx : x+1=2^h*u) :
    shortcutStep^[p] x+1=3^p*2^(h-p)*u := by
  induction p with
  | zero => simpa using hx
  | succ p ih =>
    have hs : h-p = h-(p+1)+1 := by omega
    have hprev : shortcutStep^[p] x+1 = 2*(3^p*2^(h-(p+1))*u) := by
      rw [ih (by omega), hs, pow_succ]
      ac_rfl
    rw [iterate_succ_apply', odd_step_plus hprev, pow_succ]
    ac_rfl

private theorem q_positive {q h u : ℕ} (hq : 9*q=1+2^h*u) : 0< q := by
  omega

private theorem upper_start {q h u : ℕ} (hq : 9*q=1+2^h*u) :
    (81*q-10)+1=9*2^h*u := by
  have hq0 := q_positive hq
  have hh : 81*q=9+9*2^h*u := calc
    81*q = 9*(9*q) := by ring
    _ = _ := by rw [hq]; ring
  omega

private theorem lower_start {q h u : ℕ} (hq : 9*q=1+2^h*u) :
    (9*q-2)+1=2^h*u := by
  have hq0 := q_positive hq
  omega

theorem upper_iterate {q h u p : ℕ} (hq : 9*q=1+2^h*u) (hp : p≤ h) :
    shortcutStep^[p] (81*q-10)+1=9*3^p*2^(h-p)*u := by
  have hx : 81*q-10+1=2^h*(9*u) := by rw [upper_start hq]; ac_rfl
  rw [iterate_odd_plus hp hx]
  ac_rfl

theorem lower_iterate {q h u p : ℕ} (hq : 9*q=1+2^h*u) (hp : p≤ h) :
    shortcutStep^[p] (9*q-2)+1=3^p*2^(h-p)*u :=
  iterate_odd_plus hp (lower_start hq)

private theorem exponent_le_of_mul_eq {i j a b : ℕ} (hb : Odd b)
    (h : 2^i*a=2^j*b) : i≤ j := by
  by_contra! hij
  have hp : (2:ℕ)^(j+1) ∣ 2^i := pow_dvd_pow 2 hij
  have hd : (2:ℕ)^j*2 ∣ 2^j*b := by
    rw [← pow_succ, ← h]
    exact hp.trans (dvd_mul_right _ _)
  have htwo : 2∣b := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hd
  have hodd := Nat.odd_iff.mp hb
  have heven := Nat.mod_eq_zero_of_dvd htwo
  omega

private theorem power_two_unique {i j a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : 2^i*a=2^j*b) : i=j :=
  le_antisymm (exponent_le_of_mul_eq hb h) (exponent_le_of_mul_eq ha h.symm)

private theorem odd_part (p : ℕ) {u : ℕ} (hu : Odd u) : Odd (3^p*u) :=
  ((by decide : Odd (3:ℕ)).pow).mul hu

private theorem upper_factored {q h u p : ℕ} (hq : 9*q=1+2^h*u) (hp : p≤ h) :
    shortcutStep^[p] (81*q-10)+1=2^(h-p)*(9*3^p*u) := by
  rw [upper_iterate hq hp]
  ac_rfl

private theorem lower_factored {q h u p : ℕ} (hq : 9*q=1+2^h*u) (hp : p≤ h) :
    shortcutStep^[p] (9*q-2)+1=2^(h-p)*(3^p*u) := by
  rw [lower_iterate hq hp]
  ac_rfl

theorem upper_odd {q h u p : ℕ} (hq : 9*q=1+2^h*u) (hp : p< h) :
    Odd (shortcutStep^[p] (81*q-10)) := by
  have hf := upper_factored hq hp.le
  rw [show h-p=(h-p-1)+1 by omega, pow_succ', Nat.mul_assoc] at hf
  rw [Nat.odd_iff]
  omega

theorem lower_odd {q h u p : ℕ} (hq : 9*q=1+2^h*u) (hp : p< h) :
    Odd (shortcutStep^[p] (9*q-2)) := by
  have hf := lower_factored hq hp.le
  rw [show h-p=(h-p-1)+1 by omega, pow_succ', Nat.mul_assoc] at hf
  rw [Nat.odd_iff]
  omega

theorem no_upper_repeat {q h u p r : ℕ} (hq : 9*q=1+2^h*u) (hu : Odd u)
    (hp : p≤ h) (hr : r≤ h)
    (he : shortcutStep^[p] (81*q-10)=shortcutStep^[r] (81*q-10)) : p=r := by
  have he' := congrArg (·+1) he
  rw [upper_factored hq hp, upper_factored hq hr] at he'
  have odd (n : ℕ) : Odd (9*3^n*u) := by
    rw [Nat.mul_assoc]
    exact (by decide : Odd (9:ℕ)).mul (odd_part n hu)
  have hex := power_two_unique (odd p) (odd r) he'
  omega

theorem no_lower_repeat {q h u p r : ℕ} (hq : 9*q=1+2^h*u) (hu : Odd u)
    (hp : p≤ h) (hr : r≤ h)
    (he : shortcutStep^[p] (9*q-2)=shortcutStep^[r] (9*q-2)) : p=r := by
  have he' := congrArg (·+1) he
  rw [lower_factored hq hp, lower_factored hq hr] at he'
  have hex := power_two_unique (odd_part p hu) (odd_part r hu) he'
  omega

theorem cross_ne {q h u p r : ℕ} (hq : 9*q=1+2^h*u) (hu : Odd u)
    (hp : p≤ h) (hr : r≤ h) :
    shortcutStep^[p] (81*q-10) ≠ shortcutStep^[r] (9*q-2) := by
  intro he
  have he' := congrArg (·+1) he
  rw [upper_factored hq hp, lower_factored hq hr] at he'
  have odd : Odd (9*3^p*u) := by
    rw [Nat.mul_assoc]
    exact (by decide : Odd (9:ℕ)).mul (odd_part p hu)
  have hex := power_two_unique odd (odd_part r hu) he'
  have hpr : p=r := by omega
  subst r
  have hc := Nat.eq_of_mul_eq_mul_left (by positivity) he'
  have hmul : 9*(3^p*u) = 1*(3^p*u) := by simpa only [Nat.mul_assoc, one_mul] using hc
  have hu0 := hu.pos
  exact (by decide : (9:ℕ)≠1) (Nat.eq_of_mul_eq_mul_right (by positivity) hmul)

theorem upper_gt_small {q h u p : ℕ} (hq : 9*q=1+2^h*u) (hp : p≤ h) :
    2*q+2 < shortcutStep^[p] (81*q-10) := by
  have hpow : (2:ℕ)^p≤3^p := Nat.pow_le_pow_left (by decide) p
  have hdecomp : (2:ℕ)^h=2^p*2^(h-p) := by rw [← pow_add, Nat.add_sub_of_le hp]
  have hmono : (81*q-10)+1 ≤ shortcutStep^[p] (81*q-10)+1 := by
    rw [upper_start hq, upper_iterate hq hp]
    calc
      9*2^h*u = 9*2^p*2^(h-p)*u := by rw [hdecomp]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
  have hq0 := q_positive hq
  omega

theorem lower_gt_small {q h u p : ℕ} (hq : 9*q=1+2^h*u) (hp : p≤ h) :
    2*q+2 < shortcutStep^[p] (9*q-2) := by
  have hpow : (2:ℕ)^p≤3^p := Nat.pow_le_pow_left (by decide) p
  have hdecomp : (2:ℕ)^h=2^p*2^(h-p) := by rw [← pow_add, Nat.add_sub_of_le hp]
  have hmono : (9*q-2)+1 ≤ shortcutStep^[p] (9*q-2)+1 := by
    rw [lower_start hq, lower_iterate hq hp, hdecomp]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
  have hq0 := q_positive hq
  omega


end CollatzConjecture.MinusTenArms

namespace CollatzConjecture.MinusTenSmallOrbit

open Function

private theorem pow_two_split (k h : ℕ) (hk : k ≤ h) :
    (2 : ℕ)^h = 2^k * 2^(h-k) := by
  rw [← pow_add, Nat.add_sub_of_le hk]

/-- The precursor of an upper halving run of length at least three is one modulo eight. -/
theorem q_mod_eight {q h u : ℕ} (hu : 0 < u) (hrow : 9*q-1 = 2^h*u) (hh : 3 ≤ h) :
    q % 8 = 1 := by
  have hpos : 0 < 2^h*u := by positivity
  have hq : 0 < q := by omega
  rw [pow_two_split 3 h hh, mul_assoc] at hrow
  norm_num at hrow
  omega

private theorem row_of_mod_eight {q : ℕ} (hq : q % 8 = 1) : q = 1 + 8*(q/8) := by
  rw [← hq, Nat.mod_add_div]

/-- The first three iterates on the entire residue class `1 mod 8`. -/
theorem first_three_on_residue (t : ℕ) :
    shortcutStep^[1] (1+8*t) = 2+12*t ∧
    shortcutStep^[2] (1+8*t) = 1+6*t ∧
    shortcutStep^[3] (1+8*t) = 2+9*t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1+8*t = 1+2^1*(4*t) by ring, shortcutIterate_add_pow,
      show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide]
    ring
  · rw [show 1+8*t = 1+2^2*(2*t) by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    ring
  · rw [show 1+8*t = 1+2^3*t by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide]

/-- The lower shortcut orbit arrives one above the quotient of the upper halving run. -/
theorem q_third {q h u : ℕ} (hu : 0 < u) (hrow : 9*q-1 = 2^h*u) (hh : 3 ≤ h) :
    shortcutStep^[3] q = 2^(h-3)*u + 1 := by
  have hq := row_of_mod_eight (q_mod_eight hu hrow hh)
  have hthird := (first_three_on_residue (q/8)).2.2
  rw [← hq] at hthird
  rw [pow_two_split 3 h hh, mul_assoc, hq] at hrow
  norm_num at hrow
  omega

/-- An initial dyadic displacement from 1 follows the reference two-cycle for
at least the stated clock. Each full pair contracts the displacement by 3/4. -/
theorem iterate_one_le (n H u : ℕ) (hn : n ≤ H) :
    2 * shortcutStep^[n] (1+2^H*u) ≤ 4 + 3*(2^H*u) := by
  induction n using Nat.strong_induction_on generalizing H u with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      simp only [iterate_zero_apply]
      omega
    by_cases ho : n = 1
    · subst n
      have hgap : (2 : ℕ)^H*u = 2^1*(2^(H-1)*u) := by
        rw [pow_two_split 1 H hn, mul_assoc]
      have hone : shortcutStep^[1] (1+2^H*u) = 2+3*(2^(H-1)*u) := by
        rw [hgap, shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide,
          show shortcutSlope 1 1 = 3 by decide]
      rw [hone, hgap]
      norm_num
      omega
    · have hsmall : n-2 ≤ H-2 := by omega
      have hb := ih (n-2) (by omega) (H-2) (3*u) hsmall
      have hgap : (2 : ℕ)^H*u = 2^2*(2^(H-2)*u) := by
        rw [pow_two_split 2 H (by omega), mul_assoc]
      have htwo : shortcutStep^[2] (1+2^H*u) = 1+2^(H-2)*(3*u) := by
        rw [hgap, shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
          show shortcutSlope 2 1 = 3 by decide]
        ring
      have hiter : shortcutStep^[n] (1+2^H*u) =
          shortcutStep^[n-2] (1+2^(H-2)*(3*u)) := by
        conv_lhs => rw [show n=n-2+2 by omega]
        rw [iterate_add_apply, htwo]
      rw [hiter, hgap]
      calc
        _ ≤ 4+3*(2^(H-2)*(3*u)) := hb
        _ ≤ _ := by
          rw [show (2 : ℕ)^(H-2)*(3*u) = 3*(2^(H-2)*u) by ring]
          norm_num
          omega

/-- A lower precursor remains below `2*q+2` through the dyadic clock. -/
theorem q_iterate_bound_of_le {q h u i : ℕ} (hu : 0 < u) (hrow : 9*q-1 = 2^h*u)
    (hh : 3 ≤ h) (hi : i ≤ h) : shortcutStep^[i] q ≤ 2*q+2 := by
  by_cases hi3 : i < 3
  · have hq := row_of_mod_eight (q_mod_eight hu hrow hh)
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    obtain rfl | rfl | rfl := hcases
    · simp only [iterate_zero_apply]
      omega
    · have he := (first_three_on_residue (q/8)).1
      rw [← hq] at he
      omega
    · have he := (first_three_on_residue (q/8)).2.1
      rw [← hq] at he
      omega
  · have hthird := q_third hu hrow hh
    have hb := iterate_one_le (i-3) (h-3) u (by omega)
    have hiter : shortcutStep^[i] q = shortcutStep^[i-3] (1+2^(h-3)*u) := by
      conv_lhs => rw [show i=i-3+3 by omega]
      rw [iterate_add_apply, hthird, add_comm]
    rw [pow_two_split 3 h hh, mul_assoc] at hrow
    norm_num at hrow
    rw [hiter]
    omega

theorem q_iterate_bound {q h u N i : ℕ} (hu : 0 < u) (hrow : 9*q-1 = 2^h*u)
    (hH : N+3 < h) (hi : i ≤ N) : shortcutStep^[i] q ≤ 2*q+2 :=
  q_iterate_bound_of_le hu hrow (by omega) (by omega)


end CollatzConjecture.MinusTenSmallOrbit

namespace CollatzConjecture.MinusTenCharts

inductive Chart
  | odd
  | j52

structure Coordinates where
  k0 : ℕ
  kStride : ℕ
  b0 : ℕ
  bStride : ℕ
  q0 : ℕ
  qStride : ℕ
  aNumerator : ℕ
  aOffset : ℕ

def coords : Chart → Coordinates
  | .odd =>
    ⟨47709, 65536,
      2055384831109611128088066067, 2823366561775568012263292928,
      42332472512495017214728514, 58149737003040059690390169,
      150094635296999121, 19769⟩
  | .j52 =>
    ⟨2659413255518654849885, 18889465931478580854784,
      114570594170746988940990365066236683135645715,
      813780006114737060826476691366658485289746432,
      3686381937560606322048267674341853892999050,
      26183890704263137277674192438430182020124347,
      67585198634817523235520443624317923, 11687198772899626653851⟩

def k (chart : Chart) (t : ℕ) : ℕ := (coords chart).k0 + (coords chart).kStride*t
def v (chart : Chart) (t : ℕ) : ℕ := 935833603+1549681956*k chart t
def X (chart : Chart) (t : ℕ) : ℕ := 2^40*v chart t
def B (chart : Chart) (t : ℕ) : ℕ := (coords chart).b0 + (coords chart).bStride*t
def q (chart : Chart) (t : ℕ) : ℕ := (coords chart).q0 + (coords chart).qStride*t
def A (chart : Chart) (t : ℕ) : ℕ := 4*q chart t

theorem physical_B (chart : Chart) (t : ℕ) : 2048*X chart t = 81*B chart t+509 := by
  cases chart <;> simp only [X, v, k, B, coords] <;> ring

/-- Exact affine equation for the second chart arm with its physical division cleared. -/
theorem physical_A (chart : Chart) (t : ℕ) :
    (coords chart).kStride * A chart t =
      (coords chart).aNumerator*v chart t + (coords chart).aOffset := by
  cases chart <;> simp only [A, q, v, k, coords] <;> ring

theorem B_pos (chart : Chart) (t : ℕ) : 0 < B chart t := by
  have h : 0 < (coords chart).b0 := by cases chart <;> decide
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem q_pos (chart : Chart) (t : ℕ) : 0 < q chart t := by
  have h : 0 < (coords chart).q0 := by cases chart <;> decide
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

private theorem affine_mod_of_dvd {a d m t : ℕ} (hd : m ∣ d) :
    (a+d*t)%m = a%m := by
  obtain ⟨l, hl⟩ := hd
  rw [hl, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem B_mod_of_dvd (chart : Chart) (t : ℕ) {m : ℕ}
    (hm : m∣(coords chart).bStride) : B chart t%m=(coords chart).b0%m :=
  affine_mod_of_dvd hm

theorem B_admitted (chart : Chart) (t : ℕ) : B chart t%9=1 := by
  rw [B_mod_of_dvd chart t (by cases chart <;> decide)]
  cases chart <;> decide

theorem B_row_residue (chart : Chart) (t : ℕ) : B chart t % 288 = 19 := by
  rw [B_mod_of_dvd chart t (by cases chart <;> decide)]
  cases chart <;> decide

theorem B_residues (chart : Chart) (t : ℕ) :
    B chart t%4=3 ∧ B chart t%16=3 ∧ B chart t%8192=6163 ∧
    B chart t%262144=161811 ∧ B chart t%1099511627776=271484352531 ∧
    B chart t%4782969=4782934 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [B_mod_of_dvd chart t (by cases chart <;> decide)] <;>
    cases chart <;> decide

theorem q_mod81 (chart : Chart) (t : ℕ) : q chart t%81=32 := by
  rw [q, affine_mod_of_dvd (by cases chart <;> decide)]
  cases chart <;> decide

theorem qStride_odd (chart : Chart) : Odd (coords chart).qStride := by
  cases chart <;> decide

theorem B_lt_49q (chart : Chart) (t : ℕ) : B chart t < 49*q chart t := by
  have hbase : (coords chart).b0 < 49*(coords chart).q0 := by cases chart <;> decide
  have hstride : (coords chart).bStride ≤ 49*(coords chart).qStride := by
    cases chart <;> decide
  unfold B q
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le hbase (Nat.mul_le_mul_right t hstride)

theorem B_extended_weight (chart : Chart) (t : ℕ) :
    extendedTriplingWeight (B chart t) = B chart t := by
  obtain ⟨_, h16, h8192, _, h40, h3pow⟩ := B_residues chart t
  simp [extendedTriplingWeight, h16, h8192, h40, h3pow]

theorem B_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (chart : Chart) (t : ℕ) : W (B chart t) = B chart t := by
  obtain ⟨h4, _, _, h18, _, _⟩ := B_residues chart t
  have hext := B_extended_weight chart t
  exact Nat.le_antisymm
    (hW.2.2 _ hext (Or.inl (by rw [h4]; decide)) (by rw [h18]; decide))
    (by simpa only [hext] using hW.1 (B chart t))

end CollatzConjecture.MinusTenCharts

namespace CollatzConjecture.MinusTenForward

open Function

def missing (q : ℕ) : ℕ := 81*q-10

def paid (q : ℕ) : ℕ := 9*q-2

/-- Through the long odd prefix, the missing arm never becomes an admitted
comparison base or the upper endpoint of an admitted comparison. -/
theorem avoids_admitted_endpoints {q h u i c : ℕ}
    (hq : 9*q=1+2^h*u) (hi : i ≤ h) (hc : c%9=1) :
    shortcutStep^[i] (missing q) ≠ c ∧ shortcutStep^[i] (missing q) ≠ 9*c-1 := by
  have hu := MinusTenArms.upper_iterate hq hi
  change shortcutStep^[i] (missing q)+1=9*3^i*2^(h-i)*u at hu
  let v := 3^i*2^(h-i)*u
  have he : shortcutStep^[i] (missing q)+1=9*v := by
    simpa only [v, Nat.mul_assoc] using hu
  constructor
  · intro hit
    rw [hit] at he
    omega
  · intro hit
    rw [hit] at he
    have cv : c=v := by omega
    cases i with
    | zero =>
      have hv : v=2^h*u := by simp [v]
      omega
    | succ i =>
      have hv : 3 ∣ v := by
        use 3^i*2^(h-(i+1))*u
        dsimp [v]
        rw [pow_succ]
        ring
      obtain ⟨a,ha⟩ := hv
      omega

/-- The original interval is affordable only strictly below its budget. -/
theorem avoids_interval_vertices {B q h u i y : ℕ} (hq : 9*q=1+2^h*u)
    (hi : i ≤ h) (hB : B<49*q) (hy : 38*y< B) :
    shortcutStep^[i] (missing q) ≠ y := by
  have hbig := MinusTenArms.upper_gt_small hq hi
  change 2*q+2 < shortcutStep^[i] (missing q) at hbig
  omega

/-- The missing arm is disjoint from the finite forward walk starting at q. -/
theorem disjoint_q_trace {q h u N p r : ℕ} (hrow : 9*q-1=2^h*u) (hu : 0< u)
    (hH : N+3< h) (hp : p≤ N) (hr : r≤ N) :
    shortcutStep^[p] (missing q) ≠ shortcutStep^[r] q := by
  have hprod : 0<2^h*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hq : 9*q=1+2^h*u := by omega
  have hbig := MinusTenArms.upper_gt_small hq (show p≤ h by omega)
  have hsmall := MinusTenSmallOrbit.q_iterate_bound hu hrow hH hr
  change 2*q+2 < shortcutStep^[p] (missing q) at hbig
  exact ne_of_gt (hsmall.trans_lt hbig)

/-- The finite forward walks and the literal paid interval and comparison
vertices that they avoid. The two clocks in each comparison are independent. -/
def ForwardExclusion (B q h u N : ℕ) : Prop :=
  (∀ i≤ N,
    shortcutStep^[i] (missing q)+1=9*3^i*2^(h-i)*u ∧
    shortcutStep^[i] (paid q)+1=3^i*2^(h-i)*u ∧ shortcutStep^[i] q≤2*q+2) ∧
  (∀ i≤ N, ∀ j≤ N,
    shortcutStep^[i] (missing q) ≠ shortcutStep^[j] (paid q) ∧
    shortcutStep^[i] (missing q) ≠ shortcutStep^[j] q ∧
    (shortcutStep^[i] (missing q)=shortcutStep^[j] (missing q) → i=j) ∧
    (shortcutStep^[i] (paid q)=shortcutStep^[j] (paid q) → i=j)) ∧
  (∀ i≤ N,
    (∀ y, 0< y → 38*y< B → shortcutStep^[i] (missing q) ≠ y) ∧
    (∀ c, 0< c → c%9=1 →
      shortcutStep^[i] (missing q) ≠ c ∧ shortcutStep^[i] (missing q) ≠ 9*c-1))

theorem forward_exclusion {B q h u N : ℕ} (hrow : 9*q-1=2^h*u) (hu : Odd u)
    (hH : N+3< h) (hB : B<49*q) : ForwardExclusion B q h u N := by
  have hprod : 0<2^h*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu.pos
  have hq : 9*q=1+2^h*u := by omega
  constructor
  · intro i hi
    have hi' : i≤ h := by omega
    exact ⟨MinusTenArms.upper_iterate hq hi',MinusTenArms.lower_iterate hq hi',
      MinusTenSmallOrbit.q_iterate_bound hu.pos hrow hH hi⟩
  · constructor
    · intro i hi j hj
      have hi' : i≤ h := by omega
      have hj' : j≤ h := by omega
      exact ⟨MinusTenArms.cross_ne hq hu hi' hj',disjoint_q_trace hrow hu.pos hH hi hj,
        MinusTenArms.no_upper_repeat hq hu hi' hj',MinusTenArms.no_lower_repeat hq hu hi' hj'⟩
    · intro i hi
      have hi' : i≤ h := by omega
      exact ⟨fun y _ => avoids_interval_vertices hq hi' hB,
        fun c _ => avoids_admitted_endpoints hq hi'⟩

theorem unbounded_exclusion {q₀ stride B₀ budgetStride : ℕ} (hD : Odd stride)
    (hB : ∀ t, B₀+budgetStride*t<49*(q₀+stride*t)) (N R : ℕ) :
    ∃ t> R, ∃ h u, N+3< h ∧ Odd u ∧ (3^h*u)%4=1 ∧
      9*(q₀+stride*t)-1=2^h*u ∧
        ForwardExclusion (B₀+budgetStride*t) (q₀+stride*t) h u N := by
  obtain ⟨t,ht,h,u,hh,hu,hrow,hphase⟩ := MinusTenCRT.exponent_refinement (q₀:=q₀) hD N R
  exact ⟨t,ht,h,u,hh,hu,hphase,hrow,forward_exclusion hrow hu hh (hB t)⟩


end CollatzConjecture.MinusTenForward

namespace CollatzConjecture.MinusTenForward

open MinusTenCharts (Chart coords q B A)

theorem physical_unbounded_exclusion (chart : Chart) (N R : ℕ) :
    ∃ t> R, ∃ h u, N+3< h ∧ Odd u ∧ (3^h*u)%4=1 ∧
      A chart t=4*q chart t ∧ 9*(q chart t)-1=2^h*u ∧
      shortcutStep^[3] (q chart t)=2^(h-3)*u+1 ∧
      ∀ W : ℕ → ℕ, TriplingRaisedWeightCompatible W →
        W (B chart t)=B chart t ∧ ForwardExclusion (W (B chart t)) (q chart t) h u N := by
  obtain ⟨t,ht,h,u,hh,hu,hphase,hrow,hexclusion⟩ :=
    unbounded_exclusion (q₀:=(coords chart).q0) (B₀:=(coords chart).b0)
      (budgetStride:=(coords chart).bStride) (MinusTenCharts.qStride_odd chart)
      (fun t => MinusTenCharts.B_lt_49q chart t) N R
  have h₃ := MinusTenSmallOrbit.q_third hu.pos hrow (by omega)
  refine ⟨t,ht,h,u,hh,hu,hphase,rfl,hrow,h₃,?_⟩
  intro W hW
  have hweight := MinusTenCharts.B_weight hW chart t
  exact ⟨hweight,hweight.symm ▸ hexclusion⟩


end CollatzConjecture.MinusTenForward

#print axioms CollatzConjecture.MinusTenCharts.physical_A
#print axioms CollatzConjecture.MinusTenCharts.B_weight
#print axioms CollatzConjecture.MinusTenForward.physical_unbounded_exclusion
