import Collatz.Community.Ledger.ThreeGradeLadder
import Collatz.Community.Ledger.TriplingMinusEightReceiver

/-! # Two-hop lower-arm certificate for the −8 family, `q ≥ 110`

For `B ≡ 10 (mod 16)` and `B ≡ −8 (mod 3^98)`:

* hop 1 (crossed): the lower arm `B` merges at `T^4 B` with the upper arm `9B'−1` of
  `B' = parent1 B = (2^99·B − D1)/3^63 ≈ 0.554·B` (word from `9B'−1`: 103 steps, 62 odd);
* hop 2 (straight): the lower arm `B'` merges at `T^4 B'` with the lower arm of
  `B'' = parent2 B = (2^154·B − D2)/3^98 ≈ 0.399·B` (word from `B''`: 59 steps, 36 odd).

The two hops reach different arms of `B'` (hop 1 the upper arm `9B'−1`, hop 2 starts from the
lower arm `B'`), so the computation certifies exactly the pair of arm equivalences in `two_hop`;
joining them needs the tripling agreement at `B'` (`lower_arm_below`, landed vocabulary).
`B'` is on row 10 mod 144 and on the ray `17005978 + 8503056·t` for every member; `B''` is on
row 10 mod 144 at `3^100` and on the same ray at `3^110`. Hence the whole −8 family
`B ≡ −8 (mod 3^q)`, `q ≥ 110` (in particular `q = 110..160`), is served by this one template.
Part m-f3191c395625. -/

namespace CollatzConjecture.MinusEightTwoHopLowerArm
open ThreeGradeLadder

/-- Least natural in the class `B ≡ 10 (mod 16)`, `B ≡ −8 (mod 3^98)`. -/
def b0 : ℕ := 114528337940446962452546917725693616156023893770
/-- `B'` at the base point. -/
def b1 : ℕ := 63422518175092707572274217648372564718184824698
/-- `B''` at the base point. -/
def b2 : ℕ := 45671926166590716193865151022383844364247891834
def D1 : ℕ := 148300608238819306708730446499714
def D2 : ℕ := 7490710937343583619545182883531936904996609315254

/-- Intermediate parent `B' = b1 + 2^103·3^35·⌊B/(16·3^98)⌋`. -/
def parent1 (B : ℕ) : ℕ := b1 + 2^103 * 3^35 * (B / (16 * 3^98))
/-- Final parent `B'' = b2 + 2^158·⌊B/(16·3^98)⌋`. -/
def parent2 (B : ℕ) : ℕ := b2 + 2^158 * (B / (16 * 3^98))

theorem base_runs1 :
    shortcutStep^[4] b0 = shortcutStep^[103] (9*b1 - 1) ∧ oddc 4 b0 = 1 ∧
      oddc 103 (9*b1 - 1) = 62 := by
  decide +kernel

theorem base_runs2 :
    shortcutStep^[4] b1 = shortcutStep^[59] b2 ∧ oddc 4 b1 = 1 ∧ oddc 59 b2 = 36 := by
  decide +kernel

theorem b0_facts : b0 % 16 = 10 ∧ 3^98 ∣ b0 + 8 ∧ b0 < 16 * 3^98 ∧ 1 ≤ 9*b1 ∧
    3^63 * b1 + D1 = 2^99 * b0 ∧ 3^98 * b2 + D2 = 2^154 * b0 ∧
    5*b1 < 3*b0 ∧ 2*b2 < b0 := by
  refine ⟨by decide +kernel, Nat.dvd_of_mod_eq_zero (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Hop 1, affine form. -/
theorem hop1_affine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (b0 + 2^4*3^98*m) ↔ P (9*(b1 + 2^103*3^35*m) - 1) := by
  obtain ⟨r1, r2, r3⟩ := base_runs1
  have h1 := affine_run hp 4 b0 (3^98*m)
  have h2 := affine_run hp 103 (9*b1 - 1) (3^37*m)
  rw [r2, r1] at h1
  rw [r3] at h2
  have e1 : b0 + 2^4*3^98*m = b0 + 2^4*(3^98*m) := by ring
  have e2 : 9*(b1 + 2^103*3^35*m) - 1 = 9*b1 - 1 + 2^103*(3^37*m) := by
    have h1 : 1 ≤ 9*b1 := b0_facts.2.2.2.1
    have h2 : 9*(b1 + 2^103*3^35*m) = 9*b1 + 2^103*(3^37*m) := by ring
    rw [h2]
    generalize 2^103*(3^37*m) = Y
    generalize 9*b1 = Z at h1 ⊢
    omega
  have e3 : 3^1*(3^98*m) = 3^62*(3^37*m) := by ring
  rw [e1, e2, h1, h2, e3]

/-- Hop 2, affine form. -/
theorem hop2_affine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (b1 + 2^103*3^35*m) ↔ P (b2 + 2^158*m) := by
  obtain ⟨r1, r2, r3⟩ := base_runs2
  have h1 := affine_run hp 4 b1 (2^99*3^35*m)
  have h2 := affine_run hp 59 b2 (2^99*m)
  rw [r2, r1] at h1
  rw [r3] at h2
  have e1 : b1 + 2^103*3^35*m = b1 + 2^4*(2^99*3^35*m) := by ring
  have e2 : b2 + 2^158*m = b2 + 2^59*(2^99*m) := by ring
  have e3 : 3^1*(2^99*3^35*m) = 3^36*(2^99*m) := by ring
  rw [e1, e2, h1, h2, e3]

theorem class_decomp (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^98 ∣ B + 8) :
    B = b0 + 2^4*3^98*(B / (16 * 3^98)) := by
  obtain ⟨f16, f3, flt, -, -, -⟩ := b0_facts
  have m16 : B ≡ b0 [MOD 16] := by
    unfold Nat.ModEq; rw [h16, f16]
  have m3 : B ≡ b0 [MOD 3^98] := by
    have a : B + 8 ≡ b0 + 8 [MOD 3^98] :=
      (Nat.modEq_zero_iff_dvd.mpr h3).trans (Nat.modEq_zero_iff_dvd.mpr f3).symm
    exact Nat.ModEq.add_right_cancel' 8 a
  have cop : Nat.Coprime 16 (3^98) := by
    exact Nat.Coprime.pow_right _ (by decide)
  have m := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨m16, m3⟩
  have hb : B % (16 * 3^98) = b0 := by
    unfold Nat.ModEq at m; rw [m]; exact Nat.mod_eq_of_lt flt
  have := Nat.mod_add_div B (16 * 3^98)
  rw [hb] at this
  have e : (2:ℕ)^4*3^98 = 16*3^98 := by norm_num
  rw [e]; exact this.symm

/-- **Hop 1 (crossed).** `P B ↔ P (9·B' − 1)`. -/
theorem hop1 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3^98 ∣ B + 8) :
    P B ↔ P (9 * parent1 B - 1) := by
  have hB := class_decomp B h16 h3
  conv_lhs => rw [hB]
  exact hop1_affine hp _

/-- **Hop 2 (straight), on the class `B'` lands in.** `P B' ↔ P B''`. -/
theorem hop2 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ) :
    P (parent1 B) ↔ P (parent2 B) :=
  hop2_affine hp _

/-- **Two-hop certificate** (what the computation certifies): for every shortcut-invariant `P`
and every `B ≡ 10 (mod 16)` with `3^98 ∣ B + 8`, the lower arm `B` agrees with the upper arm
of `B'`, and the lower arm of `B'` agrees with the lower arm of `B''`. -/
theorem two_hop {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3^98 ∣ B + 8) :
    (P B ↔ P (9 * parent1 B - 1)) ∧ (P (parent1 B) ↔ P (parent2 B)) :=
  ⟨hop1 hp B h16 h3, hop2 hp B⟩

/-- Both parents are affine in `B` and smaller: `5 B' < 3 B`, `2 B'' < B`. -/
theorem parents_affine (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^98 ∣ B + 8) :
    3^63 * parent1 B + D1 = 2^99 * B ∧ 3^98 * parent2 B + D2 = 2^154 * B ∧
      5 * parent1 B < 3 * B ∧ 2 * parent2 B < B := by
  have hB := class_decomp B h16 h3
  obtain ⟨-, -, -, -, f5, f6, f7, f8⟩ := b0_facts
  unfold parent1 parent2
  set m := B / (16 * 3^98)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB]
    have : 3^63 * (b1 + 2^103*3^35*m) + D1 = (3^63*b1 + D1) + 2^99*(2^4*3^98*m) := by ring
    rw [this, f5]; ring
  · rw [hB]
    have : 3^98 * (b2 + 2^158*m) + D2 = (3^98*b2 + D2) + 2^154*(2^4*3^98*m) := by ring
    rw [this, f6]; ring
  · have k : 5*(2^103*3^35) ≤ 3*(2^4*3^98) := by norm_num
    have k2 : 5*(2^103*3^35*m) ≤ 3*(2^4*3^98*m) := by
      calc 5*(2^103*3^35*m) = (5*(2^103*3^35))*m := by ring
        _ ≤ (3*(2^4*3^98))*m := Nat.mul_le_mul_right m k
        _ = _ := by ring
    rw [hB, mul_add, mul_add]
    clear h3 f5 f6 k
    generalize 2^103*3^35*m = Y at k2 ⊢
    generalize 2^4*3^98*m = Z at k2 ⊢
    omega
  · have k : 2*2^158 ≤ 2^4*3^98 := by norm_num
    have k2 : 2*(2^158*m) ≤ 2^4*3^98*m := by
      calc 2*(2^158*m) = (2*2^158)*m := by ring
        _ ≤ _ := Nat.mul_le_mul_right m k
    rw [hB, mul_add]
    clear h3 f5 f6 k
    generalize 2^158*m = Y at k2 ⊢
    generalize 2^4*3^98*m = Z at k2 ⊢
    omega

/-- R4 shape: `B = 2^(H+4)·v − 6` with `B ≡ −8 (mod 3^q)`, `q ≥ 98`. -/
theorem two_hop_R4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (q H v : ℕ) (hq : 98 ≤ q) (hv : 0 < v) (h3 : 3^q ∣ 2^(H+4)*v - 6 + 8) :
    (P (2^(H+4)*v - 6) ↔ P (9 * parent1 (2^(H+4)*v - 6) - 1)) ∧
      (P (parent1 (2^(H+4)*v - 6)) ↔ P (parent2 (2^(H+4)*v - 6))) := by
  apply two_hop hp
  · have d : 16 ∣ 2^(H+4)*v := by
      have : (2:ℕ)^(H+4) = 2^H*16 := by rw [pow_add]; norm_num
      rw [this]; exact ⟨2^H*v, by ring⟩
    have pos : 0 < 2^(H+4)*v := by positivity
    obtain ⟨w, hw⟩ := d
    rw [hw] at pos ⊢
    omega
  · exact (Nat.pow_dvd_pow 3 hq).trans h3

/-! ## Rows and rays of the two parents -/

theorem b0_eight : b0 + 8 = 2 * 3^98 := by decide +kernel

theorem plus_eight (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^98 ∣ B + 8) :
    B + 8 = 3^98 * (2 + 16 * (B / (16 * 3^98))) := by
  have hB := class_decomp B h16 h3
  set m := B / (16 * 3^98)
  have e : 3^98 * (2 + 16 * m) = (b0 + 8) + 2^4*3^98*m := by rw [b0_eight]; ring
  rw [e]
  clear h3
  generalize 2^4*3^98*m = X at hB
  omega

theorem cofactor_mod (B k : ℕ) (h16 : B % 16 = 10) (h3 : 3^(98+k) ∣ B + 8) :
    3^k ∣ 2 + 16 * (B / (16 * 3^98)) := by
  have h98 : 3^98 ∣ B + 8 := (Nat.pow_dvd_pow 3 (by omega)).trans h3
  rw [plus_eight B h16 h98, pow_add] at h3
  exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h3

/-- The intermediate parent is always on row `10 (mod 144)`. -/
theorem parent1_row (B : ℕ) : parent1 B % 144 = 10 := by
  unfold parent1
  generalize B / (16 * 3^98) = m
  have e : b1 + 2^103 * 3^35 * m = b1 + 144 * (2^99 * 3^33 * m) := by ring
  have r : b1 % 144 = 10 := by decide +kernel
  rw [e, Nat.add_mul_mod_self_left]
  exact r

/-- The intermediate parent is always on the ray `17005978 + 8503056·t` (`8503056 = 2^4·3^12`),
ray `(1990639, 995328, 17005978, 8503056)`. -/
theorem parent1_ray (B : ℕ) : ∃ t, parent1 B = 17005978 + 8503056 * t := by
  unfold parent1
  generalize B / (16 * 3^98) = m
  refine ⟨7458791071715005472417706957166054735870 + 2^99 * 3^23 * m, ?_⟩
  have e : b1 = 17005978 + 8503056 * 7458791071715005472417706957166054735870 := by
    decide +kernel
  rw [e]; ring

/-- At `3^100` the final parent is a base of row `10 (mod 144)`. -/
theorem parent2_row (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^100 ∣ B + 8) :
    parent2 B % 144 = 10 := by
  have c := cofactor_mod B 2 h16 h3
  clear h3
  rw [show (3:ℕ)^2 = 9 by norm_num] at c
  unfold parent2
  generalize B / (16 * 3^98) = m at c ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = 1 + 9*k := ⟨m / 9, by omega⟩
  have e : b2 + 2^158 * (1 + 9*k) = (b2 + 2^158) + 144 * (2^154 * k) := by ring
  have r : (b2 + 2^158) % 144 = 10 := by decide +kernel
  rw [e, Nat.add_mul_mod_self_left]
  exact r

/-- At `3^110` the final parent lies on the ray `(1990639, 995328, 17005978, 8503056)`. -/
theorem parent2_ray (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^110 ∣ B + 8) :
    ∃ t, parent2 B = 17005978 + 8503056 * t := by
  have c := cofactor_mod B 12 h16 h3
  clear h3
  rw [show (3:ℕ)^12 = 531441 by norm_num] at c
  unfold parent2
  generalize B / (16 * 3^98) = m at c ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = 66430 + 531441*k := ⟨m / 531441, by omega⟩
  refine ⟨2854495385411919762116571938898990272765493246 + 2^154 * k, ?_⟩
  have e1 : b2 + 2^158 * (66430 + 531441*k) = (b2 + 66430 * 2^158) + 8503056 * (2^154 * k) := by
    ring
  have e2 : b2 + 66430 * 2^158 = 17005978 + 8503056 *
      2854495385411919762116571938898990272765493246 := by
    decide +kernel
  rw [e1, e2]; ring

/-- Landed vocabulary: with `TriplingAgreementBelowWith V P b` and the intermediate parent `B'`
cheaper than `b`, the lower arm `B` agrees with the lower arm of the final parent `B''`. The
tripling agreement at `B'` is the link between the two hops. -/
theorem lower_arm_below {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (below : TriplingAgreementBelowWith V P b) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3^98 ∣ B + 8) (budget : V (parent1 B) < V b) :
    P B ↔ P (parent2 B) := by
  have row := parent1_row B
  have pos : 0 < parent1 B := by clear h3; omega
  have r9 : parent1 B % 9 = 1 := by clear h3; omega
  exact ((hop1 hp B h16 h3).trans (below (parent1 B) pos r9 budget).symm).trans (hop2 hp B)

/-- Closed forms: `B' + 134 = 2^99·(B+8)/3^63` and `B'' + 134 = 2^154·(B+8)/3^98`
(so `9B'−1 = 9·2^99·(B+8)/3^63 − 1207`). -/
theorem constants_closed : b1 + 134 = 2 * 3^35 * 2^99 ∧ b2 + 134 = 2 * 2^154 := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem parent2_closed (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^98 ∣ B + 8) :
    parent2 B + 134 = 2^154 * ((B + 8) / 3^98) := by
  have hb := constants_closed.2
  rw [plus_eight B h16 h3, Nat.mul_div_cancel_left _ (by positivity)]
  clear h3
  unfold parent2
  generalize B / (16 * 3^98) = m
  rw [show b2 + 2^158*m + 134 = (b2 + 134) + 2^158*m by ring, hb]
  ring

theorem parent1_closed (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^98 ∣ B + 8) :
    parent1 B + 134 = 2^99 * 3^35 * ((B + 8) / 3^98) := by
  have hb := constants_closed.1
  rw [plus_eight B h16 h3, Nat.mul_div_cancel_left _ (by positivity)]
  clear h3
  unfold parent1
  generalize B / (16 * 3^98) = m
  rw [show b1 + 2^103*3^35*m + 134 = (b1 + 134) + 2^103*3^35*m by ring, hb]
  ring

/-- Top statement for the −8 family at `q ≥ 110`: both arm equivalences, `B'` on row 10 mod 144,
`B''` on row 10 mod 144 and on the ray `17005978 + 8503056·t`, and `2B'' < B`. -/
theorem family_q110 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3^110 ∣ B + 8) :
    (P B ↔ P (9 * parent1 B - 1)) ∧ (P (parent1 B) ↔ P (parent2 B)) ∧
      parent1 B % 144 = 10 ∧ parent2 B % 144 = 10 ∧
      (∃ t, parent2 B = 17005978 + 8503056 * t) ∧ 2 * parent2 B < B := by
  have h98 : 3^98 ∣ B + 8 := (Nat.pow_dvd_pow 3 (by norm_num)).trans h3
  have h100 : 3^100 ∣ B + 8 := (Nat.pow_dvd_pow 3 (by norm_num)).trans h3
  exact ⟨hop1 hp B h16 h98, hop2 hp B, parent1_row B, parent2_row B h16 h100,
    parent2_ray B h16 h3, (parents_affine B h16 h98).2.2.2⟩

end CollatzConjecture.MinusEightTwoHopLowerArm
