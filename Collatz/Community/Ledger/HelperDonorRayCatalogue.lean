import Collatz.Community.Ledger.Row314JointCheapData00
import Collatz.Community.Ledger.ThreeLowPairRank
import Collatz.Community.Ledger.NormalizedFormCriterion
import Collatz.Community.Ledger.RaySharedCut
import Collatz.Community.Ledger.Row314CompFiveLocate

/-!
# HelperDonorRayCatalogue

Class-2 v21 helper arithmetic, depth-12 donor contacts, ray-40 price exclusion, the shared-cut catalogue and the component-five index avoidance (bundled landing).
Sections: Class2V21HelperArithmetic, Depth12DonorContacts, RayFortyPriceExclusion, RaySharedCutCatalogue, Row314CompFiveIndexAvoid.
Each section keeps its own namespace `CollatzConjecture.<Section>`.
-/

/-! ## Part Class2V21HelperArithmetic -/
/-!
# Class2 `v = 21 mod 27`, `A = -20` helper arithmetic, uniformly in `w`

Spec: part lean-59a8393d955f, note n-11d1f98499 (source n-782ab3c6f9).

`C w = 33·2^1132·(1+81·(863022+4782969·(21+27w))) − 361024718` and
`e w = (2^31·C w + 16542799076177746)/3^20`. For every `w`, with the
shortcut map `T`:

1. `contact_lower`: `T^[74] (e w) = T^[43] (C w)`;
2. `contact_upper`: `T^[124] (9 e w − 1) = T^[93] (9 C w − 1)`;
3. `e_mod_2304`: `e w % 2304 = 2098`; 4. `e_mod_9`: `e w % 9 = 1`;
5. `e_pos`, `e_lt_C`: `0 < e w < C w`;
6. `e_gate`: `e w = 5211442 + 4718592·t w`, where `t` has slope `11·2^1144`;
   that is, `e w` is the value of the form of `book729_76[0]` at `t w`
   (`gate76_form`).

The `b2187_674[6]` membership and the Paid semantics are not formalized here.
-/

namespace CollatzConjecture.Class2V21HelperArithmetic

open ThreeHeightSixGateCertificates (Form value)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- Affine iterate data: `T^[k] (a + 2^k w) = (aff k a).1 + (aff k a).2 * w`. -/
def aff : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a, 1)
  | k+1, a =>
    if a % 2 = 0 then aff k (a/2)
    else ((aff k ((3*a+1)/2)).1, 3*(aff k ((3*a+1)/2)).2)

theorem step_aff (k a w : ℕ) :
    shortcutStep (a + 2^(k+1)*w) =
      if a % 2 = 0 then a/2 + 2^k*w else (3*a+1)/2 + 2^k*(3*w) := by
  have e1 : 2^(k+1)*w = 2*(2^k*w) := by ring
  have e2 : 2^k*(3*w) = 3*(2^k*w) := by ring
  rw [e1, e2]
  generalize 2^k*w = s
  delta shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem iter_aff (k : ℕ) : ∀ a w : ℕ,
    shortcutStep^[k] (a + 2^k*w) = (aff k a).1 + (aff k a).2 * w := by
  induction k with
  | zero => intro a w; simp [aff]
  | succ k ih =>
    intro a w
    rw [Function.iterate_succ_apply, step_aff]
    by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte]; rw [ih]; simp [aff, ha]
    · simp only [ha, ↓reduceIte]; rw [ih]; simp [aff, ha]; ring

/-- The buyer-side value. -/
def C (w : ℕ) : ℕ := 33*2^1132*(1+81*(863022+4782969*(21+27*w))) - 361024718
/-- The helper. -/
def e (w : ℕ) : ℕ := (2^31*C w + 16542799076177746)/3^20

theorem C_affine (w : ℕ) : C w = C 0 + 2^1132*(11*3^22*w) := by
  have h0 : 361024718 ≤ 33*2^1132*(1+81*(863022+4782969*21)) := by norm_num
  unfold C
  have : 33*2^1132*(1+81*(863022+4782969*(21+27*w))) =
      33*2^1132*(1+81*(863022+4782969*(21+27*0))) + 2^1132*(11*3^22*w) := by ring
  rw [this]; simp only [mul_zero, add_zero] at h0 ⊢; omega

theorem e_affine (w : ℕ) : e w = e 0 + 2^1163*(99*w) := by
  have hd : 3^20 ∣ 2^31*C 0 + 16542799076177746 := by unfold C; decide +kernel
  obtain ⟨q, hq⟩ := hd
  have h1 : 2^31*C w + 16542799076177746 = 3^20*(q + 2^1163*(99*w)) := by
    rw [C_affine, mul_add, add_right_comm, hq]; ring
  have h2 : e 0 = q := by
    unfold e; rw [hq]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [h2]; unfold e; rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]

theorem aff_lower :
    (aff 74 (e 0)).1 = (aff 43 (C 0)).1 ∧
      (aff 74 (e 0)).2 * 99 = (aff 43 (C 0)).2 * (11*3^22) := by
  unfold e C; decide +kernel

theorem aff_upper :
    (aff 124 (9*e 0 - 1)).1 = (aff 93 (9*C 0 - 1)).1 ∧
      (aff 124 (9*e 0 - 1)).2 * 99 = (aff 93 (9*C 0 - 1)).2 * (11*3^22) := by
  unfold e C; decide +kernel

theorem contact_lower (w : ℕ) : shortcutStep^[74] (e w) = shortcutStep^[43] (C w) := by
  have he : e w = e 0 + 2^74*(99*2^1089*w) := by rw [e_affine]; ring
  have hc : C w = C 0 + 2^43*(11*3^22*2^1089*w) := by rw [C_affine]; ring
  rw [he, hc, iter_aff 74 (e 0) (99*2^1089*w), iter_aff 43 (C 0) (11*3^22*2^1089*w)]
  obtain ⟨h1, h2⟩ := aff_lower
  generalize aff 74 (e 0) = p at h1 h2 ⊢
  generalize aff 43 (C 0) = q at h1 h2 ⊢
  have h3 : p.2 * (99*2^1089*w) = q.2 * (11*3^22*2^1089*w) := by
    calc p.2 * (99*2^1089*w) = (p.2 * 99) * (2^1089*w) := by ring
      _ = (q.2 * (11*3^22)) * (2^1089*w) := by rw [h2]
      _ = _ := by ring
  rw [h1, h3]

theorem contact_upper (w : ℕ) :
    shortcutStep^[124] (9*e w - 1) = shortcutStep^[93] (9*C w - 1) := by
  have h1 : 1 ≤ 9*e 0 := by unfold e C; decide +kernel
  have h2 : 1 ≤ 9*C 0 := by unfold C; decide +kernel
  have he : 9*e w - 1 = (9*e 0 - 1) + 2^124*(9*99*2^1039*w) := by
    rw [e_affine]
    have : 9*(e 0 + 2^1163*(99*w)) = 9*e 0 + 2^124*(9*99*2^1039*w) := by ring
    rw [this]; omega
  have hc : 9*C w - 1 = (9*C 0 - 1) + 2^93*(9*11*3^22*2^1039*w) := by
    rw [C_affine]
    have : 9*(C 0 + 2^1132*(11*3^22*w)) = 9*C 0 + 2^93*(9*11*3^22*2^1039*w) := by ring
    rw [this]; omega
  rw [he, hc, iter_aff 124 (9*e 0 - 1) (9*99*2^1039*w),
    iter_aff 93 (9*C 0 - 1) (9*11*3^22*2^1039*w)]
  obtain ⟨g1, g2⟩ := aff_upper
  generalize aff 124 (9*e 0 - 1) = p at g1 g2 ⊢
  generalize aff 93 (9*C 0 - 1) = q at g1 g2 ⊢
  have g3 : p.2 * (9*99*2^1039*w) = q.2 * (9*11*3^22*2^1039*w) := by
    calc p.2 * (9*99*2^1039*w) = (p.2 * 99) * (9*2^1039*w) := by ring
      _ = (q.2 * (11*3^22)) * (9*2^1039*w) := by rw [g2]
      _ = _ := by ring
  rw [g1, g3]

theorem e_mod_2304 (w : ℕ) : e w % 2304 = 2098 := by
  have h0 : e 0 % 2304 = 2098 := by unfold e C; decide +kernel
  rw [e_affine, show 2^1163*(99*w) = 2304*(11*2^1155*w) by ring,
    Nat.add_mul_mod_self_left, h0]

theorem e_mod_9 (w : ℕ) : e w % 9 = 1 := by
  rw [← Nat.mod_mod_of_dvd (e w) (by norm_num : 9 ∣ 2304), e_mod_2304]

theorem e_pos (w : ℕ) : 0 < e w := by
  have : 0 < e 0 := by unfold e C; decide +kernel
  rw [e_affine]; omega

theorem e_lt_C (w : ℕ) : e w < C w := by
  have h0 : e 0 < C 0 := by unfold e C; decide +kernel
  have hs : 2^1163*(99*w) ≤ 2^1132*(11*3^22*w) := by
    have : 2^1163*99 ≤ 2^1132*(11*3^22) := by norm_num
    calc 2^1163*(99*w) = (2^1163*99)*w := by ring
      _ ≤ (2^1132*(11*3^22))*w := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  rw [e_affine, C_affine]; omega

/-- The gate parameter, slope `11·2^1144`. -/
def t (w : ℕ) : ℕ := (e 0 - 5211442)/4718592 + 11*2^1144*w

theorem e_gate (w : ℕ) : e w = 5211442 + 4718592*t w := by
  have h1 : 5211442 ≤ e 0 := by unfold e C; decide +kernel
  have h2 : (e 0 - 5211442) % 4718592 = 0 := by unfold e C; decide +kernel
  have h3 : 4718592*((e 0 - 5211442)/4718592) = e 0 - 5211442 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
  unfold t
  rw [e_affine, mul_add, h3, show 4718592*(11*2^1144*w) = 2^1163*(99*w) by
    rw [show (2:ℕ)^1163 = 2^1144*2^19 by rw [← pow_add]]; ring]
  omega

theorem gate76_form :
    (Row314JointCheap.book729_76[0]'(by decide)).form = ⟨5211442, 4718592⟩ := rfl

theorem e_gate76 (w : ℕ) :
    e w = value (Row314JointCheap.book729_76[0]'(by decide)).form (t w) := by
  rw [gate76_form, e_gate]; rfl

end CollatzConjecture.Class2V21HelperArithmetic

/-! ## Part Depth12DonorContacts -/
/-!
# Depth-12 donor contacts: `Q C ↔ Q B`, and the Foot residue catalogue

Spec: part lean-c151801cea3b, note n-4876e222ec (with n-25b4b86ea0, n-2a6d22d01f).

`C z = 951038002 + 1266637395197952 z` (slope `9·2^47`) and
`B z = 964013266 + 1283918464548864 z = 82 + 288 h(z)` (slope `3^14·2^28`).

* `lower_contact`: `T^[47] (C z) = T^[28] (B z)` for every `z` (23 resp. 11
  odd steps).
* `upper_contact`: `T^[19] (9 C z - 1) = 9 B z - 1` for every `z`.
* `Q_iff`: for every shortcut-invariant `P`, `Q P (C z) ↔ Q P (B z)`.
* `foot_card`: the Foot residue catalogue of the note (`z mod 729 ∈
  {506, 669, 183}`, `z ≡ 1600 mod 2187`, `z ≡ 154743 mod 177147`,
  `z ≡ 56647 mod 59049`) has exactly `3·243 + 81 + 1 + 3 = 814` classes mod
  `3^11 = 177147`; `foot_disjoint`: the four pieces are pairwise disjoint.

That this catalogue is exactly `Foot (C z)` is the note's catalogue
hypothesis, not proved here. The `previous C < previous B` criterion is not
formalized.
-/

namespace CollatzConjecture.Depth12DonorContacts

open ThreeLowPairRank (Q)

def aff : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a, 1)
  | k+1, a =>
    if a % 2 = 0 then aff k (a/2)
    else ((aff k ((3*a+1)/2)).1, 3*(aff k ((3*a+1)/2)).2)

theorem step_aff (k a w : ℕ) :
    shortcutStep (a + 2^(k+1)*w) =
      if a % 2 = 0 then a/2 + 2^k*w else (3*a+1)/2 + 2^k*(3*w) := by
  have e1 : 2^(k+1)*w = 2*(2^k*w) := by ring
  have e2 : 2^k*(3*w) = 3*(2^k*w) := by ring
  rw [e1, e2]
  generalize 2^k*w = s
  delta shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem iter_aff (k : ℕ) : ∀ a w : ℕ,
    shortcutStep^[k] (a + 2^k*w) = (aff k a).1 + (aff k a).2 * w := by
  induction k with
  | zero => intro a w; simp [aff]
  | succ k ih =>
    intro a w
    rw [Function.iterate_succ_apply, step_aff]
    by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte]; rw [ih]; simp [aff, ha]
    · simp only [ha, ↓reduceIte]; rw [ih]; simp [aff, ha]; ring

/-- The donor. -/
def C (z : ℕ) : ℕ := 951038002 + 1266637395197952*z
/-- The buyer `82 + 288 h(z)`. -/
def B (z : ℕ) : ℕ := 964013266 + 1283918464548864*z
def h (z : ℕ) : ℕ := 3347268 + 4458050224128*z

theorem B_parent (z : ℕ) : B z = 82 + 288*h z := by unfold B h; omega

theorem aff_C : (aff 47 951038002).1 = (aff 28 964013266).1 ∧
    (aff 47 951038002).2 = 3^23 ∧ (aff 28 964013266).2 = 3^11 := by decide

theorem aff_upper : aff 19 (9*951038002 - 1) = (9*964013266 - 1, 3^12) := by decide

theorem lower_contact (z : ℕ) : shortcutStep^[47] (C z) = shortcutStep^[28] (B z) := by
  have hc : C z = 951038002 + 2^47*(9*z) := by unfold C; ring
  have hb : B z = 964013266 + 2^28*(3^14*z) := by unfold B; ring
  rw [hc, hb, iter_aff, iter_aff]
  obtain ⟨h1, h2, h3⟩ := aff_C
  rw [h1, h2, h3]; ring

theorem upper_contact (z : ℕ) : shortcutStep^[19] (9*C z - 1) = 9*B z - 1 := by
  have hc : 9*C z - 1 = (9*951038002 - 1) + 2^19*(81*2^28*z) := by unfold C; omega
  rw [hc, iter_aff, aff_upper]; unfold B; omega

theorem inv_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)

theorem Q_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Q P (C z) ↔ Q P (B z) := by
  have h1 : P (C z) ↔ P (B z) := by
    rw [inv_iter inv 47 (C z), inv_iter inv 28 (B z), lower_contact]
  have h2 : P (9*C z - 1) ↔ P (9*B z - 1) := by
    rw [inv_iter inv 19 (9*C z - 1), upper_contact]
  unfold Q; rw [h1, h2]

/-! ### The Foot residue catalogue mod `3^11` -/

/-- The four Foot pieces of the note. -/
def footPiece (z : ℕ) : Fin 4 → Prop
  | 0 => z % 729 = 506 ∨ z % 729 = 669 ∨ z % 729 = 183
  | 1 => z % 2187 = 1600
  | 2 => z % 177147 = 154743
  | 3 => z % 59049 = 56647

def footRes (z : ℕ) : Bool :=
  z % 729 = 506 || z % 729 = 669 || z % 729 = 183 || z % 2187 = 1600 ||
    z % 177147 = 154743 || z % 59049 = 56647

theorem foot_card : ((Finset.range 177147).filter fun z => footRes z).card = 814 := by
  decide +kernel

theorem foot_disjoint (z : ℕ) (i j : Fin 4) (hij : i ≠ j)
    (hi : footPiece z i) (hj : footPiece z j) : False := by
  fin_cases i <;> fin_cases j <;> simp only [footPiece] at hi hj <;> first | exact hij rfl | omega

end CollatzConjecture.Depth12DonorContacts

/-! ## Part RayFortyPriceExclusion -/
/-! Ray-40 price exclusion from the normalized-form criterion (`lean-42366501cd3a`,
source `n-1b05f60d09`, "Price exclusion using the test").

A root of odd slope `3^J` with `J ≥ 30`, and a helper class `a + s z` with `0 < s` and
`288 ∣ s`. A uniform fixed-clock contact of the root with the arm `a + 3^δ s z` (`δ = 0` is the
`c` arm, `δ = 2` the `U(c) = 9c - 1` arm) forces `s = 2^e 3^n` with `n ≥ 2`,
`o + δ + n = J` and `o ≤ e`. Hence `s ≥ 9 * 2^(J-4) ≥ 603979776`. In particular
`2^65 s ≤ 2^30 * 346266997912240128` (stock `2^65 c` within the buyer budget `2^30 B`) fails. -/

namespace CollatzConjecture.RayFortyPriceExclusion
open Function CollatzConjecture.NormalizedFormCriterion

local notation "T" => shortcutStep

lemma bound {e o n J δ : ℕ} (ho : o ≤ e) (hn : 2 ≤ n) (hJ : o + (δ + n) = J) (hδ : δ ≤ 2)
    (h30 : 30 ≤ J) : 603979776 ≤ 2 ^ e * 3 ^ n := by
  have h1 : 2 ^ o ≤ 2 ^ e := Nat.pow_le_pow_right two_pos ho
  have h2 : 2 ^ (n - 2) ≤ 3 ^ (n - 2) := Nat.pow_le_pow_left (by norm_num) _
  have h3 : 2 ^ 26 ≤ 2 ^ (o + (n - 2)) := Nat.pow_le_pow_right two_pos (by omega)
  have h4 : 3 ^ n = 3 ^ (n - 2) * 9 := by
    rw [← show (3 : ℕ) ^ 2 = 9 by norm_num, ← pow_add, Nat.sub_add_cancel hn]
  calc 603979776 = 9 * 2 ^ 26 := by norm_num
    _ ≤ 9 * 2 ^ (o + (n - 2)) := Nat.mul_le_mul_left 9 h3
    _ = 9 * (2 ^ o * 2 ^ (n - 2)) := by rw [pow_add]
    _ ≤ 9 * (2 ^ e * 3 ^ (n - 2)) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul h1 h2)
    _ = 2 ^ e * 3 ^ n := by rw [h4]; ring

/-- Uniform fixed-clock contact of an arm `a + 3^δ s z` with an odd root `A + 3^J z`. -/
theorem exclusion (a s A J δ : ℕ) (hδ : δ ≤ 2) (hJ : 30 ≤ J) (hs0 : 0 < s) (h288 : 288 ∣ s)
    (h : ∃ i j, ∀ z, T^[i] (a + 3 ^ δ * s * z) = T^[j] (A + 3 ^ J * z)) :
    603979776 ≤ s := by
  obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hs0.ne'
  have hc := (criterion a (3 ^ δ * (2 ^ e * q)) A (3 ^ J) e 0 (3 ^ δ * q) (3 ^ J)
    ((Odd.pow (by decide)).mul hq) (Odd.pow (by decide)) (by ring) (by simp)).mp h
  have hs : shortcutSlope 0 A = 1 := rfl
  have h2 := hc.2
  rw [hs, one_mul, shortcutSlope_eq_three_pow] at h2
  have hdvd : q ∣ 3 ^ J := ⟨3 ^ shortcutOddCount e a * 3 ^ δ, by rw [← h2]; ring⟩
  obtain ⟨n, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  rw [← pow_add, ← pow_add] at h2
  have hJ' := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h2
  have h9 : 9 ∣ 3 ^ n := by
    have : 9 ∣ 3 ^ n * 2 ^ e := by
      rw [mul_comm]; exact (Nat.dvd_trans (by norm_num : 9 ∣ 288) h288)
    exact (Nat.Coprime.pow_right e (by norm_num : Nat.Coprime 9 2)).dvd_of_dvd_mul_right this
  have hn : 2 ≤ n := by
    by_contra hlt
    interval_cases n <;> norm_num at h9
  exact bound (shortcutOddCount_le e a) hn hJ' hδ hJ

/-- The `c` arm. -/
theorem exclusion_c (a s A J : ℕ) (hJ : 30 ≤ J) (hs0 : 0 < s) (h288 : 288 ∣ s)
    (h : ∃ i j, ∀ z, T^[i] (a + s * z) = T^[j] (A + 3 ^ J * z)) : 603979776 ≤ s := by
  obtain ⟨i, j, h⟩ := h
  exact exclusion a s A J 0 (by norm_num) hJ hs0 h288
    ⟨i, j, fun z => by rw [pow_zero, one_mul]; exact h z⟩

/-- The `U(c) = 9c - 1` arm. -/
theorem exclusion_U (c s A J : ℕ) (hJ : 30 ≤ J) (hs0 : 0 < s) (h288 : 288 ∣ s)
    (h : ∃ i j, ∀ z, T^[i] ((9 * c - 1) + 9 * s * z) = T^[j] (A + 3 ^ J * z)) :
    603979776 ≤ s := by
  obtain ⟨i, j, h⟩ := h
  exact exclusion (9 * c - 1) s A J 2 le_rfl hJ hs0 h288
    ⟨i, j, fun z => by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact h z⟩

/-- A stock fee of at least `2^65 c` cannot fit under the buyer price `2^30 B`
(`s(B) = 346266997912240128 = 2^35 * 10077696`). -/
theorem no_fit (a s A J δ : ℕ) (hδ : δ ≤ 2) (hJ : 30 ≤ J) (hs0 : 0 < s) (h288 : 288 ∣ s)
    (h : ∃ i j, ∀ z, T^[i] (a + 3 ^ δ * s * z) = T^[j] (A + 3 ^ J * z)) :
    ¬ 2 ^ 65 * s ≤ 2 ^ 30 * 346266997912240128 := by
  have := exclusion a s A J δ hδ hJ hs0 h288 h
  intro hle
  norm_num at hle
  omega

end CollatzConjecture.RayFortyPriceExclusion

/-! ## Part RaySharedCutCatalogue -/
/-!
# Certifying a complete catalogue of minima with `RaySharedCut.Reject`

Spec: part lean-e42db124b2d3 (context n-a007521779).

Fix a family `F`, available indices `A`, budget `k` and a finite catalogue `C`
of index sets. `Outside C S` means no catalogue member is contained in `S`.

* `outside_iff`: no live `S ⊆ A` with `|S| ≤ k` is outside `C` iff for every
  choice `e` of one erased index `e T ∈ T` per `T ∈ C`, `F.Reject ∅ (A \ range e) k`.
  This is a statement about `F` alone.
* `success_hits`: assuming only necessity (`Success S → F.live S`), every
  success `S ⊆ A` with `|S| ≤ k` contains a catalogue member.
* `exact_minimum`: with positive certificates for every `T ∈ C`, `|T| = k`,
  `C` nonempty and `F.Reject ∅ A (k-1)` when `k ≥ 1`, the minimum success size
  is exactly `k`, and the successes of size `≤ k` inside `A` are exactly the
  members of `C`. `k = 0` is included.
* `reject_mono`, `via_hitting`: it suffices to reject at a covering family of
  hitting sets (such as the minimal hitting sets) instead of every choice.
-/

namespace CollatzConjecture.RaySharedCutCatalogue

open RaySharedCut

variable {J I : Type} [DecidableEq I] (F : RaySharedCut.Family J I)

/-- No catalogue member lies inside `S`. -/
def Outside (C : Finset (Finset I)) (S : Finset I) : Prop := ∀ T ∈ C, ¬ T ⊆ S

/-- The erased indices of a choice function. -/
def erased (C : Finset (Finset I)) (e : {T // T ∈ C} → I) : Finset I := C.attach.image e

theorem outside_iff (A : Finset I) (k : ℕ) (C : Finset (Finset I)) :
    (¬ ∃ S, S ⊆ A ∧ S.card ≤ k ∧ F.live S ∧ Outside C S) ↔
      ∀ e : {T // T ∈ C} → I, (∀ T, e T ∈ T.1) → F.Reject ∅ (A \ erased C e) k := by
  constructor
  · intro none e he
    rw [Family.rejection]
    rintro ⟨R, sub, len, works⟩
    rw [Finset.empty_union] at works
    apply none
    refine ⟨R, fun x hx => (Finset.mem_sdiff.mp (sub hx)).1, len, works, ?_⟩
    intro T hT hTR
    have hm : e ⟨T, hT⟩ ∈ R := hTR (he ⟨T, hT⟩)
    have : e ⟨T, hT⟩ ∈ erased C e := Finset.mem_image.mpr ⟨⟨T, hT⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (sub hm)).2 this
  · rintro all ⟨S, sub, len, live, out⟩
    classical
    have pick : ∀ T : {T // T ∈ C}, ∃ x ∈ T.1, x ∉ S := fun T => by
      have h := out T.1 T.2
      rw [Finset.not_subset] at h
      exact h
    let e : {T // T ∈ C} → I := fun T => (pick T).choose
    have he : ∀ T, e T ∈ T.1 := fun T => (pick T).choose_spec.1
    have hout : ∀ T, e T ∉ S := fun T => (pick T).choose_spec.2
    apply Family.sound F (all e he)
    refine ⟨S, ?_, len, by rwa [Finset.empty_union]⟩
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨sub hx, ?_⟩
    intro hxe
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hxe
    exact hout T hx

/-- Transfer to global successes, assuming only necessity on `F`. -/
theorem success_hits {A : Finset I} {k : ℕ} {C : Finset (Finset I)}
    (Success : Finset I → Prop) (nec : ∀ S, Success S → F.live S)
    (cert : ∀ e : {T // T ∈ C} → I, (∀ T, e T ∈ T.1) → F.Reject ∅ (A \ erased C e) k)
    {S : Finset I} (sub : S ⊆ A) (len : S.card ≤ k) (ok : Success S) :
    ∃ T ∈ C, T ⊆ S := by
  by_contra h
  push Not at h
  exact (outside_iff F A k C).mpr cert ⟨S, sub, len, nec S ok, fun T hT => h T hT⟩

/-- Exact minimum and complete minimizer list. -/
theorem exact_minimum {A : Finset I} {k : ℕ} {C : Finset (Finset I)}
    (Success : Finset I → Prop) (nec : ∀ S, Success S → F.live S)
    (cert : ∀ e : {T // T ∈ C} → I, (∀ T, e T ∈ T.1) → F.Reject ∅ (A \ erased C e) k)
    (positive : ∀ T ∈ C, T ⊆ A ∧ T.card = k ∧ Success T)
    (nonempty : C.Nonempty)
    (below : 1 ≤ k → F.Reject ∅ A (k-1)) :
    (∃ S, S ⊆ A ∧ S.card = k ∧ Success S) ∧
    (∀ S, S ⊆ A → Success S → k ≤ S.card) ∧
    (∀ S, S ⊆ A → S.card ≤ k → (Success S ↔ S ∈ C)) := by
  have lower : ∀ S, S ⊆ A → Success S → k ≤ S.card := by
    intro S sub ok
    by_contra hlt
    push Not at hlt
    apply Family.sound F (below (by omega))
    exact ⟨S, sub, by omega, by rw [Finset.empty_union]; exact nec S ok⟩
  refine ⟨?_, lower, ?_⟩
  · obtain ⟨T, hT⟩ := nonempty
    obtain ⟨sub, card, ok⟩ := positive T hT
    exact ⟨T, sub, card, ok⟩
  · intro S sub len
    constructor
    · intro ok
      obtain ⟨T, hT, hTS⟩ := success_hits F Success nec cert sub len ok
      have hcard := (positive T hT).2.1
      have : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
      rwa [← this]
    · intro hS
      exact (positive S hS).2.2

/-- Rejection is monotone in the available set. -/
theorem reject_mono {S A A2 : Finset I} {k : ℕ} (r : F.Reject S A k) (sub : A2 ⊆ A) :
    F.Reject S A2 k := by
  rw [Family.rejection] at r ⊢
  rintro ⟨R, hR, len, live⟩
  exact r ⟨R, hR.trans sub, len, live⟩

/-- Smaller check: it suffices to reject at a family of hitting sets such that the
erased set of every choice contains one of them (e.g. the minimal hitting sets). -/
theorem via_hitting {A : Finset I} {k : ℕ} {C : Finset (Finset I)} (H : Finset (Finset I))
    (hits : ∀ e : {T // T ∈ C} → I, (∀ T, e T ∈ T.1) → ∃ h ∈ H, h ⊆ erased C e)
    (rej : ∀ h ∈ H, F.Reject ∅ (A \ h) k) :
    ∀ e : {T // T ∈ C} → I, (∀ T, e T ∈ T.1) → F.Reject ∅ (A \ erased C e) k := by
  intro e he
  obtain ⟨h, hH, hsub⟩ := hits e he
  exact reject_mono F (rej h hH) (Finset.sdiff_subset_sdiff (le_refl A) hsub)

end CollatzConjecture.RaySharedCutCatalogue

/-! ## Part Row314CompFiveIndexAvoid -/
/-!
# The CompFive selector never picks the fourteen exceptional indices

Spec: part lean-ae1ef225a247, note n-56006ba020. For every `t` and `z`,
`Row314CompFiveLocate.pick t = some z` implies
`z.index ∉ [20,63,206,1753,1766,1972,1974,1978,1980,1982,2081,3198,3207,3459]`.

The proof follows the actual `Row314EnvelopeLocate.locate` recursion through the
47 published subtrees with their prior directories, exactly as
`Row314CompFiveLocateAvoid` does for residue avoidance: each leaf index of
every tree is checked by kernel evaluation, and prior leaves inherit the
property from earlier chapters.
-/

namespace CollatzConjecture.Row314CompFiveIndexAvoid
open Row314EnvelopeSelector (Header Tree)
open Row314EnvelopePaths (Claim)
open Row314EnvelopeFootprintCover (sub)
open Row314EnvelopeLocate (Contact Directory locate)
open Row314CompFiveLocate
open Row314CompFiveSelector
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- The fourteen exceptional minimum-owner indices. -/
def bad14 (i : ℕ) : Bool :=
  [20,63,206,1753,1766,1972,1974,1978,1980,1982,2081,3198,3207,3459].contains i

/-- Every contact returned by `f` has an index outside `bad`. -/
def ChosenIdx (bad : ℕ → Bool) (f : ℕ → Option Contact) : Prop :=
  ∀ u z, f u = some z → bad z.index = false

def DirectoryIdx (bad : ℕ → Bool) (early : Directory) : Prop :=
  ∀ (i : ℕ) (f : ℕ → Option Contact), early[i]? = some f → ChosenIdx bad f

/-- Leaf indices avoid `bad`; prior leaves are trusted to the directory. -/
def checkIdx (bad : ℕ → Bool) : Tree → Bool
  | .leaf i => !bad i
  | .prior _ => true
  | .two lo hi => checkIdx bad lo && checkIdx bad hi
  | .three lo mid hi => (checkIdx bad lo && checkIdx bad mid) && checkIdx bad hi

theorem locate_idx {bad : ℕ → Bool} {header : Header} {prior : Array Claim}
    {early : Directory} {tree : Tree} {n : Claim}
    (ok : checkIdx bad tree = true) (ready : DirectoryIdx bad early) :
    ChosenIdx bad (locate header prior early tree n) := by
  intro u z hit
  induction tree generalizing n u z with
  | leaf i =>
    change (header i).map (fun d => (⟨i,d,_⟩ : Contact)) = some z at hit
    cases found : header i with
    | none => simp only [found,Option.map_none,reduceCtorEq] at hit
    | some d =>
      simp only [found,Option.map_some,Option.some.injEq] at hit
      subst z
      simpa [checkIdx] using ok
  | prior i =>
    change (match prior[i]?, early[i]? with
      | some d, some f => f _
      | _, _ => none) = some z at hit
    cases tag : prior[i]? with
    | none => simp only [tag,reduceCtorEq] at hit
    | some d =>
      cases found : early[i]? with
      | none => simp only [tag,found,reduceCtorEq] at hit
      | some f =>
        rw [tag,found] at hit
        exact ready i f found _ z hit
  | two lo hi low high =>
    obtain ⟨okLow,okHigh⟩ := Bool.and_eq_true_iff.mp ok
    change (if u%2=0 then locate header prior early lo (sub n 0 2) (u/2)
      else locate header prior early hi (sub n 1 2) (u/2)) = some z at hit
    by_cases phase : u%2=0
    · simp only [phase,ite_true] at hit
      exact low okLow (u/2) z hit
    · simp only [phase,ite_false] at hit
      exact high okHigh (u/2) z hit
  | three lo mid hi low middle high =>
    obtain ⟨okLeft,okHigh⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨okLow,okMid⟩ := Bool.and_eq_true_iff.mp okLeft
    change (if u%3=0 then locate header prior early lo (sub n 0 3) (u/3)
      else if u%3=1 then locate header prior early mid (sub n 1 3) (u/3)
      else locate header prior early hi (sub n 2 3) (u/3)) = some z at hit
    by_cases phase : u%3=0
    · simp only [phase,ite_true] at hit
      exact low okLow (u/3) z hit
    · simp only [phase,ite_false] at hit
      by_cases next : u%3=1
      · simp only [next,ite_true] at hit
        exact middle okMid (u/3) z hit
      · simp only [next,ite_false] at hit
        exact high okHigh (u/3) z hit

theorem emptyI {bad : ℕ → Bool} : DirectoryIdx bad #[] := by
  intro i f hit
  simp at hit

theorem pushI {bad : ℕ → Bool} {early : Directory} {f : ℕ → Option Contact}
    (before : DirectoryIdx bad early) (last : ChosenIdx bad f) :
    DirectoryIdx bad (early.push f) := by
  intro i g hit
  rw [Array.getElem?_push] at hit
  by_cases atLast : i = early.size
  · simp only [atLast,ite_true] at hit
    cases Option.some.inj hit
    exact last
  · simp only [atLast,ite_false] at hit
    exact before i g hit

open private prior0 tree0 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx0 : ChosenIdx bad14 take0 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior0) (tree:=tree0) (n:=root0)
    (by decide +kernel) emptyI

open private prior1 tree1 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx1 : ChosenIdx bad14 take1 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior1) (tree:=tree1) (n:=root1)
    (by decide +kernel) emptyI

open private prior2 tree2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx2 : ChosenIdx bad14 take2 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior2) (tree:=tree2) (n:=root2)
    (by decide +kernel) (pushI emptyI idx0)

open private prior3 tree3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx3 : ChosenIdx bad14 take3 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior3) (tree:=tree3) (n:=root3)
    (by decide +kernel) emptyI

open private prior4 tree4 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx4 : ChosenIdx bad14 take4 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior4) (tree:=tree4) (n:=root4)
    (by decide +kernel) emptyI

open private prior5 tree5 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx5 : ChosenIdx bad14 take5 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior5) (tree:=tree5) (n:=root5)
    (by decide +kernel) emptyI

open private prior6 tree6 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx6 : ChosenIdx bad14 take6 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior6) (tree:=tree6) (n:=root6)
    (by decide +kernel) emptyI

open private prior7 tree7 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx7 : ChosenIdx bad14 take7 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior7) (tree:=tree7) (n:=root7)
    (by decide +kernel) emptyI

open private prior8 tree8 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx8 : ChosenIdx bad14 take8 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior8) (tree:=tree8) (n:=root8)
    (by decide +kernel) (pushI emptyI idx7)

open private prior9 tree9 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx9 : ChosenIdx bad14 take9 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior9) (tree:=tree9) (n:=root9)
    (by decide +kernel) (pushI emptyI idx4)

open private prior10 tree10 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx10 : ChosenIdx bad14 take10 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior10) (tree:=tree10) (n:=root10)
    (by decide +kernel) (pushI emptyI idx8)

open private prior11 tree11 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx11 : ChosenIdx bad14 take11 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior11) (tree:=tree11) (n:=root11)
    (by decide +kernel) emptyI

open private prior12 tree12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx12 : ChosenIdx bad14 take12 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior12) (tree:=tree12) (n:=root12)
    (by decide +kernel) emptyI

open private prior13 tree13 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx13 : ChosenIdx bad14 take13 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior13) (tree:=tree13) (n:=root13)
    (by decide +kernel) emptyI

open private prior14 tree14 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx14 : ChosenIdx bad14 take14 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior14) (tree:=tree14) (n:=root14)
    (by decide +kernel) emptyI

open private prior15 tree15 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx15 : ChosenIdx bad14 take15 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior15) (tree:=tree15) (n:=root15)
    (by decide +kernel) (pushI emptyI idx13)

open private prior16 tree16 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx16 : ChosenIdx bad14 take16 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior16) (tree:=tree16) (n:=root16)
    (by decide +kernel) emptyI

open private prior17 tree17 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx17 : ChosenIdx bad14 take17 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior17) (tree:=tree17) (n:=root17)
    (by decide +kernel) emptyI

open private prior18 tree18 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx18 : ChosenIdx bad14 take18 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior18) (tree:=tree18) (n:=root18)
    (by decide +kernel) (pushI emptyI idx17)

open private prior19 tree19 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx19 : ChosenIdx bad14 take19 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior19) (tree:=tree19) (n:=root19)
    (by decide +kernel) emptyI

open private prior20 tree20 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx20 : ChosenIdx bad14 take20 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior20) (tree:=tree20) (n:=root20)
    (by decide +kernel) emptyI

open private prior21 tree21 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx21 : ChosenIdx bad14 take21 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior21) (tree:=tree21) (n:=root21)
    (by decide +kernel) emptyI

open private prior22 tree22 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx22 : ChosenIdx bad14 take22 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior22) (tree:=tree22) (n:=root22)
    (by decide +kernel) emptyI

open private prior23 tree23 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx23 : ChosenIdx bad14 take23 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior23) (tree:=tree23) (n:=root23)
    (by decide +kernel) (pushI emptyI idx22)

open private prior24 tree24 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx24 : ChosenIdx bad14 take24 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior24) (tree:=tree24) (n:=root24)
    (by decide +kernel) (pushI (pushI (pushI emptyI idx16) idx18) idx19)

open private prior25 tree25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx25 : ChosenIdx bad14 take25 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior25) (tree:=tree25) (n:=root25)
    (by decide +kernel) (pushI (pushI (pushI (pushI emptyI idx11) idx12) idx15) idx14)

open private prior26 tree26 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx26 : ChosenIdx bad14 take26 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior26) (tree:=tree26) (n:=root26)
    (by decide +kernel) (pushI (pushI (pushI (pushI emptyI idx9) idx6) idx5) idx10)

open private prior27 tree27 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem idx27 : ChosenIdx bad14 take27 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior27) (tree:=tree27) (n:=root27)
    (by decide +kernel) emptyI

open private prior28 tree28 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx28 : ChosenIdx bad14 take28 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior28) (tree:=tree28) (n:=root28)
    (by decide +kernel) emptyI

open private prior29 tree29 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx29 : ChosenIdx bad14 take29 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior29) (tree:=tree29) (n:=root29)
    (by decide +kernel) emptyI

open private prior30 tree30 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx30 : ChosenIdx bad14 take30 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior30) (tree:=tree30) (n:=root30)
    (by decide +kernel) (pushI emptyI idx27)

open private prior31 tree31 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx31 : ChosenIdx bad14 take31 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior31) (tree:=tree31) (n:=root31)
    (by decide +kernel) emptyI

open private prior32 tree32 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx32 : ChosenIdx bad14 take32 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior32) (tree:=tree32) (n:=root32)
    (by decide +kernel) emptyI

open private prior33 tree33 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx33 : ChosenIdx bad14 take33 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior33) (tree:=tree33) (n:=root33)
    (by decide +kernel) emptyI

open private prior34 tree34 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx34 : ChosenIdx bad14 take34 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior34) (tree:=tree34) (n:=root34)
    (by decide +kernel) emptyI

open private prior35 tree35 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx35 : ChosenIdx bad14 take35 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior35) (tree:=tree35) (n:=root35)
    (by decide +kernel) emptyI

open private prior36 tree36 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx36 : ChosenIdx bad14 take36 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior36) (tree:=tree36) (n:=root36)
    (by decide +kernel) emptyI

open private prior37 tree37 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx37 : ChosenIdx bad14 take37 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior37) (tree:=tree37) (n:=root37)
    (by decide +kernel) (pushI emptyI idx36)

open private prior38 tree38 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx38 : ChosenIdx bad14 take38 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior38) (tree:=tree38) (n:=root38)
    (by decide +kernel) (pushI emptyI idx32)

open private prior39 tree39 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx39 : ChosenIdx bad14 take39 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior39) (tree:=tree39) (n:=root39)
    (by decide +kernel) emptyI

open private prior40 tree40 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx40 : ChosenIdx bad14 take40 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior40) (tree:=tree40) (n:=root40)
    (by decide +kernel) emptyI

open private prior41 tree41 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx41 : ChosenIdx bad14 take41 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior41) (tree:=tree41) (n:=root41)
    (by decide +kernel) (pushI emptyI idx39)

open private prior42 tree42 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx42 : ChosenIdx bad14 take42 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior42) (tree:=tree42) (n:=root42)
    (by decide +kernel) (pushI (pushI emptyI idx41) idx40)

open private prior43 tree43 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx43 : ChosenIdx bad14 take43 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior43) (tree:=tree43) (n:=root43)
    (by decide +kernel) (pushI (pushI (pushI (pushI emptyI idx30) idx31) idx28) idx29)

open private prior44 tree44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx44 : ChosenIdx bad14 take44 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior44) (tree:=tree44) (n:=root44)
    (by decide +kernel) (pushI (pushI (pushI emptyI idx2) idx1) idx3)

open private prior45 tree45 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx45 : ChosenIdx bad14 take45 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior45) (tree:=tree45) (n:=root45)
    (by decide +kernel) (pushI (pushI (pushI (pushI (pushI (pushI (pushI emptyI idx43) idx38) idx33) idx35) idx34) idx37) idx42)

open private prior46 tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem idx46 : ChosenIdx bad14 take46 :=
  locate_idx (header:=Row314CompFiveData.header) (prior:=prior46) (tree:=tree46) (n:=root46)
    (by decide +kernel) (pushI (pushI (pushI (pushI (pushI (pushI (pushI (pushI emptyI idx44) idx26) idx25) idx24) idx21) idx20) idx23) idx45)

theorem pick_index_not_mem (t : ℕ) {z : Contact} (selected : pick t = some z) :
    z.index ∉ ([20,63,206,1753,1766,1972,1974,1978,1980,1982,2081,3198,3207,3459] : List ℕ) := by
  have h := idx46 t z selected
  intro mem
  have : bad14 z.index = true := List.contains_iff_mem.mpr mem
  rw [h] at this
  exact Bool.false_ne_true this

#print axioms pick_index_not_mem

end CollatzConjecture.Row314CompFiveIndexAvoid
