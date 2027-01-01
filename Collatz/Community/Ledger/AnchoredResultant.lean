import Mathlib
import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.SparseFamilyT1

/-!
# The anchored resultant for the sparse family T1

Notation of j7-residue.md §1 and SparseFamilyT1. For a shape `(K, S)` put `q = 2K − S`,
`p = K − q`, `D = 2^S − 3^K`, and let `ℓ` be a common root `ℓ^K = 2`, `ℓ^S = 3`
(in `ZMod |D|`, `ℓ = 2^u 3^v` with `uK + vS = 1`).

* **Stage 1 (anchor substitution).** `anchor_eq`: in any commutative ring with `ℓ^K = 2`,
  `ℓ^S = 3`, the T1 defect satisfies `6ℓ^6·G_T1(ℓ) = H_T1(ℓ)`, where
  `H_T1 = −8v¹¹ − 6v⁷ + 15v⁶ + 8v⁴ + 12v³ − 12` (d-reading's `R_F`), of degree 11 independent of
  `K`. `key`: `3^{K−1}·H_T1(ℓ) = 6ℓ^6(ℓ − 1)·N₀(T1)`. `exists_root`: the root `ℓ` exists
  in `ZMod |D|` for coprime `K, S ≥ 1`. `HT1_eq_zero_of_cycle`: a T1 cycle forces `H_T1(ℓ) = 0`.
* **Stage 2 (resultant divisibility).** `aeval_resultant_eq_zero`: a common root of `f, g ∈ ℤ[X]`
  in any commutative ring kills `Res(f, g)` (Mathlib's Sylvester resultant, through
  `exists_mul_add_mul_eq_C_resultant`). `dvd_resultant_of_dvd`: `D ∣ f(ℓ)`, `D ∣ g(ℓ)` ⇒
  `D ∣ Res(f, g)`. `dvd_resultant_of_cycle` (with relations `aK = bS + m` and `bS = aK + m`):
  a T1 cycle gives `D ∣ Res(H_T1, 3^b x^m − 2^a)` (resp. `Res(H_T1, 2^a x^m − 3^b)`), and
  `not_cycle_of_resultant`: so `0 < |Res| < |D|` excludes the T1 word.
* **Stage 3 (one large shape).** `not_cycle_306`: at `(K, S) = (306, 485)` (relation `(8,5)`,
  `m = 23`; not covered by the mod-5 class) the T1 word is not a cycle, by an explicit
  Bézout certificate `U·H_T1 + V·(243x^23 − 256) = N` with `N = Res/2^38` (154 bits) against
  `|D| ≈ 2^476`.
-/

namespace CollatzConjecture.AnchoredResultant

open Finset Polynomial CollatzConjecture.SparseFamilyT1 CollatzConjecture.Ceiling.ChristoffelHeights

/-! ## Stage 1: anchor substitution -/

/-- The T1 defect polynomial `G_T1(z) = 1 − z + z^{q−2} − z^{q+5} + z^p − z^{K−6} + z^{K−3}`. -/
def defectT1 {A : Type*} [CommRing A] (S K : ℕ) (z : A) : A :=
  1 - z + z ^ (2 * K - S - 2) - z ^ (2 * K - S + 5) + z ^ (K - (2 * K - S)) -
    z ^ (K - 6) + z ^ (K - 3)

/-- The anchored T1 polynomial `H_T1 = −8X¹¹ − 6X⁷ + 15X⁶ + 8X⁴ + 12X³ − 12`. -/
noncomputable def HT1 : ℤ[X] :=
  -(8 * X ^ 11) - 6 * X ^ 7 + 15 * X ^ 6 + 8 * X ^ 4 + 12 * X ^ 3 - 12

theorem aeval_HT1 {A : Type*} [CommRing A] (z : A) :
    aeval z HT1 = -(8 * z ^ 11) - 6 * z ^ 7 + 15 * z ^ 6 + 8 * z ^ 4 + 12 * z ^ 3 - 12 := by
  simp only [HT1, map_sub, map_add, map_neg, map_mul, map_pow, aeval_X, map_ofNat]

theorem natDegree_HT1 : HT1.natDegree ≤ 11 := by
  unfold HT1; compute_degree

/-- **Anchor substitution.** With `ℓ^K = 2`, `ℓ^S = 3`: `6ℓ^6·G_T1(ℓ) = H_T1(ℓ)`. -/
theorem anchor_eq {A : Type*} [CommRing A] (l : A) {S K : ℕ} (hS : S < 2 * K)
    (hc : Crit K (2 * K - S)) (h2 : l ^ K = 2) (h3 : l ^ S = 3) :
    6 * l ^ 6 * defectT1 S K l = aeval l HT1 := by
  obtain ⟨h7, hA, hB⟩ := hc
  rw [aeval_HT1, defectT1]
  generalize hq : 2 * K - S = q at h7 hA hB ⊢
  have hq3 : 3 * l ^ q = 4 := by
    have : l ^ q * l ^ S = l ^ K * l ^ K := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h3, h2] at this; linear_combination this
  have hp : 2 * l ^ (K - q) = 3 := by
    have : l ^ (K - q) * l ^ K = l ^ S := by rw [← pow_add]; congr 1; omega
    rw [h2, h3] at this; linear_combination this
  have e1 : l ^ (q - 2) * l ^ 2 = l ^ q := by rw [← pow_add]; congr 1; omega
  have e2 : l ^ (q + 5) = l ^ q * l ^ 5 := pow_add _ _ _
  have e3 : l ^ (K - 6) * l ^ 6 = 2 := by rw [← pow_add, ← h2]; congr 1; omega
  have e4 : l ^ (K - 3) * l ^ 3 = 2 := by rw [← pow_add, ← h2]; congr 1; omega
  linear_combination 6 * l ^ 4 * e1 + (2 * l ^ 4 - 2 * l ^ 11) * hq3 - 6 * l ^ 6 * e2 +
    3 * l ^ 6 * hp - 6 * e3 + 6 * l ^ 3 * e4

/-- The word numerator at the common root: `N₀ = 3^{K−1}·Σ_{i<K} ℓ^{d_i + K h(d_i)}`. -/
theorem numerator_eq {A : Type*} [CommRing A] (l : A) {S K : ℕ} (hS : S < 2 * K)
    (hc : Crit K (2 * K - S)) (h2 : l ^ K = 2) (h3 : l ^ S = 3) :
    (wordNumerator (wordT1 S K) : A) = 3 ^ (K - 1) *
      ∑ i ∈ range K, l ^ (heights S K i + K * hT1 K (2 * K - S) (heights S K i)) := by
  have hK : 0 < K := by obtain ⟨_, _, _⟩ := hc; omega
  rw [wordT1, wordNumerator_range]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  set E := heights S K i + K * hT1 K (2 * K - S) (heights S K i) with hE
  have hpre : K * (∑ j ∈ range i, (letterT1 S K j).toNat) = i * S + E := by
    have h1 := prefix_cast hS hc i
    have h2' := exponent_eq S K i hK
    rw [← h1] at h2'
    have : ((K * (∑ j ∈ range i, (letterT1 S K j).toNat) : ℕ) : ℤ) = ((i * S + E : ℕ) : ℤ) := by
      push_cast at h2' ⊢; simp only [hE]; push_cast; linarith
    exact_mod_cast this
  rw [← h2, ← pow_mul, hpre, pow_add, mul_comm i S, pow_mul, h3, ← mul_assoc, ← pow_add,
    show K - 1 - i + i = K - 1 by omega]

/-- **Key identity.** `3^{K−1}·H_T1(ℓ) = 6ℓ^6(ℓ − 1)·N₀(T1)` whenever `ℓ^K = 2`, `ℓ^S = 3`. -/
theorem key {A : Type*} [CommRing A] (l : A) {S K : ℕ} (hS : S < 2 * K)
    (hc : Crit K (2 * K - S)) (hcop : Nat.Coprime S K) (h2 : l ^ K = 2) (h3 : l ^ S = 3) :
    3 ^ (K - 1) * aeval l HT1 = 6 * l ^ 6 * (l - 1) * (wordNumerator (wordT1 S K) : A) := by
  rw [numerator_eq l hS hc h2 h3, ← anchor_eq l hS hc h2 h3, defectT1,
    ← defect_eq_nat l hS hc hcop h2]
  ring

theorem odd_D {S K : ℕ} (hS : 0 < S) : Odd ((2 : ℤ) ^ S - 3 ^ K).natAbs := by
  rw [Int.natAbs_odd]
  exact Even.sub_odd ((even_two).pow_of_ne_zero hS.ne') (Odd.pow (by decide))

theorem coprime_three_D {S K : ℕ} (hK : 0 < K) : Nat.Coprime 3 ((2 : ℤ) ^ S - 3 ^ K).natAbs := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h
  rw [← Int.ofNat_dvd_left] at h
  have h3 : (3 : ℤ) ∣ 2 ^ S := by
    have := dvd_add h (dvd_pow_self (3 : ℤ) hK.ne'); simpa using this
  have := Int.prime_three.dvd_of_dvd_pow h3
  norm_num at this

/-- In `ZMod |D|` (coprime `K, S ≥ 1`) the common root `ℓ = 2^u 3^v` exists. -/
theorem exists_root {S K : ℕ} (hS : 0 < S) (hK : 0 < K) (hcop : Nat.Coprime S K) :
    ∃ l : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs, l ^ K = 2 ∧ l ^ S = 3 := by
  set n := ((2 : ℤ) ^ S - 3 ^ K).natAbs with hn
  have hD : (2 : ZMod n) ^ S = 3 ^ K := by
    have : (((2 : ℤ) ^ S - 3 ^ K : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr (Int.natAbs_dvd.mpr dvd_rfl)
    push_cast at this
    exact sub_eq_zero.mp this
  have u2 : IsUnit (2 : ZMod n) := by
    have := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr (odd_D hS))
    exact_mod_cast this
  have u3 : IsUnit (3 : ZMod n) := by
    have := (ZMod.isUnit_iff_coprime 3 n).mpr (coprime_three_D hK)
    exact_mod_cast this
  set a := Nat.gcdA S K
  set b := Nat.gcdB S K
  have hab : (S : ℤ) * a + K * b = 1 := by
    have := Nat.gcd_eq_gcd_ab S K; rw [hcop] at this; push_cast at this; linarith
  set U2 := u2.unit
  set U3 := u3.unit
  have hU : U2 ^ S = U3 ^ K := Units.ext (by push_cast; simpa [U2, U3] using hD)
  have hU' : U3 ^ (K : ℤ) = U2 ^ (S : ℤ) := by rw [zpow_natCast, zpow_natCast, hU]
  -- ℓ = 2^b 3^a: ℓ^K = 2^{bK + aS} = 2, ℓ^S = 3^{bK + aS} = 3
  have hLK : (U2 ^ b * U3 ^ a) ^ (K : ℤ) = U2 :=
    calc (U2 ^ b * U3 ^ a) ^ (K : ℤ) = U2 ^ (b * K) * (U3 ^ (K : ℤ)) ^ a := by
          rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm a]
      _ = U2 ^ (b * K) * U2 ^ ((S : ℤ) * a) := by rw [hU', ← zpow_mul]
      _ = U2 ^ ((S : ℤ) * a + K * b) := by rw [← zpow_add, add_comm, mul_comm b]
      _ = U2 := by rw [hab, zpow_one]
  have hLS : (U2 ^ b * U3 ^ a) ^ (S : ℤ) = U3 :=
    calc (U2 ^ b * U3 ^ a) ^ (S : ℤ) = (U2 ^ (S : ℤ)) ^ b * U3 ^ (a * S) := by
          rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm b]
      _ = U3 ^ ((K : ℤ) * b) * U3 ^ (a * S) := by rw [← hU', ← zpow_mul]
      _ = U3 ^ ((S : ℤ) * a + K * b) := by rw [← zpow_add, add_comm, mul_comm a]
      _ = U3 := by rw [hab, zpow_one]
  refine ⟨((U2 ^ b * U3 ^ a : (ZMod n)ˣ) : ZMod n), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hLK]; exact u2.unit_spec
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hLS]; exact u3.unit_spec

/-- **A T1 cycle forces `H_T1(ℓ) = 0` in `ZMod |D|`.** -/
theorem HT1_eq_zero_of_cycle {S K : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S))
    (hcop : Nat.Coprime S K) {x : ℕ} (hw : AffineWord (wordT1 S K) x x)
    (l : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) (h2 : l ^ K = 2) (h3 : l ^ S = 3) :
    aeval l HT1 = 0 := by
  have hK : 0 < K := by obtain ⟨_, _, _⟩ := hc; omega
  have hf := affineWord_formula hw
  rw [wordT1_sum hS hc, wordT1_length] at hf
  have hD : (2 : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) ^ S = 3 ^ K := by rw [← h2, ← h3, ← pow_mul, ← pow_mul, mul_comm]
  have hN : (wordNumerator (wordT1 S K) : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) = 0 := by
    have h := congrArg (Nat.cast : ℕ → ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) hf
    push_cast at h
    rw [hD] at h
    linear_combination -h
  have u3 : IsUnit (3 : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) := by
    have := (ZMod.isUnit_iff_coprime 3 _).mpr (coprime_three_D (S := S) hK)
    exact_mod_cast this
  have hk := key l hS hc hcop h2 h3
  rw [hN, mul_zero] at hk
  exact (u3.pow (K - 1)).mul_right_eq_zero.mp hk

/-! ## Stage 2: resultant divisibility -/

/-- A common root of `f, g ∈ ℤ[X]` in any commutative ring kills the (Sylvester) resultant. -/
theorem aeval_resultant_eq_zero {A : Type*} [CommRing A] (f g : ℤ[X]) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) (a : A)
    (hfa : aeval a f = 0) (hga : aeval a g = 0) : ((f.resultant g m n : ℤ) : A) = 0 := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg hmn
  have := congrArg (aeval a) e
  simp only [map_add, map_mul, hfa, hga, zero_mul, add_zero, eq_intCast, map_intCast] at this
  exact this.symm

/-- **Resultant divisibility.** If `D ∣ f(ℓ)` and `D ∣ g(ℓ)` then `D ∣ Res(f, g)`. -/
theorem dvd_resultant_of_dvd (f g : ℤ[X]) {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) (D l : ℤ) (hfl : D ∣ f.eval l)
    (hgl : D ∣ g.eval l) : D ∣ f.resultant g m n := by
  rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hfl hgl ⊢
  refine aeval_resultant_eq_zero f g hf hg hmn (l : ZMod D.natAbs) ?_ ?_
  · rw [aeval_def, eval₂_at_intCast]; simpa using hfl
  · rw [aeval_def, eval₂_at_intCast]; simpa using hgl

/-- The `ZMod` form: a common root in `ZMod |D|` gives `D ∣ Res(f, g)`. -/
theorem dvd_resultant_of_root (f g : ℤ[X]) {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) (D : ℤ) (l : ZMod D.natAbs)
    (hfl : aeval l f = 0) (hgl : aeval l g = 0) : D ∣ f.resultant g m n := by
  rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact aeval_resultant_eq_zero f g hf hg hmn l hfl hgl

/-- **T1 cycle ⇒ `D ∣ Res(H_T1, g)`** for any `g` vanishing at every common root
`ℓ^K = 2`, `ℓ^S = 3` of `ZMod |D|`. -/
theorem dvd_resultant_of_cycle_gen {S K : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S))
    (hcop : Nat.Coprime S K) {x : ℕ} (hw : AffineWord (wordT1 S K) x x) (g : ℤ[X]) {n : ℕ}
    (hg : g.natDegree ≤ n)
    (hgl : ∀ l : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs, l ^ K = 2 → l ^ S = 3 → aeval l g = 0) :
    (2 ^ S - 3 ^ K : ℤ) ∣ HT1.resultant g 11 n := by
  have hK : 0 < K := by obtain ⟨_, _, _⟩ := hc; omega
  obtain ⟨l, h2, h3⟩ := exists_root (by obtain ⟨_, _, _⟩ := hc; omega) hK hcop
  exact dvd_resultant_of_root HT1 g natDegree_HT1 hg (Or.inl (by norm_num)) _ l
    (HT1_eq_zero_of_cycle hS hc hcop hw l h2 h3) (hgl l h2 h3)

/-- Short relation, `aK = bS + m`: `3^b ℓ^m = 2^a`. -/
theorem dvd_resultant_of_cycle {S K a b m : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S))
    (hcop : Nat.Coprime S K) (hrel : a * K = b * S + m) {x : ℕ}
    (hw : AffineWord (wordT1 S K) x x) :
    (2 ^ S - 3 ^ K : ℤ) ∣ HT1.resultant (C (3 ^ b) * X ^ m - C (2 ^ a)) 11 m := by
  refine dvd_resultant_of_cycle_gen hS hc hcop hw _ (by compute_degree) fun l h2 h3 => ?_
  have : l ^ (a * K) = l ^ (b * S) * l ^ m := by rw [← pow_add, hrel]
  rw [mul_comm a, mul_comm b, pow_mul, pow_mul, h2, h3] at this
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  linear_combination -this

/-- Short relation, `bS = aK + m`: `2^a ℓ^m = 3^b`. -/
theorem dvd_resultant_of_cycle' {S K a b m : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S))
    (hcop : Nat.Coprime S K) (hrel : b * S = a * K + m) {x : ℕ}
    (hw : AffineWord (wordT1 S K) x x) :
    (2 ^ S - 3 ^ K : ℤ) ∣ HT1.resultant (C (2 ^ a) * X ^ m - C (3 ^ b)) 11 m := by
  refine dvd_resultant_of_cycle_gen hS hc hcop hw _ (by compute_degree) fun l h2 h3 => ?_
  have : l ^ (b * S) = l ^ (a * K) * l ^ m := by rw [← pow_add, hrel]
  rw [mul_comm a, mul_comm b, pow_mul, pow_mul, h2, h3] at this
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  linear_combination -this

/-- **Size exclusion.** If `0 < |Res(H_T1, 3^b x^m − 2^a)| < |D|` the T1 word is not a cycle. -/
theorem not_cycle_of_resultant {S K a b m : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S))
    (hcop : Nat.Coprime S K) (hrel : a * K = b * S + m)
    (hne : HT1.resultant (C (3 ^ b) * X ^ m - C (2 ^ a)) 11 m ≠ 0)
    (hlt : (HT1.resultant (C (3 ^ b) * X ^ m - C (2 ^ a)) 11 m).natAbs <
      ((2 : ℤ) ^ S - 3 ^ K).natAbs) (x : ℕ) :
    ¬ AffineWord (wordT1 S K) x x := fun hw =>
  hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_resultant_of_cycle hS hc hcop hrel hw) hlt)

/-! ## Stage 3: the shape `(306, 485)` by an explicit Bézout certificate -/

/-- `U·H_T1 + V·(243x^23 − 256) = N`, `N = Res(H_T1, 243x^23 − 256)/2^38`. -/
theorem bezout_306 {A : Type*} [CommRing A] (l : A) :
    ((-66831349704785724433498435221580400005359387) * l ^ 22 + (121306222965868404131907855416715684036011379) * l ^ 21 + (396881408892562899859180956927749044780121229) * l ^ 20 + (177815851794470907502343905096308623618597067) * l ^ 19 + (-113254043673340588039623028032262774457505345) * l ^ 18 + (253398284238411267358636582680820686963787440) * l ^ 17 + (30625065752556479830887267919966347848421648) * l ^ 16 + (120835114530550478437413617434123123767143688) * l ^ 15 + (75330779804547137737783736978366981667433260) * l ^ 14 + (-14025530385725542734370771227191540211600588) * l ^ 13 + (-76943705232305775606962474354795526931944660) * l ^ 12 + (220512420963674900718993896718915320368862160) * l ^ 11 + (71625639170969572868152987462558620036331824) * l ^ 10 + (-32835261305850928610806708195594443090941232) * l ^ 9 + (-68541155081327223991494678615277782585912048) * l ^ 8 + (116810754077054232651038643223517725730363952) * l ^ 7 + (78614772892141522031348775970175162508235824) * l ^ 6 + (15004919985227336131042349563460885864350080) * l ^ 5 + (-86316057318084553499211809869743899535851136) * l ^ 4 + (73275369574381997867636722252096991442117120) * l ^ 3 + (255700577254562289490164803905495161144212928) * l ^ 2 + (133770519992199898213236163395006608480272704) * l ^ 1 + (-223898342029584284044580956943974843054252608) * l ^ 0) * aeval l HT1 + ((-2200209043778953890814763299475897942563272) * l ^ 10 + (3993620509164391905577213347052368198716424) * l ^ 9 + (13066054613746926744335175536716017935148024) * l ^ 8 + (5854019812163651275797330208931971147937352) * l ^ 7 + (-5378684969610860291843517841924216443177774) * l ^ 6 + (15462937684256322757872495153376813168752093) * l ^ 5 + (3319735122995074797627843842285966217810411) * l ^ 4 + (-13930017731435919464635203712315867242017331) * l ^ 3 + (-11985964558807607319851475183070085678634981) * l ^ 2 + (-6270493124634370228745445159140934772512783) * l ^ 1 + (-42871922765373655944768920376272979255687532) * l ^ 0) * (243 * l ^ 23 - 256) = 13661992332290667330395815099653580806107039488 := by
  rw [aeval_HT1]; ring

set_option exponentiation.threshold 600 in
/-- **At `(K, S) = (306, 485)` the T1 word is not a cycle** (anchored resultant, relation (8,5)). -/
theorem not_cycle_306 (x : ℕ) : ¬ AffineWord (wordT1 485 306) x x := by
  intro hw
  have hc : Crit 306 (2 * 306 - 485) := by unfold Crit; norm_num
  have hcop : Nat.Coprime 485 306 := by norm_num
  obtain ⟨l, h2, h3⟩ := exists_root (S := 485) (K := 306) (by norm_num) (by norm_num) hcop
  have hH := HT1_eq_zero_of_cycle (by norm_num) hc hcop hw l h2 h3
  have hg : 243 * l ^ 23 - 256 = 0 := by
    have : l ^ (306 * 8) = l ^ (485 * 5) * l ^ 23 := by rw [← pow_add]
    rw [pow_mul, pow_mul, h2, h3] at this
    linear_combination -this
  have hN := bezout_306 l
  rw [hH, hg, mul_zero, mul_zero, add_zero] at hN
  have hdvd : (2 ^ 485 - 3 ^ 306 : ℤ) ∣ 13661992332290667330395815099653580806107039488 := by
    rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hN.symm
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by norm_num)
  norm_num at this

end CollatzConjecture.AnchoredResultant

#print axioms CollatzConjecture.AnchoredResultant.dvd_resultant_of_cycle
#print axioms CollatzConjecture.AnchoredResultant.not_cycle_of_resultant
#print axioms CollatzConjecture.AnchoredResultant.dvd_resultant_of_dvd
#print axioms CollatzConjecture.AnchoredResultant.not_cycle_306
#print axioms CollatzConjecture.AnchoredResultant.dvd_resultant_of_cycle'
#print axioms CollatzConjecture.AnchoredResultant.key
#print axioms CollatzConjecture.AnchoredResultant.anchor_eq
#print axioms CollatzConjecture.AnchoredResultant.exists_root
#print axioms CollatzConjecture.AnchoredResultant.HT1_eq_zero_of_cycle
#print axioms CollatzConjecture.AnchoredResultant.aeval_resultant_eq_zero
