import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.TriplingFreePhase

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000

private theorem blockedPhase_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem blockedPhase_equal {P : ℕ → Prop} {a b : ℕ} (h : a = b) : P a ↔ P b := by
  subst b
  exact Iff.rfl

private theorem blockedPhase_shifted {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n m a b : ℕ} (hm : 0 < m) (ha : a = 2 ^ n * m) (hb : b = 3 ^ n * m) :
    P (a - 1) ↔ P (b - 1) := by
  subst a
  subst b
  exact blockedPhase_label hp (adaptive_odd_shift n m hm)

private theorem blockedPhase_mulMod (n : ℕ) : (81 * n) % 4 = n % 4 := by omega

private theorem blockedPhase_mulCross (a b c d : ℕ) : (a * b) * (c * d) = (b * c) * (a * d) := by
  ring

private theorem blockedPhase_powScaled (p h l u : ℕ) : p ^ (h + l) * u = p ^ l * (p ^ h * u) :=
  (congrArg (· * u) (pow_add p h l)).trans
    ((Nat.mul_assoc _ _ _).trans (Nat.mul_left_comm _ _ _))

private theorem blockedPhase_signed {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (l a j h t : ℕ) (ht : 0 < t) (ha : a ≤ 2 ^ l)
    (hstep : shortcutStep^[l] (2 ^ l - a) = 3 ^ j - 1)
    (hslope : shortcutSlope l (2 ^ l - a) = 3 ^ j) :
    P (2 ^ l * (2 ^ h * t) - a) ↔ P (3 ^ j * (3 ^ h * t) - 1) := by
  have hv : 0 < 2 ^ h * t := by positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hsrc : 2 ^ l * (2 ^ h * t) - a = (2 ^ l - a) + 2 ^ l * k := by
    rw [hk, Nat.mul_succ]
    omega
  have hopen : shortcutStep^[l] (2 ^ l * (2 ^ h * t) - a) = 2 ^ h * (3 ^ j * t) - 1 := by
    rw [hsrc, shortcutIterate_add_pow, hstep, hslope,
      show 2 ^ h * (3 ^ j * t) = (3 : ℕ) ^ j * (2 ^ h * t) by ring, hk, Nat.mul_succ]
    have hs : 0 < (3 : ℕ) ^ j := by positivity
    omega
  rw [show (3 : ℕ) ^ j * (3 ^ h * t) = 3 ^ h * (3 ^ j * t) by ac_rfl]
  exact (blockedPhase_label hp hopen).trans
    (blockedPhase_label hp (adaptive_odd_shift h (3 ^ j * t) (by positivity)))

private theorem blockedPhase_scaled {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (l a j h u t f m : ℕ) (hu : 0 < u) (ht : 0 < t)
    (hf : f = 2 ^ l * t) (hm : m = 3 ^ j * t) (ha : a ≤ 2 ^ l)
    (hstep : shortcutStep^[l] (2 ^ l - a) = 3 ^ j - 1)
    (hslope : shortcutSlope l (2 ^ l - a) = 3 ^ j) :
    P (f * (2 ^ h * u) - a) ↔ P (m * (3 ^ h * u) - 1) := by
  rw [hf, hm, show (2 : ℕ) ^ l * t * (2 ^ h * u) = 2 ^ l * (2 ^ h * (t * u)) by ac_rfl,
    show (3 : ℕ) ^ j * t * (3 ^ h * u) = 3 ^ j * (3 ^ h * (t * u)) by ac_rfl]
  exact blockedPhase_signed hp l a j h (t * u) (Nat.mul_pos ht hu) ha hstep hslope

private theorem blockedPhase_mod (m a s k : ℕ) (hs : s % m = 0) :
    (a + s * k) % m = a % m := by
  have hp : (s * k) % m = 0 := by rw [Nat.mul_mod, hs, zero_mul, Nat.zero_mod]
  rw [Nat.add_mod, hp, add_zero, Nat.mod_mod]

private theorem blockedPhase_Q_sub (n a : ℕ) : 9 * (n - a) - 1 = 9 * n - (9 * a + 1) := by
  omega

private theorem blockedPhase_avoid {n d m r : ℕ} (hd : d ∣ m)
    (hne : n % d ≠ r % d) : n % m ≠ r := by
  intro h
  apply hne
  rw [← Nat.mod_mod_of_dvd n hd, h]

private theorem blockedPhase_pair {b c : ℕ} (h : 3 * b + 1 = 4 * c) :
    shortcutStep^[2] b = c ∧ shortcutStep^[2] (9 * b - 1) = 3 * c - 1 := by
  let k := b / 4
  have hbform : b = 1 + 4 * k := by dsimp [k]; omega
  constructor
  · rw [show b = 1 + 2 ^ 2 * k by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    omega
  · rw [show 9 * b - 1 = 8 + 2 ^ 2 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 8 = 2 by decide, show shortcutSlope 2 8 = 1 by decide]
    omega

private theorem blockedPhase_helperWeight {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (hb : n % 32 = 8 ∨ n % 32 = 21) (ht : n % 81 = 46)
    (hf : n % 4 ≠ 1 ∨ (3 * n + 1) % 512 = 128) : W n ≤ n := by
  have h16 : n % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd n (show 16 ∣ 32 by decide)]
    rcases hb with h | h <;> rw [h] <;> decide
  have h0 : n % 1099511627776 ≠ 0 := by
    apply blockedPhase_avoid (d := 32) (by decide)
    rcases hb with h | h <;> rw [h] <;> decide
  have h1 : n % 1099511627776 ≠ 1099511627775 := by
    apply blockedPhase_avoid (d := 32) (by decide)
    rcases hb with h | h <;> rw [h] <;> decide
  have h8 : n % 1099511627776 ≠ 1099511627768 := by
    apply blockedPhase_avoid (d := 32) (by decide)
    rcases hb with h | h <;> rw [h] <;> decide
  have h17 : n % 1099511627776 ≠ 1099511627759 := by
    apply blockedPhase_avoid (d := 32) (by decide)
    rcases hb with h | h <;> rw [h] <;> decide
  have h8192 : n % 8192 ≠ 2031 := by
    apply blockedPhase_avoid (d := 32) (by decide)
    rcases hb with h | h <;> rw [h] <;> decide
  have h262144 : n % 262144 ≠ 194543 := by
    apply blockedPhase_avoid (d := 32) (by decide)
    rcases hb with h | h <;> rw [h] <;> decide
  have hnearOne : n % 4782969 ≠ 1 := blockedPhase_avoid (d := 81) (by decide) (by rw [ht]; decide)
  have hnearMinusSeventeen : n % 4782969 ≠ 4782952 :=
    blockedPhase_avoid (d := 81) (by decide) (by rw [ht]; decide)
  apply hw.2.2 n _ hf h262144
  simp [extendedTriplingWeight, h8192, h16, hnearOne, hnearMinusSeventeen, h17, h8, h1, h0]

private theorem blockedPhase_helperResidues {c w : ℕ} (hcw : c = 64 * w)
    (hw : 0 < w) (hc27 : c % 27 = 1) :
    let d := 36864 * c - 1016
    let e := 1152 * c - 1835
    d % 32 = 8 ∧ e % 32 = 21 ∧ d % 81 = 46 ∧ e % 81 = 46 ∧ (3 * e + 1) % 512 = 128 := by
  let d := 36864 * c - 1016
  let e := 1152 * c - 1835
  let k := w - 1
  let j := c / 27 - 1
  have hct : c = 28 + 27 * j := by
    dsimp only [j]
    have hc := Nat.mod_add_div c 27
    rw [hc27] at hc
    omega
  have hd0 : d = 2358280 + 2359296 * k := by dsimp only [d, k]; omega
  have he0 : e = 71893 + 73728 * k := by dsimp only [e, k]; omega
  have hd1 : d = 1031176 + 995328 * j := by dsimp only [d]; omega
  have he1 : e = 30421 + 31104 * j := by dsimp only [e]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change d % 32 = 8
    rw [hd0, blockedPhase_mod 32 2358280 2359296 k (by decide)]
  · change e % 32 = 21
    rw [he0, blockedPhase_mod 32 71893 73728 k (by decide)]
  · change d % 81 = 46
    rw [hd1, blockedPhase_mod 81 1031176 995328 j (by decide)]
  · change e % 81 = 46
    rw [he1, blockedPhase_mod 81 30421 31104 j (by decide)]
  · change (3 * e + 1) % 512 = 128
    rw [he0, show 3 * (71893 + 73728 * k) + 1 = 215680 + 221184 * k by ring,
      blockedPhase_mod 512 215680 221184 k (by decide)]

set_option maxHeartbeats 1000000 in
private theorem blockedPhase_payments {P : ℕ → Prop} {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) {b c w : ℕ}
    (hb9 : b % 9 = 1) (hbc : 3 * b + 1 = 4 * c) (hcw : c = 64 * w)
    (hwpos : 0 < w) (hprice : 1048576 * b ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let d := 36864 * c - 1016
    let e := 1152 * c - 1835
    (P w ↔ P (9 * w - 1)) ∧ (P d ↔ P (9 * d - 1)) ∧ (P e ↔ P (9 * e - 1)) := by
  let d := 36864 * c - 1016
  let e := 1152 * c - 1835
  have hc27 : c % 27 = 1 := by omega
  have hwcmp : P w ↔ P (9 * w - 1) := by
    apply hbelow w hwpos (by omega)
    exact lt_of_le_of_lt (hw.2.1 w) (lt_of_lt_of_le (by omega) hprice)
  have hdpos : 0 < d := by dsimp only [d]; omega
  have hepos : 0 < e := by dsimp only [e]; omega
  have hdsize : d < 1048576 * b := by dsimp only [d]; omega
  have hesize : e < 1048576 * b := by dsimp only [e]; omega
  obtain ⟨hd32, he32, hd81, he81, heguard⟩ := blockedPhase_helperResidues hcw hwpos hc27
  change d % 32 = 8 at hd32
  change e % 32 = 21 at he32
  change d % 81 = 46 at hd81
  change e % 81 = 46 at he81
  change (3 * e + 1) % 512 = 128 at heguard
  have hdguard : d % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd d (show 4 ∣ 32 by decide), hd32]
    decide
  have hd9 : d % 9 = 1 := by rw [← Nat.mod_mod_of_dvd d (show 9 ∣ 81 by decide), hd81]
  have he9 : e % 9 = 1 := by rw [← Nat.mod_mod_of_dvd e (show 9 ∣ 81 by decide), he81]
  have hdcmp : P d ↔ P (9 * d - 1) := hbelow d hdpos hd9
    (lt_of_le_of_lt (blockedPhase_helperWeight hw (Or.inl hd32) hd81 (Or.inl hdguard))
      (lt_of_lt_of_le hdsize hprice))
  have hecmp : P e ↔ P (9 * e - 1) := hbelow e hepos he9
    (lt_of_le_of_lt (blockedPhase_helperWeight hw (Or.inr he32) he81 (Or.inr heguard))
      (lt_of_lt_of_le hesize hprice))
  exact ⟨hwcmp, hdcmp, hecmp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem blockedPhase_bridges {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h u : ℕ) (hu : 0 < u) :
    let v := (2 : ℕ) ^ h * u
    let z := (3 : ℕ) ^ h * u
    let c := 68719476736 * v
    let d := 36864 * c - 1016
    let e := 1152 * c - 1835
    (P d ↔ P (3 ^ 36 * z - 1)) ∧ (P (9 * d - 1) ↔ P (3 ^ 26 * z - 1)) ∧
    (P e ↔ P (3 ^ 33 * z - 1)) ∧ (P (9 * e - 1) ↔ P (3 ^ 26 * z - 1)) := by
  let v := (2 : ℕ) ^ h * u
  let z := (3 : ℕ) ^ h * u
  let c := 68719476736 * v
  let d := 36864 * c - 1016
  let e := 1152 * c - 1835
  change (P d ↔ P (3 ^ 36 * z - 1)) ∧ (P (9 * d - 1) ↔ P (3 ^ 26 * z - 1)) ∧
    (P e ↔ P (3 ^ 33 * z - 1)) ∧ (P (9 * e - 1) ↔ P (3 ^ 26 * z - 1))
  have hqd : 9 * d - 1 = (9 * 36864 * 68719476736) * v - 9145 := by
    simp only [d, c, blockedPhase_Q_sub, Nat.mul_assoc, show 9 * 1016 + 1 = 9145 by decide]
  have hqe : 9 * e - 1 = (9 * 1152 * 68719476736) * v - 16516 := by
    simp only [e, c, blockedPhase_Q_sub, Nat.mul_assoc, show 9 * 1835 + 1 = 16516 by decide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [d, c, v, z, Nat.mul_assoc] using
      (blockedPhase_scaled hp 48 1016 34 h u 9 (36864 * 68719476736) (3 ^ 36) hu
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
        (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff]))
  · rw [hqd]
    exact blockedPhase_scaled hp 48 9145 22 h u 81 (9 * 36864 * 68719476736) (3 ^ 26) hu
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  · simpa only [e, c, v, z, Nat.mul_assoc] using
      (blockedPhase_scaled hp 43 1835 31 h u 9 (1152 * 68719476736) (3 ^ 33) hu
        (by decide) (by decide) (by decide) (by decide)
        (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
        (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff]))
  · rw [hqe]
    exact blockedPhase_scaled hp 43 16516 22 h u 81 (9 * 1152 * 68719476736) (3 ^ 26) hu
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])

set_option maxHeartbeats 2000000 in
/-- The blocked phase after a deep lower return uses two signed phase changes
and one comparison at a sixty-fourth of the lower return. -/
theorem triplingAgreement_of_deepBlockedPhase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b h u : ℕ}
    (hb9 : b % 9 = 1) (hshape : 3 * b + 1 = 4 * (2 ^ (h + 36) * u)) (hu : Odd u)
    (hphase : (3 ^ (h + 36) * u) % 4 = 3) (hprice : 1048576 * b ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let v := (2 : ℕ) ^ h * u
  let z := (3 : ℕ) ^ h * u
  let c := 68719476736 * v
  let w := 1073741824 * v
  let d := 36864 * c - 1016
  let e := 1152 * c - 1835
  have hc : 2 ^ (h + 36) * u = c := (blockedPhase_powScaled 2 h 36 u).trans
    (congrArg (· * v) (by decide : (2 : ℕ) ^ 36 = 68719476736))
  have hw' : 2 ^ (h + 30) * u = w := (blockedPhase_powScaled 2 h 30 u).trans
    (congrArg (· * v) (by decide : (2 : ℕ) ^ 30 = 1073741824))
  have hcw : c = 64 * w := by
    calc
      c = (64 * 1073741824) * v := by rfl
      _ = 64 * w := Nat.mul_assoc _ _ _
  have hbc : 3 * b + 1 = 4 * c := by rw [hc] at hshape; exact hshape
  have hwpos : 0 < w := by dsimp only [w, v]; have := hu.pos; positivity
  obtain ⟨hwcmp, hdcmp, hecmp⟩ := blockedPhase_payments hw hb9 hbc hcw hwpos hprice hbelow
  obtain ⟨hd₀, hd₁, he₀, he₁⟩ := blockedPhase_bridges hp h u hu.pos
  obtain ⟨hlo, hhi⟩ := blockedPhase_pair hbc
  have hz : (3 : ℕ) ^ (h + 36) * u = 3 ^ 36 * z := blockedPhase_powScaled 3 h 36 u
  have hz32 : (3 : ℕ) ^ (h + 30) * (9 * u) = 3 ^ 32 * z := by
    calc
      _ = ((3 : ℕ) ^ h * 3 ^ 30) * (9 * u) := congrArg (· * (9 * u)) (pow_add 3 h 30)
      _ = (3 ^ 30 * 9) * z := blockedPhase_mulCross _ _ _ _
      _ = _ := congrArg (· * z) (by decide)
  have hqwa : 9 * w = 2 ^ (h + 30) * (9 * u) := by
    calc
      _ = 9 * (2 ^ (h + 30) * u) := congrArg (9 * ·) hw'.symm
      _ = _ := Nat.mul_left_comm _ _ _
  have hqw : P (9 * w - 1) ↔ P (3 ^ 32 * z - 1) :=
    blockedPhase_shifted hp (n := h + 30) (Nat.mul_pos (by decide : 0 < (9 : ℕ)) hu.pos) hqwa hz32.symm
  have hphaseHi : ((3 : ℕ) ^ 36 * z) % 4 = 3 := (congrArg (· % 4) hz).symm.trans hphase
  have hzLo : (3 : ℕ) ^ 36 * z = 81 * (3 ^ 32 * z) := by
    calc
      _ = (81 * (3 : ℕ) ^ 32) * z := congrArg (· * z) (by decide)
      _ = _ := Nat.mul_assoc _ _ _
  have hphaseLo : ((3 : ℕ) ^ 32 * z) % 4 = 3 := (blockedPhase_mulMod (3 ^ 32 * z)).symm.trans
    ((congrArg (· % 4) hzLo).symm.trans hphaseHi)
  have hzNext : 3 * ((3 : ℕ) ^ 32 * z) = 3 ^ 33 * z := by
    calc
      _ = (3 * (3 : ℕ) ^ 32) * z := (Nat.mul_assoc _ _ _).symm
      _ = _ := congrArg (· * z) (by decide)
  have hfree : P (3 ^ 32 * z - 1) ↔ P (3 ^ 33 * z - 1) :=
    (adaptive_free_phase hp hphaseLo).trans (blockedPhase_equal (congrArg (· - 1) hzNext))
  have hqa : 3 * c = 2 ^ (h + 36) * (3 * u) := by
    calc
      _ = 3 * (2 ^ (h + 36) * u) := congrArg (3 * ·) hc.symm
      _ = _ := Nat.mul_left_comm _ _ _
  have hqb : 3 * (3 ^ 36 * z) = 3 ^ (h + 36) * (3 * u) := by
    calc
      _ = 3 * (3 ^ (h + 36) * u) := congrArg (3 * ·) hz.symm
      _ = _ := Nat.mul_left_comm _ _ _
  have hupper : P (3 * c - 1) ↔ P (3 * (3 ^ 36 * z) - 1) :=
    blockedPhase_shifted hp (n := h + 36) (Nat.mul_pos (by decide : 0 < (3 : ℕ)) hu.pos) hqa hqb
  have hcu : shortcutStep^[h + 36] c = u :=
    (congrArg (shortcutStep^[h + 36]) hc.symm).trans (shortcutFork_halvings (h + 36) u)
  have hwu : shortcutStep^[h + 30] w = u :=
    (congrArg (shortcutStep^[h + 30]) hw'.symm).trans (shortcutFork_halvings (h + 30) u)
  calc
    P b ↔ P c := blockedPhase_label hp hlo
    _ ↔ P u := blockedPhase_label hp hcu
    _ ↔ P w := (blockedPhase_label hp hwu).symm
    _ ↔ P (9 * w - 1) := hwcmp
    _ ↔ P (3 ^ 32 * z - 1) := hqw
    _ ↔ P (3 ^ 33 * z - 1) := hfree
    _ ↔ P e := he₀.symm
    _ ↔ P (9 * e - 1) := hecmp
    _ ↔ P (3 ^ 26 * z - 1) := he₁
    _ ↔ P (9 * d - 1) := hd₁.symm
    _ ↔ P d := hdcmp.symm
    _ ↔ P (3 ^ 36 * z - 1) := hd₀
    _ ↔ P (3 * (3 ^ 36 * z) - 1) := adaptive_free_phase hp hphaseHi
    _ ↔ P (3 * c - 1) := hupper.symm
    _ ↔ P (9 * b - 1) := (blockedPhase_label hp hhi).symm

private theorem blockedPhase_modFour {b : ℕ} (h : (3 * b + 1) % 4 = 0) : b % 4 = 1 := by
  omega

/-- The deep lower-return charge avoids both residue tests used to protect earlier helpers. -/
theorem triplingDeepReturn_guard_residues {b : ℕ} (h : 274877906944 ∣ 3 * b + 1) :
    b % 4 = 1 ∧ (3 * b + 1) % 512 = 0 := by
  have hm4 := Nat.mod_eq_zero_of_dvd ((by decide : (4 : ℕ) ∣ 274877906944).trans h)
  have hm512 := Nat.mod_eq_zero_of_dvd ((by decide : (512 : ℕ) ∣ 274877906944).trans h)
  exact ⟨blockedPhase_modFour hm4, hm512⟩

/-- A full-budget charge at a deep lower return preserves the rank requirements of the earlier charts. -/
theorem triplingDeepReturn_weight_compatible {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) :
    TriplingRaisedWeightCompatible (fun b => if 274877906944 ∣ 3 * b + 1 then 1048576 * b else W b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    dsimp only
    split_ifs
    · exact (hw.1 b).trans (hw.2.1 b)
    · exact hw.1 b
  · intro b
    dsimp only
    split_ifs
    · exact le_rfl
    · exact hw.2.1 b
  · intro b he hf hx
    have hguard : ¬ (274877906944 ∣ 3 * b + 1) := by
      intro h
      obtain ⟨h4, h512⟩ := triplingDeepReturn_guard_residues h
      rcases hf with h | h
      · exact h h4
      · exact (by decide : (0 : ℕ) ≠ 128) (h512.symm.trans h)
    dsimp only
    rw [ite_eq_right hguard]
    exact hw.2.2 b he hf hx

private theorem blockedPhase_gt_one {b : ℕ} (h : 274877906944 ≤ 3 * b + 1) : 1 < b := by
  omega

/-- Both phases of the deep lower return descend once the base receives the full budget. -/
theorem triplingAgreement_of_deepPositiveReturn {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hb9 : b % 9 = 1) (hdeep : 274877906944 ∣ 3 * b + 1) (hprice : 1048576 * b ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have hb := blockedPhase_gt_one (Nat.le_of_dvd (by positivity) hdeep)
  let c := (3 * b + 1) / 4
  have hform : 3 * b + 1 = 4 * c := by
    have hmod : (3 * b + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd
      ((by decide : (4 : ℕ) ∣ 274877906944).trans hdeep)
    have hsplit := Nat.mod_add_div (3 * b + 1) 4
    rw [hmod, zero_add] at hsplit
    exact hsplit.symm
  obtain ⟨hc, hc9, hsmall⟩ := triplingFreePhase_smallerBase hb hb9 hform
  have hcdeep : (2 : ℕ) ^ 36 ∣ c := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < (4 : ℕ) by decide)
    rw [← hform, show 4 * (2 : ℕ) ^ 36 = 274877906944 by decide]
    exact hdeep
  obtain ⟨g, u, hcu, hu⟩ := adaptive_exists_odd_part c hc
  have hshape : 3 * b + 1 = 4 * (2 ^ g * u) := by rw [← hcu]; exact hform
  have hphase : (3 ^ g * u) % 4 = 1 ∨ (3 ^ g * u) % 4 = 3 := by
    have hodd : Odd ((3 : ℕ) ^ g * u) := ((by decide : Odd (3 : ℕ)).pow).mul hu
    have ho := Nat.odd_iff.mp hodd
    omega
  rcases hphase with hfree | hblocked
  · have hcmp : P c ↔ P (9 * c - 1) := by
      exact hbelow c hc hc9 (lt_of_le_of_lt (hw.2.1 c)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsmall (by decide)) hprice))
    rw [hcu] at hcmp
    exact triplingAgreement_of_freePhase hp hshape hu hfree hcmp
  · have hg : 36 ≤ g := by
      by_contra! hlt
      exact (adaptive_not_dvd_of_short hlt hu) (hcu ▸ hcdeep)
    obtain ⟨h, rfl⟩ : ∃ h : ℕ, g = h + 36 := ⟨g - 36, (Nat.sub_add_cancel hg).symm⟩
    exact triplingAgreement_of_deepBlockedPhase hp hw hb9 hshape hu hblocked hprice hbelow

#print axioms triplingAgreement_of_deepBlockedPhase
#print axioms triplingDeepReturn_guard_residues
#print axioms triplingDeepReturn_weight_compatible
#print axioms triplingAgreement_of_deepPositiveReturn

end CollatzConjecture
