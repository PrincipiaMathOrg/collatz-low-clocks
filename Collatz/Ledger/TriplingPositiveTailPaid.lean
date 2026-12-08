import Collatz.Ledger.TriplingUpperPrefixRun

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option exponentiation.threshold 300

private theorem paidTail_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x z : ℕ} (h : shortcutStep^[n] x = z) : P x ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A certified positive seed for a signed rational reference that lands at minus one. -/
structure TriplingRationalPhaseLanding (M A : ℕ) where
  clock : ℕ
  excess : ℕ
  seed : ℕ
  offset : ℤ
  seed_lt : seed < 2 ^ clock
  residue : (3 : ℤ) ^ M * seed + A = 2 ^ clock * offset
  destination : (shortcutStep^[clock] seed : ℤ) = 3 ^ excess * offset - 1
  slope : shortcutSlope clock seed = 3 ^ (M + excess)

/-- Lift the certified rational word, then complete its actual odd run. -/
theorem triplingRationalPhase_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {M A h v c : ℕ} (profile : TriplingRationalPhaseLanding M A) (hh : profile.clock ≤ h)
    (hv : 0 < v) (hdata : (3 : ℤ) ^ M * c + A = 2 ^ h * v) :
    P c ↔ P (3 ^ (h - profile.clock + profile.excess) * v - 1) := by
  let t := profile.clock
  let H := h - t
  have hpow : (2 : ℤ) ^ h = 2 ^ t * 2 ^ H := by
    rw [← pow_add, Nat.add_sub_of_le hh]
  have hs : (3 : ℤ) ^ M * c + A = 2 ^ t * (2 ^ H * v) := by
    rw [← mul_assoc, ← hpow]
    exact hdata
  have hd : (2 : ℤ) ^ t ∣ (3 : ℤ) ^ M * c - (3 : ℤ) ^ M * profile.seed := by
    refine ⟨2 ^ H * v - profile.offset, ?_⟩
    calc
      _ = ((3 : ℤ) ^ M * c + A) - ((3 : ℤ) ^ M * profile.seed + A) := by ring
      _ = _ := by rw [hs, profile.residue]; ring
  have hm : Nat.ModEq (2 ^ t) (3 ^ M * profile.seed) (3 ^ M * c) := by
    have hi : Int.ModEq (2 ^ t) ((3 : ℤ) ^ M * profile.seed) ((3 : ℤ) ^ M * c) :=
      Int.modEq_iff_dvd.mpr hd
    exact_mod_cast hi
  have hcop : Nat.Coprime (2 ^ t) (3 ^ M) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hres := hm.cancel_left_of_coprime hcop
  change profile.seed % 2 ^ t = c % 2 ^ t at hres
  rw [Nat.mod_eq_of_lt profile.seed_lt] at hres
  let q := c / 2 ^ t
  have hrep : c = profile.seed + 2 ^ t * q := by
    simpa [q, ← hres] using (Nat.mod_add_div c (2 ^ t)).symm
  have hcast : (c : ℤ) = profile.seed + 2 ^ t * q := by exact_mod_cast hrep
  have hscaled : (2 : ℤ) ^ t * (profile.offset + 3 ^ M * q) = 2 ^ t * (2 ^ H * v) := by
    calc
      _ = ((3 : ℤ) ^ M * profile.seed + A) + 3 ^ M * (2 ^ t * q) := by
        rw [profile.residue]
        ring
      _ = (3 : ℤ) ^ M * c + A := by rw [hcast]; ring
      _ = _ := hs
  have heq : profile.offset + (3 : ℤ) ^ M * q = 2 ^ H * v :=
    mul_left_cancel₀ (by positivity : (2 : ℤ) ^ t ≠ 0) hscaled
  have hNat : shortcutStep^[t] c = shortcutStep^[t] profile.seed + 3 ^ (M + profile.excess) * q := by
    rw [hrep, shortcutIterate_add_pow, profile.slope]
  have hInt : (shortcutStep^[t] c : ℤ) = 2 ^ H * (3 ^ profile.excess * v) - 1 := calc
    _ = (shortcutStep^[t] profile.seed : ℤ) + 3 ^ (M + profile.excess) * q := by exact_mod_cast hNat
    _ = 3 ^ profile.excess * (profile.offset + 3 ^ M * q) - 1 := by
      rw [profile.destination, pow_add]
      ring
    _ = _ := by rw [heq]; ring
  have hpos : 0 < (2 : ℕ) ^ H * (3 ^ profile.excess * v) := by positivity
  have harr : shortcutStep^[t] c = 2 ^ H * (3 ^ profile.excess * v) - 1 := by
    apply Int.ofNat.inj
    change (shortcutStep^[t] c : ℤ) = ↑(2 ^ H * (3 ^ profile.excess * v) - 1 : ℕ)
    rw [Int.ofNat_sub hpos]
    push_cast
    exact hInt
  have horbit := adaptive_odd_shift H (3 ^ profile.excess * v) (by positivity)
  rw [show 3 ^ H * (3 ^ profile.excess * v) = 3 ^ (H + profile.excess) * v by
    rw [pow_add, mul_assoc]] at horbit
  exact (paidTail_label hp harr).trans (paidTail_label hp horbit)

/-- A strictly cheaper admissible rational lift pays for the two signed phases in the ordinary comparison order. -/
theorem triplingAgreement_of_rationalPhaseBridge {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} {b c h M A v : ℕ}
    (lp : TriplingRationalPhaseLanding M A) (rp : TriplingRationalPhaseLanding M (9 * A + 3 ^ M))
    (hl : lp.clock ≤ h) (hr : rp.clock ≤ h) (hv : 0 < v)
    (hdata : (3 : ℤ) ^ M * c + A = 2 ^ h * v)
    (hc : 0 < c) (h9 : c % 9 = 1) (hcheap : W c < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (h - lp.clock + lp.excess) * v - 1) ↔
      P (3 ^ (h - rp.clock + rp.excess + 2) * v - 1) := by
  have hu : ((9 * c - 1 : ℕ) : ℤ) = 9 * (c : ℤ) - 1 := by
    rw [Int.ofNat_sub (by omega)]
    push_cast
    ring
  have hd : (3 : ℤ) ^ M * (9 * c - 1 : ℕ) + ((9 * A + 3 ^ M : ℕ) : ℤ) = 2 ^ h * (9 * v) := calc
    _ = 9 * ((3 : ℤ) ^ M * c + A) := by rw [hu]; push_cast; ring
    _ = _ := by rw [hdata]; ring
  have h₁ := triplingRationalPhase_label hp lp hl hv hdata
  have h₂ := triplingRationalPhase_label hp rp hr (by positivity) hd
  rw [show 3 ^ (h - rp.clock + rp.excess) * (9 * v) =
    3 ^ (h - rp.clock + rp.excess + 2) * v by rw [pow_add]; ring] at h₂
  exact h₁.symm.trans ((hbelow c hc h9 hcheap).trans h₂)

private theorem paidTail_avoid {c m d r : ℕ} (hd : d ∣ m) (h : c % d ≠ r % d) :
    c % m ≠ r := by
  intro he
  apply h
  rw [← Nat.mod_mod_of_dvd c hd, he]

private theorem paidTail_protected {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {c : ℕ}
    (h4 : c % 4 ≠ 1) (h0 : c % 32 ≠ 0) (h31 : c % 32 ≠ 31)
    (h24 : c % 32 ≠ 24) (h15 : c % 32 ≠ 15) (h1 : c % 81 ≠ 1) (h64 : c % 81 ≠ 64) :
    W c ≤ c := by
  have h16 : c % 16 ≠ 1 := paidTail_avoid (by decide : 4 ∣ 16) h4
  have h8192 : c % 8192 ≠ 2031 := paidTail_avoid (by decide : 32 ∣ 8192) h15
  have h262144 : c % 262144 ≠ 194543 := paidTail_avoid (by decide : 32 ∣ 262144) h15
  have hZ : c % 1099511627776 ≠ 0 := paidTail_avoid (by decide : 32 ∣ 1099511627776) h0
  have hO : c % 1099511627776 ≠ 1099511627775 := paidTail_avoid (by decide : 32 ∣ 1099511627776) h31
  have hE : c % 1099511627776 ≠ 1099511627768 := paidTail_avoid (by decide : 32 ∣ 1099511627776) h24
  have hS : c % 1099511627776 ≠ 1099511627759 := paidTail_avoid (by decide : 32 ∣ 1099511627776) h15
  have hU : c % 4782969 ≠ 1 := paidTail_avoid (by decide : 81 ∣ 4782969) h1
  have hV : c % 4782969 ≠ 4782952 := paidTail_avoid (by decide : 81 ∣ 4782969) h64
  apply hw.2.2 c _ (Or.inl h4) h262144
  simp [extendedTriplingWeight, h16, h8192, hZ, hO, hE, hS, hU, hV]

private theorem paidTail_mod (m a s k : ℕ) (hs : s % m = 0) : (a + s * k) % m = a % m := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]

private theorem paidTail_g10_phases {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b j v : ℕ} (hb : b % 18432 = 5221) (hv : 0 < v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) :
    (P b ↔ P (3 ^ (j + 3) * v - 1)) ∧ (P (9 * b - 1) ↔ P (3 ^ (j + 2) * v - 1)) := by
  let k := b / 18432
  have hb' : b = 5221 + 18432 * k := by simpa only [k, hb] using (Nat.mod_add_div b 18432).symm
  have hS' : 2 ^ j * v = 46 + 162 * k := by rw [hb'] at hS; omega
  have hdL : shortcutStep^[10] b = 2 ^ j * (27 * v) - 1 := by
    rw [show (2 : ℕ) ^ j * (27 * v) = 27 * (2 ^ j * v) by ring, hS', hb',
      show 18432 * k = 2 ^ 10 * (18 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[10] 5221 = 1241 by decide, show shortcutSlope 10 5221 = 243 by decide]
    omega
  have hdR : shortcutStep^[10] (9 * b - 1) = 2 ^ j * (9 * v) - 1 := by
    rw [show (2 : ℕ) ^ j * (9 * v) = 9 * (2 ^ j * v) by ring, hS',
      show 9 * b - 1 = 46988 + 2 ^ 10 * (162 * k) by rw [hb']; omega,
      shortcutIterate_add_pow, show shortcutStep^[10] 46988 = 413 by decide,
      show shortcutSlope 10 46988 = 9 by decide]
    omega
  have hL := adaptive_odd_shift j (27 * v) (by positivity)
  have hR := adaptive_odd_shift j (9 * v) (by positivity)
  rw [show 3 ^ j * (27 * v) = 3 ^ (j + 3) * v by simp only [pow_add, mul_assoc, show (3 : ℕ) ^ 3 = 27 by decide]] at hL
  rw [show 3 ^ j * (9 * v) = 3 ^ (j + 2) * v by simp only [pow_add, mul_assoc, show (3 : ℕ) ^ 2 = 9 by decide]] at hR
  exact ⟨(paidTail_label hp hdL).trans (paidTail_label hp hL),
    (paidTail_label hp hdR).trans (paidTail_label hp hR)⟩

private theorem paidTail_freeNext {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {i v : ℕ} (h : ((3 : ℕ) ^ i * v) % 4 = 3) :
    P (3 ^ i * v - 1) ↔ P (3 ^ (i + 1) * v - 1) := by
  simpa only [pow_succ, mul_assoc, mul_left_comm] using adaptive_free_phase hp h


private abbrev PaidTailLinearPrice (B Q a s m : ℕ) : Prop :=
  0 < a ∧ a < B ∧ s ≤ Q ∧ a % 9 = 1 ∧ s % 9 = 0 ∧ s % 32 = 0 ∧
  a % 4 ≠ 1 ∧ a % 32 ≠ 0 ∧ a % 32 ≠ 31 ∧ a % 32 ≠ 24 ∧ a % 32 ≠ 15 ∧
  m ∣ 81 ∧ s % m = 0 ∧ a % m ≠ 1 % m ∧ a % m ≠ 64 % m

private theorem paidTail_linearBudget {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B Q a s m k b c : ℕ} (hb : b = B + Q * k) (hc : c = a + s * k)
    (h : PaidTailLinearPrice B Q a s m) : 0 < c ∧ c % 9 = 1 ∧ W c < W b := by
  obtain ⟨ha, hsize, hslope, ha9, hs9, hs32, h4, h0, h31, h24, h15, hm, hsm, h1, h64⟩ := h
  have hres32 : c % 32 = a % 32 := by rw [hc, paidTail_mod _ _ _ _ hs32]
  have hresm : c % m = a % m := by rw [hc, paidTail_mod _ _ _ _ hsm]
  have hres4 : c % 4 = a % 4 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 32), hres32, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 32)]
  have hwc : W c ≤ c := paidTail_protected hw
    (by rwa [hres4]) (by rwa [hres32]) (by rwa [hres32]) (by rwa [hres32]) (by rwa [hres32])
    (paidTail_avoid hm (by rwa [hresm])) (paidTail_avoid hm (by rwa [hresm]))
  have hcb : c < b := by
    rw [hc, hb]
    exact Nat.add_lt_add_of_lt_of_le hsize (Nat.mul_le_mul_right k hslope)
  exact ⟨by rw [hc]; omega, by rw [hc, paidTail_mod _ _ _ _ hs9, ha9],
    hwc.trans_lt (hcb.trans_le ((extendedTriplingWeight_ge b).trans (hw.1 b)))⟩

private theorem paidTail_affineShape {M A n h p S c v : ℕ} (hc : 3 ^ M * c + A = (2 : ℕ) ^ p * S)
    (hS : S = 2 ^ h * v) (hn : n = h + p) :
    (3 : ℤ) ^ M * c + A = 2 ^ n * v := by
  have he : 3 ^ M * c + A = (2 : ℕ) ^ n * v := by
    rw [hc, hS, hn, pow_add]
    ring
  exact_mod_cast he

private theorem paidTail_preceding {i v : ℕ}
    (h : ((3 : ℕ) ^ (i + 1) * v) % 4 = 1) : ((3 : ℕ) ^ i * v) % 4 = 3 := by
  rw [pow_succ, show 3 ^ i * 3 * v = 3 * (3 ^ i * v) by ring, Nat.mul_mod] at h
  omega

private theorem paidTail_following {i v : ℕ}
    (h : ((3 : ℕ) ^ i * v) % 4 = 1) : ((3 : ℕ) ^ (i + 1) * v) % 4 = 3 := by
  rw [pow_succ, show 3 ^ i * 3 * v = 3 * (3 ^ i * v) by ring, Nat.mul_mod, h]


private def G10alo : TriplingRationalPhaseLanding 1 26 :=
  ⟨6, 1, 34, 2, by decide, by decide, by decide, by decide⟩

private def G10ahi : TriplingRationalPhaseLanding 1 (9 * 26 + 3 ^ 1) :=
  ⟨11, 2, 1969, 3, by decide, by decide, by decide, by decide⟩

private def G10blo : TriplingRationalPhaseLanding 1 52 :=
  ⟨7, 1, 68, 2, by decide, by decide, by decide, by decide⟩

private def G10bhi : TriplingRationalPhaseLanding 1 (9 * 52 + 3 ^ 1) :=
  ⟨12, 2, 3939, 3, by decide, by decide, by decide, by decide⟩

private def G10clo : TriplingRationalPhaseLanding 1 28 :=
  ⟨6, 1, 12, 1, by decide, by decide, by decide, by decide⟩

private def G10chi : TriplingRationalPhaseLanding 1 (9 * 28 + 3 ^ 1) :=
  ⟨19, 7, 524203, 3, by decide, by decide, by decide, by decide⟩

private def G10dlo : TriplingRationalPhaseLanding 1 136 :=
  ⟨7, 0, 40, 2, by decide, by decide, by decide, by decide⟩

private def G10dhi : TriplingRationalPhaseLanding 1 (9 * 136 + 3 ^ 1) :=
  ⟨34, 15, 17179868775, 3, by decide, by decide, by decide, by decide⟩

private def G10elo : TriplingRationalPhaseLanding 0 77 :=
  ⟨11, 3, 1971, 1, by decide, by decide, by decide, by decide⟩

private def G10ehi : TriplingRationalPhaseLanding 0 (9 * 77 + 3 ^ 0) :=
  ⟨30, 13, 1073741130, 1, by decide, by decide, by decide, by decide⟩

private def G10flo : TriplingRationalPhaseLanding 4 425 :=
  ⟨10, 1, 551, 44, by decide, by decide, by decide, by decide⟩

private def G10fhi : TriplingRationalPhaseLanding 4 (9 * 425 + 3 ^ 4) :=
  ⟨15, 2, 25438, 63, by decide, by decide, by decide, by decide⟩

private theorem paidTail_liftTen {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b j v : ℕ}
    (hb : b % 55296 = 5221) (hj : 11 ≤ j) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v))
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let k := b / 55296
  have hb' : b = 5221 + 55296 * k := by
    simpa only [k, hb] using (Nat.mod_add_div b 55296).symm
  have hS' : 2 ^ j * v = 46 + 486 * k := by rw [hb'] at hS; omega
  have hparent : b % 18432 = 5221 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 18432 ∣ 55296), hb]
  obtain ⟨hL, hR⟩ := paidTail_g10_phases hp hparent hv.pos hS
  let a := 1954 + 20736 * k
  obtain ⟨hapos, ha9, hasmall⟩ := paidTail_linearBudget hw hb' (c := a) rfl
    (m := 81) (by decide)
  have hashape : (3 : ℤ) ^ 1 * a + 26 = 2 ^ (j + 7) * v :=
    paidTail_affineShape (p := 7) (S := (46 + 486 * k))
      (by change 3 * a + 26 = 128 * (46 + 486 * k); dsimp only [a]; omega) hS'.symm rfl
  have haLabel := triplingAgreement_of_rationalPhaseBridge hp G10alo G10ahi
    (by change 6 ≤ j + 7; omega) (by change 11 ≤ j + 7; omega)
    (by have := hv.pos; positivity) hashape hapos ha9 hasmall hbelow
  change (P (3 ^ (j + 7 - 6 + 1) * v - 1) ↔
    P (3 ^ (j + 7 - 11 + 2 + 2) * v - 1)) at haLabel
  rw [show j + 7 - 6 + 1 = j + 2 by omega,
    show j + 7 - 11 + 2 + 2 = j by omega] at haLabel
  let a2 := 964 + 10368 * k
  obtain ⟨hbpos, hb9, hbsmall⟩ := paidTail_linearBudget hw hb' (c := a2) rfl
    (m := 81) (by decide)
  have hbshape : (3 : ℤ) ^ 1 * a2 + 52 = 2 ^ (j + 6) * v :=
    paidTail_affineShape (p := 6) (S := (46 + 486 * k))
      (by change 3 * a2 + 52 = 64 * (46 + 486 * k); dsimp only [a2]; omega) hS'.symm rfl
  have hbLabel := triplingAgreement_of_rationalPhaseBridge hp G10blo G10bhi
    (by change 7 ≤ j + 6; omega) (by change 12 ≤ j + 6; omega)
    (by have := hv.pos; positivity) hbshape hbpos hb9 hbsmall hbelow
  change (P (3 ^ (j + 6 - 7 + 1) * v - 1) ↔
    P (3 ^ (j + 6 - 12 + 2 + 2) * v - 1)) at hbLabel
  rw [show j + 6 - 7 + 1 = j by omega,
    show j + 6 - 12 + 2 + 2 = j - 2 by omega] at hbLabel
  let c := 3916 + 41472 * k
  obtain ⟨hcpos, hc9, hcsmall⟩ := paidTail_linearBudget hw hb' (c := c) rfl
    (m := 81) (by decide)
  have hcshape : (3 : ℤ) ^ 1 * c + 28 = 2 ^ (j + 8) * v :=
    paidTail_affineShape (p := 8) (S := (46 + 486 * k))
      (by change 3 * c + 28 = 256 * (46 + 486 * k); dsimp only [c]; omega) hS'.symm rfl
  have hcLabel := triplingAgreement_of_rationalPhaseBridge hp G10clo G10chi
    (by change 6 ≤ j + 8; omega) (by change 19 ≤ j + 8; omega)
    (by have := hv.pos; positivity) hcshape hcpos hc9 hcsmall hbelow
  change (P (3 ^ (j + 8 - 6 + 1) * v - 1) ↔
    P (3 ^ (j + 8 - 19 + 7 + 2) * v - 1)) at hcLabel
  rw [show j + 8 - 6 + 1 = j + 3 by omega,
    show j + 8 - 19 + 7 + 2 = j - 2 by omega] at hcLabel
  exact hL.trans (hcLabel.trans (hbLabel.symm.trans (haLabel.symm.trans hR.symm)))

private theorem paidTail_liftNineteen {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b j v : ℕ}
    (hb : b % 55296 = 42085) (hj : 26 ≤ j) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v))
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let k := b / 55296
  have hb' : b = 42085 + 55296 * k := by
    simpa only [k, hb] using (Nat.mod_add_div b 55296).symm
  have hS' : 2 ^ j * v = 370 + 486 * k := by rw [hb'] at hS; omega
  have hparent : b % 18432 = 5221 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 18432 ∣ 55296), hb]
  obtain ⟨hL, hR⟩ := paidTail_g10_phases hp hparent hv.pos hS
  let a := 31528 + 41472 * k
  obtain ⟨hapos, ha9, hasmall⟩ := paidTail_linearBudget hw hb' (c := a) rfl
    (m := 81) (by decide)
  have hashape : (3 : ℤ) ^ 1 * a + 136 = 2 ^ (j + 8) * v :=
    paidTail_affineShape (p := 8) (S := (370 + 486 * k))
      (by change 3 * a + 136 = 256 * (370 + 486 * k); dsimp only [a]; omega) hS'.symm rfl
  have haLabel := triplingAgreement_of_rationalPhaseBridge hp G10dlo G10dhi
    (by change 7 ≤ j + 8; omega) (by change 34 ≤ j + 8; omega)
    (by have := hv.pos; positivity) hashape hapos ha9 hasmall hbelow
  change (P (3 ^ (j + 8 - 7 + 0) * v - 1) ↔
    P (3 ^ (j + 8 - 34 + 15 + 2) * v - 1)) at haLabel
  rw [show j + 8 - 7 + 0 = j + 1 by omega,
    show j + 8 - 34 + 15 + 2 = j - 9 by omega] at haLabel
  let a2 := 35443 + 46656 * k
  obtain ⟨hbpos, hb9, hbsmall⟩ := paidTail_linearBudget hw hb' (c := a2) rfl
    (m := 81) (by decide)
  have hbshape : (3 : ℤ) ^ 0 * a2 + 77 = 2 ^ (j + 5) * (3 * v) :=
    paidTail_affineShape (p := 5) (S := (3 * (370 + 486 * k)))
      (by change 1 * a2 + 77 = 32 * (3 * (370 + 486 * k)); dsimp only [a2]; omega)
    (by rw [← hS']; ring) rfl
  have hbLabel := triplingAgreement_of_rationalPhaseBridge hp G10elo G10ehi
    (by change 11 ≤ j + 5; omega) (by change 30 ≤ j + 5; omega)
    (by have := hv.pos; positivity) hbshape hbpos hb9 hbsmall hbelow
  change (P (3 ^ (j + 5 - 11 + 3) * (3 * v) - 1) ↔
    P (3 ^ (j + 5 - 30 + 13 + 2) * (3 * v) - 1)) at hbLabel
  rw [show 3 ^ (j + 5 - 11 + 3) * (3 * v) = 3 ^ (j - 2) * v by
      rw [← mul_assoc, ← pow_succ, show j + 5 - 11 + 3 + 1 = j - 2 by omega],
    show 3 ^ (j + 5 - 30 + 13 + 2) * (3 * v) = 3 ^ (j - 9) * v by
      rw [← mul_assoc, ← pow_succ, show j + 5 - 30 + 13 + 2 + 1 = j - 9 by omega]] at hbLabel
  let c := 31564 + 41472 * k
  obtain ⟨hcpos, hc9, hcsmall⟩ := paidTail_linearBudget hw hb' (c := c) rfl
    (m := 81) (by decide)
  have hcshape : (3 : ℤ) ^ 1 * c + 28 = 2 ^ (j + 8) * v :=
    paidTail_affineShape (p := 8) (S := (370 + 486 * k))
      (by change 3 * c + 28 = 256 * (370 + 486 * k); dsimp only [c]; omega) hS'.symm rfl
  have hcLabel := triplingAgreement_of_rationalPhaseBridge hp G10clo G10chi
    (by change 6 ≤ j + 8; omega) (by change 19 ≤ j + 8; omega)
    (by have := hv.pos; positivity) hcshape hcpos hc9 hcsmall hbelow
  change (P (3 ^ (j + 8 - 6 + 1) * v - 1) ↔
    P (3 ^ (j + 8 - 19 + 7 + 2) * v - 1)) at hcLabel
  rw [show j + 8 - 6 + 1 = j + 3 by omega,
    show j + 8 - 19 + 7 + 2 = j - 2 by omega] at hcLabel
  by_cases hz : (3 ^ (j + 2) * v) % 4 = 3
  · exact hL.trans ((paidTail_freeNext hp hz).symm.trans hR.symm)
  have hZ : ((3 : ℕ) ^ (j + 2) * v) % 4 = 1 := by
    have hodd : Odd ((3 : ℕ) ^ (j + 2) * v) := ((by decide : Odd (3 : ℕ)).pow).mul hv
    have hmod := Nat.odd_iff.mp hodd
    omega
  have hprev := paidTail_freeNext hp (paidTail_preceding (i := j + 1) hZ)
  exact hL.trans (hcLabel.trans (hbLabel.trans (haLabel.symm.trans (hprev.trans hR.symm))))

private theorem paidTail_lift136 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b j v : ℕ}
    (hb : b % 497664 = 244837) (hj : 2 ≤ j) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v))
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let k := b / 497664
  have hb' : b = 244837 + 497664 * k := by
    simpa only [k, hb] using (Nat.mod_add_div b 497664).symm
  have hS' : 2 ^ j * v = 2152 + 4374 * k := by rw [hb'] at hS; omega
  have hparent : b % 18432 = 5221 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 18432 ∣ 497664), hb]
  obtain ⟨hL, hR⟩ := paidTail_g10_phases hp hparent hv.pos hS
  let a := 217639 + 442368 * k
  obtain ⟨hapos, ha9, hasmall⟩ := paidTail_linearBudget hw hb' (c := a) rfl
    (m := 27) (by decide)
  have hashape : (3 : ℤ) ^ 4 * a + 425 = 2 ^ (j + 13) * v :=
    paidTail_affineShape (p := 13) (S := (2152 + 4374 * k))
      (by change 81 * a + 425 = 8192 * (2152 + 4374 * k); dsimp only [a]; omega) hS'.symm rfl
  have haLabel := triplingAgreement_of_rationalPhaseBridge hp G10flo G10fhi
    (by change 10 ≤ j + 13; omega) (by change 15 ≤ j + 13; omega)
    (by have := hv.pos; positivity) hashape hapos ha9 hasmall hbelow
  change (P (3 ^ (j + 13 - 10 + 1) * v - 1) ↔
    P (3 ^ (j + 13 - 15 + 2 + 2) * v - 1)) at haLabel
  rw [show j + 13 - 10 + 1 = j + 4 by omega,
    show j + 13 - 15 + 2 + 2 = j + 2 by omega] at haLabel
  by_cases hz : (3 ^ (j + 2) * v) % 4 = 3
  · exact hL.trans ((paidTail_freeNext hp hz).symm.trans hR.symm)
  have hZ : ((3 : ℕ) ^ (j + 2) * v) % 4 = 1 := by
    have hodd : Odd ((3 : ℕ) ^ (j + 2) * v) := ((by decide : Odd (3 : ℕ)).pow).mul hv
    have hmod := Nat.odd_iff.mp hodd
    omega
  have habove := paidTail_freeNext hp (paidTail_following hZ)
  exact hL.trans (habove.trans (haLabel.trans hR.symm))

/-- The depth-zero two-odd strip has paid coverage on three full ternary lifts.
The dyadic threshold refers to the actual odd run after the positive replay. -/
def TriplingG10RationalPhaseCovered (b : ℕ) : Prop :=
  ∃ j v : ℕ, Odd v ∧ 9 * b + 115 = 1024 * (2 ^ j * v) ∧
    ((b % 55296 = 5221 ∧ 11 ≤ j) ∨ (b % 55296 = 42085 ∧ 26 ≤ j) ∨
      (b % 497664 = 244837 ∧ 2 ≤ j))

theorem triplingAgreement_of_G10RationalPhaseCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingG10RationalPhaseCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨j, v, hv, hS, ⟨hb, hj⟩ | ⟨hb, hj⟩ | ⟨hb, hj⟩⟩ := h
  · exact paidTail_liftTen hp hw hb hj hv hS hbelow
  · exact paidTail_liftNineteen hp hw hb hj hv hS hbelow
  · exact paidTail_lift136 hp hw hb hj hv hS hbelow

#print axioms triplingRationalPhase_label
#print axioms triplingAgreement_of_rationalPhaseBridge
#print axioms triplingAgreement_of_G10RationalPhaseCovered

end CollatzConjecture

