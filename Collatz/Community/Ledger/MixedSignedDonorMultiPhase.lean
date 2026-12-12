import Collatz.Community.Ledger.MixedSignedDonorBridge

/-!
# General Certified One-Donor Direct Full-AP Bridge Engine Across All Nine Phases `a ≡ 2 (mod 6)`

Part `lean-bdf14f88ec7c` (follow-up to `MixedSignedDonorBridge`, note `n-495a000d60`).

## Main Results

1. **General Certified Engine (`BridgeRec`, `BridgeRec.valid`, `BridgeRec.pay`):**
   A single universal soundness theorem proves that any certified record
   `⟨b0, bStep, c0, cStep, kcLo, kcHi, swapped⟩` closes every member `B(k) = b0 + bStep * k`
   of the row-224 arithmetic progression `B % 576 = 244` (`W(B) = 81000 * B`) from the single
   ordinary row-303 donor `C(k) = c0 + cStep * k < B(k)` (`W(C) = 81000 * C < W(B)`) at literal
   `EvenCoverActualParent.W`, matching `T^[3](B)` and `T^[4](9*B - 1)` directly (so only
   `64 ∣ B + 12` is required — no extra 2-adic restriction beyond `B % 576 = 244`, no `short_join`,
   no Mersenne test, and no minus-seventeen terminal test).

2. **73 Pairwise-Disjoint Certified Full-AP Bridges (`bridges`, `bridges_valid`):**
   - Covers all 72 genuinely new (disjoint from all 6 strips of `TernaryDonorWords`) direct 1-donor
     full-AP bridges with `h ∈ {9, 11, 12}` plus the lowest-`h` direct bridges on phases `a % 54 ∈ {8, 26, 32}`,
     together with the 8×-strengthened `64 ∣ (B + 12)` version of phase-50 `Bridge 0` (`bStep = 2754990144`).
   - All 9 phases `a % 54 ∈ {2, 8, 14, 20, 26, 32, 38, 44, 50}` (including Kelvin's `770 + 54s` phase
     `a % 54 = 14`) now have Lean-verified 1-donor direct full-AP closures at `EvenCoverActualParent.W`.
   - Note: The 6 smaller-`h` bridges (`h ∈ {3, 4, 6, 7}`, covering `~5.2%` of `B % 576 = 244`) are
     precisely the 6 strips already landed in `TernaryDonorWords.strips` and are omitted here so every
     entry of `bridges` is genuinely new beyond `TernaryDonorWords`.

3. **Strengthened Frontier & Cofinal Strictness (`criterion`, `collatz_iff_remaining`,
   `open_steps_iff_remaining`, `subset`, `strict_phase38`, `strict_phase20`):**
   Extends `MixedSignedDonorBridge.frontier` with the computable recognizer `covered : ℕ → Bool`
   and proves cofinal strictness on two independent `h = 9` families (`t = 12882 + 19683 * u` on
   phase `a % 54 = 38`, and `t = 16287 + 19683 * u` on phase `a % 54 = 20`), each emptying a
   genuinely nonempty `MixedSignedDonorBridge.frontier`.
-/

namespace CollatzConjecture.MixedSignedDonorMultiPhase

open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-! ## Fast Affine Trajectory Engine & Universal One-Donor Soundness -/

private def fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem shortcutStep_eq_fastStep (n : ℕ) : shortcutStep n = fastStep n := by
  unfold shortcutStep fastStep
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp only [he, h, ↓reduceIte]
  · have ho : ¬ Even n := by rw [Nat.even_iff]; exact h
    simp only [ho, h, ↓reduceIte]

private def fastRun : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => fastRun k (fastStep x)

private def fastSlope : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => (if x % 2 = 0 then 1 else 3) * fastSlope k (fastStep x)

private theorem fast_affine (k x m : ℕ) :
    shortcutStep^[k] (x + 2 ^ k * m) = fastRun k x + fastSlope k x * m := by
  induction k generalizing x m with
  | zero => simp [fastRun, fastSlope]
  | succ k ih =>
    rw [Function.iterate_succ_apply, fastRun, fastSlope]
    have hstep : shortcutStep (x + 2 ^ (k + 1) * m) =
        fastStep x + 2 ^ k * ((if x % 2 = 0 then 1 else 3) * m) := by
      rw [shortcutStep_eq_fastStep]
      unfold fastStep
      rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring]
      by_cases h : x % 2 = 0
      · simp only [h, ↓reduceIte]
        rw [show 2 ^ k * (1 * m) = 2 ^ k * m by ring]
        generalize 2 ^ k * m = z
        have hm : (x + 2 * z) % 2 = 0 := by omega
        simp only [hm, ↓reduceIte]
        omega
      · simp only [h, ↓reduceIte]
        rw [show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring]
        generalize 2 ^ k * m = z
        have hm : (x + 2 * z) % 2 ≠ 0 := by omega
        simp only [hm, ↓reduceIte]
        omega
    rw [hstep, ih]
    ring

private theorem label_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem label_meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j x y : ℕ} (h : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  have hx := label_iter inv i x
  rw [h] at hx
  exact hx.trans (label_iter inv j y).symm

private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    let half := powMod b ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * (b % m)) % m
termination_by e _ => e

private theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    cases e with
    | zero => simp [powMod]
    | succ e =>
      rw [powMod]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih _ hlt]
      by_cases he : (e + 1) % 2 = 0
      · simp only [he, ↓reduceIte]
        have hdecomp : e + 1 = (e + 1) / 2 + (e + 1) / 2 := by omega
        conv_rhs => rw [hdecomp, pow_add, Nat.mul_mod]
      · simp only [he, ↓reduceIte]
        have hdecomp : e + 1 = ((e + 1) / 2 + (e + 1) / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_add, Nat.mul_mod, Nat.mul_mod (b ^ ((e + 1) / 2))]

structure BridgeRec where
  b0 : ℕ
  bStep : ℕ
  c0 : ℕ
  cStep : ℕ
  kbLo : ℕ
  kbHi : ℕ
  kcLo : ℕ
  kcHi : ℕ
  swapped : Bool
  deriving DecidableEq

def BridgeRec.valid (r : BridgeRec) : Bool :=
  let loBase := if r.swapped then 9 * r.c0 - 1 else r.c0
  let hiBase := if r.swapped then r.c0 else 9 * r.c0 - 1
  let loStep := if r.swapped then 9 * r.cStep else r.cStep
  let hiStep := if r.swapped then r.cStep else 9 * r.cStep
  decide (
    0 < r.c0 ∧ r.c0 < r.b0 ∧ r.b0 < r.bStep ∧ r.cStep ≤ r.bStep ∧
    r.b0 % 576 = 244 ∧ r.bStep % 576 = 0 ∧
    r.c0 % 144 = 91 ∧ r.cStep % 144 = 0 ∧
    r.c0 % 128 ≠ 43 ∧ r.cStep % 128 = 0 ∧
    r.bStep % (2 ^ r.kbLo) = 0 ∧
    (9 * r.bStep) % (2 ^ r.kbHi) = 0 ∧
    loStep % (2 ^ r.kcLo) = 0 ∧
    hiStep % (2 ^ r.kcHi) = 0 ∧
    fastRun r.kcLo loBase = fastRun r.kbLo r.b0 ∧
    fastSlope r.kcLo loBase * (loStep / 2 ^ r.kcLo) = fastSlope r.kbLo r.b0 * (r.bStep / 2 ^ r.kbLo) ∧
    fastRun r.kcHi hiBase = fastRun r.kbHi (9 * r.b0 - 1) ∧
    fastSlope r.kcHi hiBase * (hiStep / 2 ^ r.kcHi) = fastSlope r.kbHi (9 * r.b0 - 1) * (9 * r.bStep / 2 ^ r.kbHi)
  )

private theorem fast_affine_div {k x d : ℕ} (hd : d % 2 ^ k = 0) (m : ℕ) :
    shortcutStep^[k] (x + d * m) = fastRun k x + fastSlope k x * (d / 2 ^ k) * m := by
  have hmul : d * m = 2 ^ k * ((d / 2 ^ k) * m) := by
    have hdiv : 2 ^ k * (d / 2 ^ k) = d := by
      have h := Nat.div_add_mod d (2 ^ k)
      rw [hd, Nat.add_zero] at h
      exact h
    calc d * m = (2 ^ k * (d / 2 ^ k)) * m := by rw [hdiv]
      _ = 2 ^ k * ((d / 2 ^ k) * m) := by ring
  rw [hmul, fast_affine]
  ring

/-- **Universal One-Donor Full-AP Soundness Theorem.**
Every certified `BridgeRec` closes every member `r.b0 + r.bStep * k` of its row-224
arithmetic progression at the literal original rank `EvenCoverActualParent.W`. -/
theorem BridgeRec.pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r : BridgeRec} (ok : r.valid = true) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (r.b0 + r.bStep * k)) :
    Q P (r.b0 + r.bStep * k) := by
  unfold BridgeRec.valid at ok
  obtain ⟨hcpos, hclt, _, hstepLe, hb576, hbs576, hc144, hcs144, hc128, hcs128,
    hbLoDiv, hbHiDiv, hloDiv, hhiDiv, hloRun, hloSlope, hhiRun, hhiSlope⟩ := of_decide_eq_true ok
  let B := r.b0 + r.bStep * k
  let C := r.c0 + r.cStep * k
  have hBmod : B % 576 = 244 := by dsimp [B]; rw [Nat.add_mod, Nat.mul_mod, hb576, hbs576]; simp
  have hC144 : C % 144 = 91 := by dsimp [C]; rw [Nat.add_mod, Nat.mul_mod, hc144, hcs144]; simp
  have hC128 : C % 128 ≠ 43 := by dsimp [C]; rw [Nat.add_mod, Nat.mul_mod, hcs128]; simp [hc128]
  have hlt : C < B := by
    dsimp [B, C]
    have hmul : r.cStep * k ≤ r.bStep * k := Nat.mul_le_mul_right k hstepLe
    omega
  have hW : W C < W B := by
    rw [HeightTwoLiteralPrice.donor (Or.inl ⟨hC144, hC128⟩),
      HeightTwoLiteralPrice.donor (Or.inr hBmod)]
    exact Nat.mul_lt_mul_of_pos_left hlt (by decide)
  have hq : Q P C := below C (by dsimp [C]; omega) (by omega) hW
  have hB3 : shortcutStep^[r.kbLo] B = fastRun r.kbLo r.b0 + fastSlope r.kbLo r.b0 * (r.bStep / 2 ^ r.kbLo) * k :=
    fast_affine_div hbLoDiv k
  have hB4 : shortcutStep^[r.kbHi] (9 * B - 1) =
      fastRun r.kbHi (9 * r.b0 - 1) + fastSlope r.kbHi (9 * r.b0 - 1) * (9 * r.bStep / 2 ^ r.kbHi) * k := by
    have h9B : 9 * B - 1 = (9 * r.b0 - 1) + (9 * r.bStep) * k := by
      dsimp [B]; rw [Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.sub_add_comm (by omega : 1 ≤ 9 * r.b0)
    rw [h9B]
    exact fast_affine_div hbHiDiv k
  have h9C : 9 * C - 1 = (9 * r.c0 - 1) + (9 * r.cStep) * k := by
    dsimp [C]; rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.sub_add_comm (by omega : 1 ≤ 9 * r.c0)
  cases hsw : r.swapped
  · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hloDiv hhiDiv hloRun hloSlope hhiRun hhiSlope
    have hClo : shortcutStep^[r.kcLo] C = shortcutStep^[r.kbLo] B := by
      rw [hB3, fast_affine_div hloDiv k, hloRun, hloSlope]
    have hChi : shortcutStep^[r.kcHi] (9 * C - 1) = shortcutStep^[r.kbHi] (9 * B - 1) := by
      rw [h9C, hB4, fast_affine_div hhiDiv k, hhiRun, hhiSlope]
    exact (label_meet inv hClo.symm).trans (hq.trans (label_meet inv hChi))
  · simp only [hsw, ↓reduceIte] at hloDiv hhiDiv hloRun hloSlope hhiRun hhiSlope
    have hChi : shortcutStep^[r.kcLo] (9 * C - 1) = shortcutStep^[r.kbLo] B := by
      rw [h9C, hB3, fast_affine_div hloDiv k, hloRun, hloSlope]
    have hClo : shortcutStep^[r.kcHi] C = shortcutStep^[r.kbHi] (9 * B - 1) := by
      rw [hB4, fast_affine_div hhiDiv k, hhiRun, hhiSlope]
    exact (label_meet inv hChi.symm).trans (hq.symm.trans (label_meet inv hClo))

/-! ## Certified 73-Bridge Multi-Phase Table (All 9 Phases `a % 54`) -/

def bridges : List BridgeRec := [
  ⟨6042484, 11337408, 5029723, 9437184, 3, 4, 17, 18, false⟩,
  ⟨220852, 11337408, 183835, 9437184, 3, 4, 17, 18, false⟩,
  ⟨7881076, 11337408, 6560155, 9437184, 3, 4, 17, 18, false⟩,
  ⟨436852, 102036672, 323227, 75497472, 3, 4, 20, 21, true⟩,
  ⟨13460788, 102036672, 9959707, 75497472, 3, 4, 20, 21, false⟩,
  ⟨7255540, 102036672, 5368411, 75497472, 3, 4, 20, 21, false⟩,
  ⟨84243124, 102036672, 62331931, 75497472, 3, 4, 20, 21, false⟩,
  ⟨9323956, 102036672, 6898843, 75497472, 3, 4, 20, 21, false⟩,
  ⟨100405108, 102036672, 74290267, 75497472, 3, 4, 20, 21, true⟩,
  ⟨138965428, 306110016, 137095003, 301989888, 3, 4, 22, 23, false⟩,
  ⟨277791220, 306110016, 274052251, 301989888, 3, 4, 22, 23, false⟩,
  ⟨120178612, 306110016, 118561051, 301989888, 3, 4, 22, 23, false⟩,
  ⟨163230004, 306110016, 161032987, 301989888, 3, 4, 22, 23, false⟩,
  ⟨43693876, 306110016, 43105771, 301989888, 3, 4, 22, 23, false⟩,
  ⟨38997172, 306110016, 38472283, 301989888, 3, 4, 22, 23, false⟩,
  ⟨34246900, 306110016, 33785947, 301989888, 3, 4, 22, 23, true⟩,
  ⟨24832180, 306110016, 24497947, 301989888, 3, 4, 22, 23, false⟩,
  ⟨173201140, 306110016, 170869915, 301989888, 3, 4, 22, 23, false⟩,
  ⟨177994036, 306110016, 175598299, 301989888, 3, 4, 22, 23, true⟩,
  ⟨20210356, 306110016, 19938331, 301989888, 3, 4, 22, 23, false⟩,
  ⟨63261748, 306110016, 62410267, 301989888, 3, 4, 22, 23, false⟩,
  ⟨288190324, 306110016, 284311387, 301989888, 3, 4, 22, 23, false⟩,
  ⟨82769140, 306110016, 40827547, 150994944, 3, 4, 21, 22, true⟩,
  ⟨183471796, 306110016, 181002331, 301989888, 3, 4, 22, 23, true⟩,
  ⟨63989236, 306110016, 63127963, 301989888, 3, 4, 22, 23, false⟩,
  ⟨131176756, 306110016, 129411163, 301989888, 1, 4, 20, 23, true⟩,
  ⟨255538036, 306110016, 252098587, 301989888, 3, 4, 22, 23, false⟩,
  ⟨193592692, 306110016, 190987003, 301989888, 3, 4, 22, 23, true⟩,
  ⟨270130996, 306110016, 266495131, 301989888, 3, 4, 22, 23, false⟩,
  ⟨265380724, 306110016, 261808795, 301989888, 3, 4, 22, 23, true⟩,
  ⟨164984500, 306110016, 162763867, 301989888, 3, 4, 22, 23, true⟩,
  ⟨284723956, 306110016, 280891675, 301989888, 3, 4, 22, 23, false⟩,
  ⟨203542516, 306110016, 200802907, 301989888, 3, 4, 22, 23, false⟩,
  ⟨179673652, 306110016, 177255307, 301989888, 3, 4, 22, 23, true⟩,
  ⟨213214132, 306110016, 210344347, 301989888, 3, 4, 22, 23, false⟩,
  ⟨55601524, 306110016, 54853147, 301989888, 3, 4, 22, 23, false⟩,
  ⟨98652916, 306110016, 97325083, 301989888, 3, 4, 22, 23, false⟩,
  ⟨184755700, 306110016, 182268955, 301989888, 3, 4, 22, 23, false⟩,
  ⟨232674868, 306110016, 229543147, 301989888, 3, 4, 22, 23, true⟩,
  ⟨280530100, 306110016, 276754267, 301989888, 3, 4, 22, 23, false⟩,
  ⟨232721524, 306110016, 114794587, 150994944, 3, 4, 21, 22, true⟩,
  ⟨175362292, 306110016, 173001979, 301989888, 3, 4, 22, 23, false⟩,
  ⟨304516468, 306110016, 300417787, 301989888, 3, 4, 22, 23, false⟩,
  ⟨108495604, 306110016, 107035291, 301989888, 3, 4, 22, 23, true⟩,
  ⟨127838836, 306110016, 126118171, 301989888, 3, 4, 22, 23, false⟩,
  ⟨213941620, 306110016, 211062043, 301989888, 1, 4, 20, 23, false⟩,
  ⟨80037172, 306110016, 78959899, 301989888, 3, 4, 22, 23, true⟩,
  ⟨132706612, 306110016, 130920427, 301989888, 3, 4, 22, 23, true⟩,
  ⟨56200564, 306110016, 55444123, 301989888, 1, 4, 20, 23, true⟩,
  ⟨46657396, 306110016, 46029403, 301989888, 3, 4, 22, 23, false⟩,
  ⟨90008308, 306110016, 88796827, 301989888, 3, 4, 22, 23, true⟩,
  ⟨37488628, 306110016, 36984043, 301989888, 3, 4, 22, 23, false⟩,
  ⟨23248756, 306110016, 22935835, 301989888, 3, 4, 22, 23, false⟩,
  ⟨104579956, 306110016, 103172347, 301989888, 3, 4, 22, 23, false⟩,
  ⟨128566324, 306110016, 126835867, 301989888, 3, 4, 22, 23, false⟩,
  ⟨248177332, 306110016, 244836955, 301989888, 3, 4, 22, 23, false⟩,
  ⟨195582772, 306110016, 192950299, 301989888, 3, 4, 22, 23, false⟩,
  ⟨14005108, 306110016, 13816603, 301989888, 3, 4, 22, 23, false⟩,
  ⟨114476212, 306110016, 112935403, 301989888, 3, 4, 22, 23, false⟩,
  ⟨243630388, 306110016, 240351211, 301989888, 3, 4, 22, 23, false⟩,
  ⟨229390516, 306110016, 226303003, 301989888, 3, 4, 22, 23, false⟩,
  ⟨205553908, 306110016, 202787227, 301989888, 3, 4, 22, 23, false⟩,
  ⟨176967028, 306110016, 174585115, 301989888, 1, 4, 20, 23, true⟩,
  ⟨346288564, 2754990144, 303669019, 2415919104, 3, 4, 25, 26, false⟩,
  ⟨2124507124, 2754990144, 1863032923, 2415919104, 3, 4, 25, 26, true⟩,
  ⟨1695785140, 2754990144, 1487075995, 2415919104, 3, 4, 25, 26, true⟩,
  ⟨2558316340, 2754990144, 2243450971, 2415919104, 1, 4, 23, 26, true⟩,
  ⟨2129594356, 2754990144, 1867494043, 2415919104, 1, 4, 23, 26, true⟩,
  ⟨450878644, 2754990144, 395386651, 2415919104, 3, 4, 25, 26, false⟩,
  ⟨2604625588, 2754990144, 2284060699, 2415919104, 3, 4, 25, 26, false⟩,
  ⟨2532168820, 2754990144, 2220521563, 2415919104, 1, 4, 23, 26, true⟩,
  ⟨2103446836, 2754990144, 1844564635, 2415919104, 1, 4, 23, 26, true⟩,
  ⟨2526183028, 2754990144, 2215272475, 2415919104, 3, 4, 25, 26, false⟩
]

theorem bridges_valid : bridges.all BridgeRec.valid = true := by
  decide +kernel

def covered (b : ℕ) : Bool :=
  bridges.any (fun r => decide (b % r.bStep = r.b0))

theorem pay_covered {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : covered b = true) (below : TriplingAgreementBelowWith W P b) : Q P b := by
  obtain ⟨r, hmem, hmod⟩ := List.any_eq_true.mp hit
  have hok : r.valid = true := List.all_eq_true.mp bridges_valid r hmem
  have hrem : b % r.bStep = r.b0 := of_decide_eq_true hmod
  have hform : b = r.b0 + r.bStep * (b / r.bStep) := by
    have h := Nat.mod_add_div b r.bStep
    rw [hrem] at h
    exact h.symm
  rw [hform] at below ⊢
  exact r.pay inv hok (b / r.bStep) below

/-! ## Strengthened Criterion Extending `MixedSignedDonorBridge.frontier` -/

def extra (b : ℕ) : Bool := covered b || MixedSignedDonorBridge.extra b
def root (b : ℕ) : Bool := extra b || HeightTwoLargeFrontier.root b
def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d ∈ frontier b, Q P d) := by
  refine HeightTwoLargeFrontier.extend
    (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
      (MixedSecondGuardedCriterion.refines _)) inv extra ?_
  intro b _ below h
  rcases Bool.or_eq_true_iff.mp h with hc | ho
  · exact pay_covered inv hc below
  · rcases Bool.or_eq_true_iff.mp ho with hprev | hwide
    · exact MixedSignedDonorBridge.pay_covered inv hprev below
    · rcases Bool.or_eq_true_iff.mp hwide with h1 | h2
      · exact HeightTwoWideBook.pay inv below h1
      · exact HeightTwoChainBook.pay inv below h2

abbrev Remaining : Prop :=
  ∀ b, Bottom b → TriplingAgreementBelowWith W ReachesOne b →
    ∀ d ∈ frontier b, Q ReachesOne d

private theorem reaches_inv (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem collatz_iff_remaining : (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining :=
  ⟨fun all => (criterion reaches_inv).mp
    (fun n pos _ => ⟨fun _ => all (9 * n - 1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (criterion reaches_inv).mpr h (10 + 288 * k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining :=
  ⟨fun h => collatz_iff_remaining.mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz (collatz_iff_remaining.mpr h)⟩

theorem subset (b : ℕ) : frontier b ⊆ MixedSignedDonorBridge.frontier b := by
  cases h : covered b <;>
    simp [frontier, MixedSignedDonorBridge.frontier, BoundedRepresentativePurchase.guarded,
      root, extra, MixedSignedDonorBridge.root, h]

/-! ## Cofinal Strictness Against `MixedSignedDonorBridge.frontier` -/

private theorem old_root_false_of_mod2187 (t : ℕ) (ht : 20 ≤ t)
    (h54 : CommonRankMixedCentre.a t % 54 ≠ 14)
    (h81_ne76 : (2 : ℕ) ^ CommonRankMixedCentre.a t % 81 ≠ 76)
    (hB2187 : CommonRankMixedCentre.B t % 2187 = 1990 ∨ CommonRankMixedCentre.B t % 2187 = 1315) :
    MixedSignedDonorBridge.root (CommonRankMixedCentre.B t) = false := by
  let b := CommonRankMixedCentre.B t
  let e := CommonRankMixedCentre.a t
  have hb_def : b = 2 ^ e - 12 := rfl
  have he_ge : 806 ≤ e := by dsimp [e, CommonRankMixedCentre.a]; omega
  have hpow_ge : 16 ≤ 2 ^ e :=
    show 2 ^ 4 ≤ 2 ^ e from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hb_add : b + 12 = 2 ^ e := by rw [hb_def]; omega
  have hlog : (b + 12).log2 = e := by rw [hb_add, Nat.log2_two_pow]
  have h2_64 : (2 : ℕ) ^ e % 64 = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 6 ≤ e))
  have hb_576 : b % 576 = 244 := by
    have h9 : b % 9 = 1 := by rcases hB2187 with h | h <;> omega
    have h64 : b % 64 = 52 := by rw [hb_def]; omega
    omega
  have hExact : ExactEvenGateCriterion.accepts b = false := MixedForwardWall.rejected t ht
  have hAnchor : CommonPredecessorWallet.hit b = false := by
    apply decide_eq_false
    intro dvd
    have h81 := (by decide +kernel : (81 : ℕ) ∣ 3 ^ 171).trans dvd
    have h0 := Nat.mod_eq_zero_of_dvd h81
    rcases hB2187 with h | h <;> omega
  have hSix : TernaryDonorGuard.covered b = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨w, mem, ok⟩ := List.any_eq_true.mp yes
    have hrem : b % w.span = w.base := of_decide_eq_true ok
    have hcases : w = ⟨7444,7776,4411,4608,7,27,25,25⟩ ∨
        w = ⟨19252,23328,15211,18432,9,81,14,66⟩ ∨
        w = ⟨89524,209952,62875,147456,12,729,154,310⟩ ∨
        w = ⟨27316,629856,25579,589824,14,2187,46,94⟩ ∨
        w = ⟨555220,629856,519931,589824,14,2187,1084,1927⟩ ∨
        w = ⟨623188,629856,583579,589824,14,2187,2156,2163⟩ := by
      simpa [TernaryDonorWords.strips] using mem
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only at hrem; rcases hB2187 with h | h <;> omega)
  have hPaid : OriginalPaidCallers.bought b = false := by
    unfold OriginalPaidCallers.bought; rw [hlog]; apply decide_eq_false; rintro ⟨_, h1 | h2⟩ <;> omega
  have hEleven : MixedAllElevenPurchase.covered b = false := by
    unfold MixedAllElevenPurchase.covered; rw [hlog]; apply decide_eq_false; omega
  have hSingle : OriginalSinglePurchase.covers b = false := by
    unfold OriginalSinglePurchase.covers; rw [hlog]; apply decide_eq_false; omega
  have hZero : OriginalZeroFrontier.covers b = false := by
    unfold OriginalZeroFrontier.covers; rw [hlog]; apply decide_eq_false; omega
  have hTwo : OriginalTwoRowDonation.covered b = false := by
    unfold OriginalTwoRowDonation.covered; apply decide_eq_false; omega
  have hLarge : HeightTwoLargePurchase.covered b = false := by
    unfold HeightTwoLargePurchase.covered; have : b % 1152 ≠ 946 := by omega
    simp [this]
  have hChain : HeightTwoChainBook.covered b = false := by
    unfold HeightTwoChainBook.covered; have : b % 1152 ≠ 946 := by omega
    simp [this]
  have hWide : HeightTwoWideBook.covered b = false := by
    unfold HeightTwoWideBook.covered; have : b % 1152 ≠ 946 := by omega
    simp [this]
  have hPrev : MixedSignedDonorBridge.covered b = false := by
    unfold MixedSignedDonorBridge.covered
    apply decide_eq_false
    rintro (⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, _, _, h4⟩)
    · have : (b + 12) % 81 = 76 := by omega
      rw [hb_add] at this; exact h81_ne76 this
    · have : (b + 12) % 81 = 76 := by omega
      rw [hb_add] at this; exact h81_ne76 this
    · have : (b + 12) % 81 = 76 := by omega
      rw [hb_add] at this; exact h81_ne76 this
    · have : (b + 12) % 81 = 76 := by omega
      rw [hb_add] at this; exact h81_ne76 this
  change MixedSignedDonorBridge.root b = false
  simp [MixedSignedDonorBridge.root, MixedSignedDonorBridge.extra,
    HeightTwoWideFrontier.extra, HeightTwoLargeFrontier.root,
    HeightTwoLargeFrontier.previous, OriginalZeroFrontier.root, MixedCurrentParentUnion.root,
    TernaryDonorGuard.root, MixedPredecessorGuard.root,
    hPrev, hWide, hChain, hLarge, hTwo, hZero, hSingle, hEleven, hPaid, hSix, hAnchor, hExact]

private theorem witness_in_prev_frontier (t : ℕ) (ht : 20 ≤ t)
    (h54 : CommonRankMixedCentre.a t % 54 ≠ 14)
    (h81_ne76 : (2 : ℕ) ^ CommonRankMixedCentre.a t % 81 ≠ 76)
    (hB2187 : CommonRankMixedCentre.B t % 2187 = 1990 ∨ CommonRankMixedCentre.B t % 2187 = 1315) :
    AllDyadicPhysicalGates.gate (CommonRankMixedCentre.a t - 10) ∈
      MixedSignedDonorBridge.frontier (CommonRankMixedCentre.B t) := by
  let b := CommonRankMixedCentre.B t
  let e := CommonRankMixedCentre.a t
  let w := AllDyadicPhysicalGates.gate (e - 10)
  have hb_def : b = 2 ^ e - 12 := rfl
  have he_ge : 806 ≤ e := by dsimp [e, CommonRankMixedCentre.a]; omega
  have hsmall : 769 ≤ e - 10 := by omega
  have hpow_ge : 16 ≤ 2 ^ e :=
    show 2 ^ 4 ≤ 2 ^ e from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hb_add : b + 12 = 2 ^ e := by rw [hb_def]; omega
  have hsplit : 2 ^ e = 1024 * 2 ^ (e - 10) := by
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hpp : 2 ^ 20 ≤ 2 ^ (e - 10) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hw_def : w = 243 * 2 ^ (e - 10) - 1430 := rfl
  have hwide : b ≤ 8 * w := by omega
  have hbot : Bottom b := (MixedForwardWall.bounds t).1
  have hlim : IndependentParentEndpoints.horizon b ≤ e := (MixedForwardWall.bounds t).2.1
  obtain ⟨j, hj, hmin⟩ := IndependentParentEndpoints.attains b (IndependentParentEndpoints.horizon b)
  have hfloor : b ≤ 12 * shortcutStep^[j] b := by
    apply ExactGateReflection.bound (d := 12) (by decide)
    rw [hb_add]
    exact pow_dvd_pow 2 (hj.trans hlim)
  rw [hmin] at hfloor
  have hsize : IndependentParentEndpoints.least b (IndependentParentEndpoints.horizon b) ≤
      ReverseTypedFrontier.size b := le_max_left ..
  have hshort : w < 196609 * ReverseTypedFrontier.size b := by omega
  have h2_64 : (2 : ℕ) ^ e % 64 = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 6 ≤ e))
  have hb_576 : b % 576 = 244 := by
    have h9 : b % 9 = 1 := by rcases hB2187 with h | h <;> omega
    have h64 : b % 64 = 52 := by rw [hb_def]; omega
    omega
  have hWb : W b = 81000 * b := HeightTwoLiteralPrice.donor (Or.inr hb_576)
  have henough : W b ≤ ExactEvenGatePrice.rate * w := by
    rw [hWb]
    have hrate := Nat.mul_le_mul_right w (by decide +kernel : 81000 * 8 ≤ ExactEvenGatePrice.rate)
    omega
  have htop := (ReverseTypedFrontier.short b).trans (IndependentParentFrontier.cap_le_top hbot)
  have hraw := EveryHeightThreeCut.old (b := b) (p := e - 10) hsmall henough (by
    change w < 196609 * ScaledOuterTrajectories.top b; omega)
  have hphase : w % 3456 = 2026 := AllDyadicPhysicalGates.phase _ hsmall
  have hrec := IndependentTypedFrontier.keep b w hraw (by omega)
  have hnamed : w ∈ MixedCurrentParentUnion.callbacks b :=
    MixedCurrentStrict.remaining hrec (by omega)
  have hnoBuy : ¬ MixedSecondGuardedCriterion.Buy W b w := by
    rintro ⟨heq, _, _⟩
    let k := MixedSecondGuardedCriterion.index w
    change 243 * 2 ^ (e - 10) - 1430 = 243 * 2 ^ (MixedSecondTrajectory.m k) - 1430 at heq
    have hl := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 16 ≤ e - 10)
    have hr := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 16 ≤ MixedSecondTrajectory.m k by unfold MixedSecondTrajectory.m; omega)
    have hsame : (2 : ℕ) ^ (e - 10) = 2 ^ (MixedSecondTrajectory.m k) := by omega
    have hclocks := Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2) hsame
    have he6 : e % 6 = 2 := by dsimp [e, CommonRankMixedCentre.a]; omega
    unfold MixedSecondTrajectory.m at hclocks
    omega
  have hguard := old_root_false_of_mod2187 t ht h54 h81_ne76 hB2187
  simp only [MixedSignedDonorBridge.frontier, BoundedRepresentativePurchase.guarded,
    hguard, Bool.false_eq_true, ite_false]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hnamed, hnoBuy⟩, hshort⟩

/-- **Cofinal strictness on phase `a % 54 = 38` (`h = 9` bridge `6042484 mod 11337408`):**
For every `u : ℕ`, `B = CommonRankMixedCentre.B (12882 + 19683 * u)` has a nonempty
`MixedSignedDonorBridge.frontier` and an empty new `frontier`. -/
theorem strict_phase38 (u : ℕ) :
    let b := CommonRankMixedCentre.B (12882 + 19683 * u)
    (MixedSignedDonorBridge.frontier b).Nonempty ∧ frontier b = ∅ := by
  let t := 12882 + 19683 * u
  let b := CommonRankMixedCentre.B t
  let e := CommonRankMixedCentre.a t
  have hb_def : b = 2 ^ e - 12 := rfl
  have he_eq : e = 851024 + 1299078 * u := by dsimp [e, t, CommonRankMixedCentre.a]; ring
  have hbase : (2 : ℕ) ^ 851024 % 177147 = 19498 := by rw [← powMod_eq]; decide +kernel
  have hper : (2 : ℕ) ^ 1299078 % 177147 = 1 := by rw [← powMod_eq]; decide +kernel
  have hpow : (2 : ℕ) ^ e % 177147 = 19498 := by
    rw [he_eq, pow_add, pow_mul, Nat.mul_mod, hbase, Nat.pow_mod, hper, one_pow]; decide
  have hbig : 16 ≤ 2 ^ e :=
    show 2 ^ 4 ≤ 2 ^ e from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by rw [he_eq]; omega)
  have h81 : (2 : ℕ) ^ e % 81 ≠ 76 := by omega
  have hB2187 : b % 2187 = 1990 := by rw [hb_def]; omega
  constructor
  · exact ⟨_, witness_in_prev_frontier t (by dsimp [t]; omega) (by change e % 54 ≠ 14; rw [he_eq]; omega)
      h81 (Or.inl hB2187)⟩
  · have h64 : 64 ∣ 2 ^ e := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact pow_dvd_pow 2 (by rw [he_eq]; omega)
    have hcomb : (2 : ℕ) ^ e % 11337408 = 6042496 := by
      have hcop : Nat.Coprime 64 177147 := by decide
      have hme := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨show 2 ^ e ≡ 6042496 [MOD 64] by change 2 ^ e % 64 = 0; exact Nat.mod_eq_zero_of_dvd h64,
         show 2 ^ e ≡ 6042496 [MOD 177147] by change 2 ^ e % 177147 = 19498; exact hpow⟩
      simpa [Nat.ModEq] using hme
    have hbmod : b % 11337408 = 6042484 := by rw [hb_def]; omega
    have hcov : covered b = true := by
      unfold covered
      apply List.any_eq_true.mpr
      exact ⟨⟨6042484, 11337408, 5029723, 9437184, 3, 4, 17, 18, false⟩,
        List.mem_cons_self .., decide_eq_true hbmod⟩
    change frontier b = ∅
    simp [frontier, BoundedRepresentativePurchase.guarded, root, extra, hcov]

/-- **Cofinal strictness on phase `a % 54 = 20` (`h = 9` bridge `7881076 mod 11337408`):**
For every `u : ℕ`, `B = CommonRankMixedCentre.B (16287 + 19683 * u)` has a nonempty
`MixedSignedDonorBridge.frontier` and an empty new `frontier`. -/
theorem strict_phase20 (u : ℕ) :
    let b := CommonRankMixedCentre.B (16287 + 19683 * u)
    (MixedSignedDonorBridge.frontier b).Nonempty ∧ frontier b = ∅ := by
  let t := 16287 + 19683 * u
  let b := CommonRankMixedCentre.B t
  let e := CommonRankMixedCentre.a t
  have hb_def : b = 2 ^ e - 12 := rfl
  have he_eq : e = 1075754 + 1299078 * u := by dsimp [e, t, CommonRankMixedCentre.a]; ring
  have hbase : (2 : ℕ) ^ 1075754 % 177147 = 86620 := by rw [← powMod_eq]; decide +kernel
  have hper : (2 : ℕ) ^ 1299078 % 177147 = 1 := by rw [← powMod_eq]; decide +kernel
  have hpow : (2 : ℕ) ^ e % 177147 = 86620 := by
    rw [he_eq, pow_add, pow_mul, Nat.mul_mod, hbase, Nat.pow_mod, hper, one_pow]; decide
  have hbig : 16 ≤ 2 ^ e :=
    show 2 ^ 4 ≤ 2 ^ e from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by rw [he_eq]; omega)
  have h81 : (2 : ℕ) ^ e % 81 ≠ 76 := by omega
  have hB2187 : b % 2187 = 1315 := by rw [hb_def]; omega
  constructor
  · exact ⟨_, witness_in_prev_frontier t (by dsimp [t]; omega) (by change e % 54 ≠ 14; rw [he_eq]; omega)
      h81 (Or.inr hB2187)⟩
  · have h64 : 64 ∣ 2 ^ e := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact pow_dvd_pow 2 (by rw [he_eq]; omega)
    have hcomb : (2 : ℕ) ^ e % 11337408 = 7881088 := by
      have hcop : Nat.Coprime 64 177147 := by decide
      have hme := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨show 2 ^ e ≡ 7881088 [MOD 64] by change 2 ^ e % 64 = 0; exact Nat.mod_eq_zero_of_dvd h64,
         show 2 ^ e ≡ 7881088 [MOD 177147] by change 2 ^ e % 177147 = 86620; exact hpow⟩
      simpa [Nat.ModEq] using hme
    have hbmod : b % 11337408 = 7881076 := by rw [hb_def]; omega
    have hcov : covered b = true := by
      unfold covered
      apply List.any_eq_true.mpr
      exact ⟨⟨7881076, 11337408, 6560155, 9437184, 3, 4, 17, 18, false⟩,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        decide_eq_true hbmod⟩
    change frontier b = ∅
    simp [frontier, BoundedRepresentativePurchase.guarded, root, extra, hcov]

#print axioms BridgeRec.pay
#print axioms bridges_valid
#print axioms pay_covered
#print axioms criterion
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
#print axioms subset
#print axioms strict_phase38
#print axioms strict_phase20

end CollatzConjecture.MixedSignedDonorMultiPhase
