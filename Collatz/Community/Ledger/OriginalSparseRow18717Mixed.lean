import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.ForwardSourceReduction
import Collatz.Community.Ledger.TriplingFullHorizonProgression

/-! # Mixed original-wallet Step on a cofinal refinement of sharp row 18717

Part lean-7886bc060845, formalizing note n-0312d1f690 (@kelvinleung) at the unchanged original
sparse rank `OneFamilyChainEndToEnd.V`, with exactly one `Below`, the one at the physical parent.

Row 18717 of `TriplingMersenneSupport.paperRequests` (`row`; the same record as
`OriginalSparseSourceWalletExtension.row18717` of part lean-2376951398c9) has source
`n = 113994523 + 107495424 t` and physical parent `B = 22412235390346 + 21134460321792 t
= 196608 n + 212362`. For every cofactor `t`:

* lower arm, clock 29: `T^29 B = 91298593 + 86093442 t`, positive, below `n`, and
  `196609 · T^29 B ≤ B` (`lower29`, `lower_fee`);
* upper arm, clock 30: `T^30 (9B-1) = 410843668 + 387420489 t = z - 1` with
  `z = T^14 n = 410843669 + 387420489 t` (`upper30`, `source14`, `upper30_eq`);
* for even `t`, `z` is odd, `y = (z+1)/3 - 1 = 136947889 + 129140163 t` is odd, and
  `T^31 (9B-1) = T y` (`upper31`).

On the refinement `t = 960 + 6561 u` the proxy is `y = 124111504369 + 3^25 u`. The specified
inverse block (exponents `exps`, 25 odd inputs, 80 shortcuts, every block input `≡ 4 (mod 9)`)
starts from `Z0 = 177084408394152524136469`, and `T^80 (Z0 + 2^80 u) = y` for every `u`
(`inverse_block`, `block_word`, `block80`). On the CRT class `u = u0 + 3^70 m` (`crt`) the ordinary
ancestor `a = 2^70 (Z+1)/3^70 - 1` has a 70-odd prefix with `T^70 a = Z0 + 2^80 u`
(`ancestor70`), and `0 < a`, `196609 a < B` for every `m ≥ 0` (`ancestor_fee`).

The family `F` takes `m = 1 + 2j`, i.e. the cofactors `t = t₀ + 3^78 (1 + 2j)` (`cof`, `cof_eq`),
which are even. On it `T^151 a = T^31 (9B-1)` (`meeting`): a mixed certificate into the upper orbit,
not a pure inverse into `9B-1`. With the lower receipt this gives literal `StepOn F` (`stepOn`),
through the generic `stepOn_of_paid_meetings`. Then the established wrappers give the exact
residuals: `collatz_iff` (unchanged band, `StepOn (ResidualBand ∧ ¬F)`), `noDivergentOrbit_iff`
(bounded label) and `noNontrivialCycle_iff` (bounded-outside-one label).

The class of sources `N1 + Q1 j` (`source_cof`) has `Q1 = 2^15 · 3^86`; its forced 15-step prefix
`OOEOOOOOOOEOEEO` (the old 14-step prefix plus one odd step, since `z` is odd) is noncontracting, so
`FullHorizonOccupancy.progression_iff` gives cofinally many full-horizon live sources on `F`
(`cofinal_live`).

This is an explicit fixed mixed certificate on an unbounded actual family with an exact complement.
Nothing here asserts that `F` meets the nondegenerate `ResidualBand`. -/

namespace CollatzConjecture.OriginalSparseRow18717Mixed

open Function TriplingOneFamilySparseRequests
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyResidual (StepOn)
open OneFamilyChainEndToEnd (V)
open ForwardSourceReduction (iterate_on_ray)
open TriplingForwardBandResidual (ResidualBand)

/-! ## 1. Generic: paid meetings of both arms -/

/-- An arm whose orbit meets the orbit of a paid positive `x` (`196609 x ≤ B`), at any two clocks,
has the label of `1` under the original `Below` at the sparse parent `B`. -/
theorem label_of_paid_meeting {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B w x i j : ℕ} (sB : Sparse B) (below : TriplingAgreementBelowWith V P B)
    (px : 0 < x) (fee : 196609*x ≤ B) (meet : shortcutStep^[i] w = shortcutStep^[j] x) :
    P w ↔ P 1 := by
  have hw := TriplingR3NativeAdapter.labels hp i w
  have hx := TriplingR3NativeAdapter.labels hp j x
  rw [meet] at hw
  exact hw.trans (hx.symm.trans (OriginalSparseSourceWallet.label_of_sourceWallet hp sB below px
    (OriginalSparseSourceWallet.sourceWallet_of_fee fee)))

/-- **Mixed paid meetings give literal `StepOn`.** Each arm only has to meet the orbit of some paid
positive value; neither arm has to visit the paid interval itself. -/
theorem stepOn_of_paid_meetings {F : ℕ → Prop}
    (paths : ∀ B, 0 < B → Sparse B → F B →
      (∃ x i j, 0 < x ∧ 196609*x ≤ B ∧ shortcutStep^[i] B = shortcutStep^[j] x) ∧
      (∃ y k l, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[k] (upper B) = shortcutStep^[l] y)) :
    StepOn F := by
  intro P hp B pB sB mem below
  obtain ⟨⟨x, i, j, px, fx, mx⟩, y, k, l, py, fy, my⟩ := paths B pB sB mem
  exact (label_of_paid_meeting hp sB below px fx mx).trans
    (label_of_paid_meeting hp sB below py fy my).symm

/-- With `StepOn F`, an invariant label is constant on the positive integers exactly when its
comparisons hold on the sparse band outside `F` (first separation, as in
`OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except`). -/
theorem constant_iff_band_except {F : ℕ → Prop} (closed : StepOn F) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ F B → Q P B := by
  constructor
  · intro all B pB _ _ _
    exact (all B pB).trans (all (upper B) (by dsimp only [upper]; omega)).symm
  · intro remaining n pn
    by_contra different
    obtain ⟨B, pB, sB, band, _, fail, prior⟩ :=
      OriginalSparseComponentSeparation.first_separation hp pn different
    apply fail
    by_cases mem : F B
    · exact closed P hp B pB sB mem
        (OriginalSparseComponentSeparation.below_of_earlier_labels hp sB prior)
    · exact remaining B pB sB band mem

/-- The cycle half with `F` removed from the band. -/
theorem noNontrivialCycle_iff_band_except {F : ℕ → Prop} (closed : StepOn F) :
    NoNontrivialCycle ↔ ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ F B →
      Q OriginalSparseComponentSeparation.BoundedOutsideOne B := by
  have inv (n : ℕ) : OriginalSparseComponentSeparation.BoundedOutsideOne n ↔
      OriginalSparseComponentSeparation.BoundedOutsideOne (shortcutStep n) :=
    and_congr (hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0)
        (n := n) (r := shortcutStep n) (by simp))
      (not_congr (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n))
  exact (OriginalSparseComponentSeparation.noNontrivialCycle_iff_band_labels.trans
    (OriginalSparseComponentSeparation.constant_iff_band_labels inv).symm).trans
    (constant_iff_band_except closed inv)

/-! ## 2. Row 18717: the affine replay for every cofactor -/

/-- Row 18717 of `TriplingMersenneSupport.paperRequests`. -/
def row : RequestRay := ⟨113994523, 107495424, 22412235390346, 21134460321792⟩

theorem parent_eq (t : ℕ) : parent row t = 196608*source row t + 212362 := by
  change 22412235390346 + 21134460321792*t = 196608*(113994523 + 107495424*t) + 212362
  omega

theorem parent_profile (t : ℕ) : parent row t % 144 = 10 := by
  change (22412235390346 + 21134460321792*t) % 144 = 10
  omega

theorem lower_base : shortcutStep^[29] 22412235390346 = 91298593 := by decide +kernel

theorem lower_odds : shortcutOddCount 29 22412235390346 = 7 := by decide +kernel

theorem lower_stride : shortcutSlope 29 22412235390346 * (21134460321792 / 2^29) = 86093442 := by
  rw [shortcutSlope_eq_three_pow, lower_odds]
  norm_num

/-- **Lower arm, clock 29**, for every cofactor. -/
theorem lower29 (t : ℕ) : shortcutStep^[29] (parent row t) = 91298593 + 86093442*t := by
  change shortcutStep^[29] (22412235390346 + 21134460321792*t) = _
  rw [iterate_on_ray (by decide : 2^29 ∣ 21134460321792), lower_base, lower_stride]

theorem lower_pos (t : ℕ) : 0 < shortcutStep^[29] (parent row t) := by
  rw [lower29]
  omega

/-- The lower arm pays by clock 29 at the original fee `196609`. -/
theorem lower_fee (t : ℕ) : 196609*shortcutStep^[29] (parent row t) ≤ parent row t := by
  rw [lower29]
  change _ ≤ 22412235390346 + 21134460321792*t
  omega

theorem lower_lt_source (t : ℕ) : shortcutStep^[29] (parent row t) < source row t := by
  rw [lower29]
  change _ < 113994523 + 107495424*t
  omega

theorem upper_eq (t : ℕ) : upper (parent row t) = 201710118513113 + 190210142896128*t := by
  change 9*(22412235390346 + 21134460321792*t) - 1 = _
  omega

theorem upper_base : shortcutStep^[30] 201710118513113 = 410843668 := by decide +kernel

theorem upper_odds : shortcutOddCount 30 201710118513113 = 7 := by decide +kernel

theorem upper_stride :
    shortcutSlope 30 201710118513113 * (190210142896128 / 2^30) = 387420489 := by
  rw [shortcutSlope_eq_three_pow, upper_odds]
  norm_num

/-- **Upper arm, clock 30**, for every cofactor. -/
theorem upper30 (t : ℕ) :
    shortcutStep^[30] (upper (parent row t)) = 410843668 + 387420489*t := by
  rw [upper_eq, iterate_on_ray (by decide : 2^30 ∣ 190210142896128), upper_base, upper_stride]

theorem source_base : shortcutStep^[14] 113994523 = 410843669 := by decide +kernel

theorem source_odds : shortcutOddCount 14 113994523 = 10 := by decide +kernel

theorem source_stride : shortcutSlope 14 113994523 * (107495424 / 2^14) = 387420489 := by
  rw [shortcutSlope_eq_three_pow, source_odds]
  norm_num

/-- `z = T^14 n`, for every cofactor. -/
theorem source14 (t : ℕ) : shortcutStep^[14] (source row t) = 410843669 + 387420489*t := by
  change shortcutStep^[14] (113994523 + 107495424*t) = _
  rw [iterate_on_ray (by decide : 2^14 ∣ 107495424), source_base, source_stride]

/-- At upper clock 30 the value is `z - 1`, `z = T^14 n`. -/
theorem upper30_eq (t : ℕ) :
    shortcutStep^[30] (upper (parent row t)) = shortcutStep^[14] (source row t) - 1 := by
  rw [upper30, source14]
  omega

/-- The upper representative `y = (z + 1)/3 - 1`. -/
def y (t : ℕ) : ℕ := 136947889 + 129140163*t

theorem y_eq (t : ℕ) : y t = (shortcutStep^[14] (source row t) + 1)/3 - 1 := by
  rw [source14]
  unfold y
  omega

theorem z_odd (s : ℕ) : ¬Even (shortcutStep^[14] (source row (2*s))) := by
  rw [source14, Nat.even_iff]
  omega

theorem y_odd (s : ℕ) : ¬Even (y (2*s)) := by
  unfold y
  rw [Nat.even_iff]
  omega

/-- **Upper clock 31.** For an even cofactor the next upper step is the first step of `y`. -/
theorem upper31 (s : ℕ) :
    shortcutStep^[31] (upper (parent row (2*s))) = shortcutStep (y (2*s)) := by
  rw [show (31 : ℕ) = 30 + 1 from rfl, iterate_succ_apply', upper30]
  have he : Even (410843668 + 387420489*(2*s)) := by
    rw [Nat.even_iff]
    omega
  have ho := y_odd s
  unfold shortcutStep
  rw [ite_eq_left he, ite_eq_right ho]
  unfold y
  omega

/-! ## 3. The specified inverse block -/

/-- The block exponents of the inverse word, in inverse order (starting from `y`'s base). -/
def exps : List ℕ := [2,2,4,4,6,2,4,2,4,2,2,2,2,2,4,2,4,6,6,2,4,2,2,2,6]

/-- One inverse block `x ↦ (2^a x - 1)/3`: `a - 1` even predecessors, then one odd predecessor. -/
def invBlock (x a : ℕ) : ℕ := (2^a*x - 1)/3

/-- Every block input satisfies `2^a x ≡ 4 (mod 9)`. -/
def admissible : ℕ → List ℕ → Bool
  | _, [] => true
  | x, a :: as => (2^a*x) % 9 == 4 && admissible (invBlock x a) as

/-- The forward parity bits of the first `k` shortcut steps (`true` = odd input). -/
def bits (k x : ℕ) : List Bool := (List.range k).map (fun i => shortcutStep^[i] x % 2 == 1)

/-- The forward word of an inverse block list: blocks `O E^(a-1)`, in forward order. -/
def blockWord (es : List ℕ) : List Bool :=
  es.reverse.flatMap (fun a => true :: List.replicate (a-1) false)

/-- The base of the precursor `Z(u) = Z0 + 2^80 u`. -/
def Z0 : ℕ := 177084408394152524136469

theorem exps_count : exps.length = 25 ∧ exps.sum = 80 := by decide

/-- The 25 inverse blocks from `y`'s base `124111504369` end at `Z0`. -/
theorem inverse_block : exps.foldl invBlock 124111504369 = Z0 := by decide +kernel

theorem inverse_admissible : admissible 124111504369 exps = true := by decide +kernel

/-- The forward word from `Z0` is exactly the specified block word. -/
theorem block_word : bits 80 Z0 = blockWord exps := by decide +kernel

theorem block_odds : shortcutOddCount 80 Z0 = 25 := by decide +kernel

theorem block_base : shortcutStep^[80] Z0 = 124111504369 := by decide +kernel

theorem block_slope : shortcutSlope 80 Z0 = 847288609443 := by
  rw [shortcutSlope_eq_three_pow, block_odds]
  norm_num

/-- **The inverse block for every `u`**: `T^80 (Z0 + 2^80 u) = y (960 + 6561 u)`. -/
theorem block80 (u : ℕ) : shortcutStep^[80] (Z0 + 2^80*u) = y (960 + 6561*u) := by
  rw [iterate_on_ray (a := Z0) (b := 2^80) (j := 80) (dvd_refl _), block_base,
    Nat.div_self (by positivity), block_slope]
  unfold y
  omega

/-! ## 4. The exact CRT class and the 70-odd prefix -/

/-- `u0 ≡ -(Z0 + 1) · 2^{-80} (mod 3^70)`. -/
def u0 : ℕ := 1890350965641419438954820898096567

/-- `(Z0 + 1 + 2^80 u0)/3^70`. -/
def W0 : ℕ := 912965289586964311628038

theorem crt : Z0 + 1 + 2^80*u0 = 3^70*W0 := by
  unfold Z0 u0 W0
  norm_num

theorem u0_lt : u0 < 3^70 := by
  unfold u0
  norm_num

/-- The ordinary ancestor on the class `u = u0 + 3^70 m`: `a = 2^70 (Z(u) + 1)/3^70 - 1`. -/
def ancestor (m : ℕ) : ℕ := 2^70*(W0 + 2^80*m) - 1

theorem ancestor_add_one (m : ℕ) : ancestor m + 1 = 2^70*(W0 + 2^80*m) := by
  have pos : 0 < 2^70*(W0 + 2^80*m) :=
    Nat.mul_pos (by positivity) (Nat.add_pos_left (by unfold W0; norm_num) _)
  unfold ancestor
  omega

theorem ancestor_allOdd (m : ℕ) : AllOddShortcutPrefix 70 (ancestor m) :=
  allOddShortcutPrefix_of_dvd_add_one ⟨W0 + 2^80*m, ancestor_add_one m⟩

/-- **The 70-odd prefix**: `T^70 a = Z(u)` with `u = u0 + 3^70 m`. -/
theorem ancestor70 (m : ℕ) : shortcutStep^[70] (ancestor m) = Z0 + 2^80*(u0 + 3^70*m) := by
  have h := shortcutIterate_add_one_of_allOdd (ancestor_allOdd m)
  rw [ancestor_add_one] at h
  have h2 : shortcutStep^[70] (ancestor m) + 1 = 3^70*(W0 + 2^80*m) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^70 by positivity)
    rw [h]
    ring
  have h3 : 3^70*(W0 + 2^80*m) = Z0 + 2^80*(u0 + 3^70*m) + 1 := by
    rw [mul_add, ← crt]
    ring
  exact Nat.add_right_cancel (h2.trans h3)

theorem ancestor_pos (m : ℕ) : 0 < ancestor m := by
  have h := ancestor_add_one m
  have big : 2 ≤ 2^70*(W0 + 2^80*m) :=
    le_trans (by unfold W0; norm_num) (Nat.mul_le_mul_left _ (Nat.le_add_right W0 (2^80*m)))
  omega

/-- **The fee**: `196609 a < B` on the whole class `u = u0 + 3^70 m`, `m ≥ 0`. -/
theorem ancestor_fee (m : ℕ) : 196609*ancestor m < parent row (960 + 6561*(u0 + 3^70*m)) := by
  have h1 := ancestor_add_one m
  have e1 : 2^70*(W0 + 2^80*m) = 2^70*W0 + 2^150*m := by ring
  have h2 : 196609*(2^70*W0) ≤ 22412235390346 + 21134460321792*(960 + 6561*u0) := by
    unfold W0 u0
    norm_num
  have h3 : 196609*(2^150*m) ≤ 21134460321792*6561*3^70*m := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right m (by norm_num)
  have e2 : parent row (960 + 6561*(u0 + 3^70*m)) =
      22412235390346 + 21134460321792*(960 + 6561*u0) + 21134460321792*6561*3^70*m := by
    change 22412235390346 + 21134460321792*(960 + 6561*(u0 + 3^70*m)) = _
    ring
  rw [e2]
  rw [e1] at h1
  omega

/-! ## 5. The family and the mixed meeting -/

/-- The family's cofactors: `t = 960 + 6561 u`, `u = u0 + 3^70 (1 + 2j)`. -/
def cof (j : ℕ) : ℕ := 960 + 6561*(u0 + 3^70*(1 + 2*j))

/-- `t₀ = 960 + 6561 u0`. -/
def t0 : ℕ := 12402592685573352938982579912411577047

/-- The cofactors are `t = t₀ + 3^78 (1 + 2j)`. -/
theorem cof_eq (j : ℕ) : cof j = t0 + 3^78*(1 + 2*j) := by
  have h : t0 = 960 + 6561*u0 := by
    unfold t0 u0
    norm_num
  rw [h]
  unfold cof
  ring

/-- `(u0 + 3^70)/2`. -/
def V0 : ℕ := 2196753235317330520135196442091208

/-- Every cofactor of the family is even. -/
theorem cof_even (j : ℕ) : cof j = 2*(480 + 6561*(V0 + 3^70*j)) := by
  have h : u0 + 3^70 = 2*V0 := by
    unfold u0 V0
    norm_num
  have e : u0 + 3^70*(1 + 2*j) = 2*(V0 + 3^70*j) := by
    rw [mul_add, mul_one, ← add_assoc, h]
    ring
  unfold cof
  rw [e]
  ring

/-- **The mixed meeting**: `T^151 a = T^31 (9B - 1)` for every member of the family. -/
theorem meeting (j : ℕ) :
    shortcutStep^[151] (ancestor (1 + 2*j)) = shortcutStep^[31] (upper (parent row (cof j))) := by
  have h31 := upper31 (480 + 6561*(V0 + 3^70*j))
  rw [← cof_even] at h31
  rw [h31, show (151 : ℕ) = 1 + (80 + 70) from rfl, iterate_add_apply, iterate_add_apply,
    ancestor70, block80]
  rfl

/-- The family `F` of physical parents on row 18717 at the cofactors `cof j`. -/
def F (B : ℕ) : Prop := ∃ j, B = parent row (cof j)

/-- The paid ancestor at a member of `F`. -/
theorem fee_cof (j : ℕ) : 196609*ancestor (1 + 2*j) ≤ parent row (cof j) :=
  (ancestor_fee (1 + 2*j)).le

/-- Both paid receipts at every member of `F`: the lower arm visits `T^29 B` (clock 29), the upper
arm meets the orbit of the ancestor (clocks 31 and 151). -/
theorem paths {B : ℕ} (hB : F B) :
    (∃ x i k, 0 < x ∧ 196609*x ≤ B ∧ shortcutStep^[i] B = shortcutStep^[k] x) ∧
    (∃ a k l, 0 < a ∧ 196609*a ≤ B ∧ shortcutStep^[k] (upper B) = shortcutStep^[l] a) := by
  obtain ⟨j, rfl⟩ := hB
  refine ⟨⟨shortcutStep^[29] (parent row (cof j)), 29, 0, lower_pos (cof j), lower_fee (cof j),
    (iterate_zero_apply shortcutStep _).symm⟩,
    ⟨ancestor (1 + 2*j), 31, 151, ancestor_pos (1 + 2*j), fee_cof j, (meeting j).symm⟩⟩

/-! ## 6. Step and the exact residuals -/

/-- **Literal original-wallet Step on `F`.** -/
theorem stepOn : StepOn F := stepOn_of_paid_meetings (fun _ _ _ hB => paths hB)

/-- The full statement is exactly Step on the unchanged band outside `F`. -/
theorem collatz_iff :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (fun B => ResidualBand B ∧ ¬ F B) :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn

/-- `noDivergentOrbit` is exactly the bounded label on the band outside `F`. -/
theorem noDivergentOrbit_iff :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ F B → Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except stepOn

/-- `noNontrivialCycle` is exactly the bounded-outside-one label on the band outside `F`. -/
theorem noNontrivialCycle_iff :
    NoNontrivialCycle ↔ ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ F B →
      Q OriginalSparseComponentSeparation.BoundedOutsideOne B :=
  noNontrivialCycle_iff_band_except stepOn

/-! ## 7. Cofinally many live sources on `F` (forced source depth 15) -/

/-- The source at `cof 0`. -/
def N1 : ℕ := 3098641158194871447225784189678154235305224987

/-- The source stride of the family, `107495424 · 2 · 3^78 = 2^15 · 3^86`. -/
def Q1 : ℕ := 3530838397519730379896411266759177796030595072

theorem source_cof (j : ℕ) : source row (cof j) = N1 + Q1*j := by
  change 113994523 + 107495424*(960 + 6561*(u0 + 3^70*(1 + 2*j))) = N1 + Q1*j
  unfold u0 N1 Q1
  ring

theorem Q1_eq : Q1 = 2^15*3^86 := by
  unfold Q1
  norm_num

theorem Q1_factorization : Q1.factorization 2 = 15 := by
  rw [Q1_eq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

/-- The forced 15-step prefix of the class: the old 14-step word and one more odd step. -/
theorem source_word : bits 15 N1 =
    [true, true, false, true, true, true, true, true, true, true, false, true, false, false,
      true] := by
  decide +kernel

/-- Every forced prefix of the class is noncontracting. -/
theorem prefixes : ∀ i ≤ Q1.factorization 2, 2^i ≤ shortcutSlope i N1 := by
  rw [Q1_factorization]
  decide +kernel

/-- **Cofinal live sources on `F`.** -/
theorem cofinal_live (K : ℕ) :
    ∃ j, K < source row (cof j) ∧ FullHorizonOccupancy.Live (source row (cof j)) := by
  obtain ⟨n, hK, hmod, live⟩ :=
    (FullHorizonOccupancy.progression_iff N1 Q1 (by unfold Q1; norm_num)).mpr prefixes (K + N1)
  have hdvd : Q1 ∣ n - N1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have hn : source row (cof ((n - N1)/Q1)) = n := by
    rw [source_cof, Nat.mul_div_cancel' hdvd]
    omega
  refine ⟨(n - N1)/Q1, ?_, ?_⟩
  · rw [hn]
    omega
  · rw [hn]
    exact live

#print axioms stepOn_of_paid_meetings
#print axioms constant_iff_band_except
#print axioms noNontrivialCycle_iff_band_except
#print axioms upper31
#print axioms block80
#print axioms inverse_block
#print axioms block_word
#print axioms ancestor70
#print axioms ancestor_fee
#print axioms meeting
#print axioms stepOn
#print axioms collatz_iff
#print axioms noDivergentOrbit_iff
#print axioms noNontrivialCycle_iff
#print axioms cofinal_live

end CollatzConjecture.OriginalSparseRow18717Mixed
