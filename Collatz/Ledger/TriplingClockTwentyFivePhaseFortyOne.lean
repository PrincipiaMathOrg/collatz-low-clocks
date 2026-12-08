import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

structure TriplingClockTwentyFivePhaseFortyOneProfile where
  width : ℕ
  cofactor : EarlySignedAffine
  landing : EarlySignedAffine
  steps : List TriplingFundedAffineStep

/-- The three exact halving counts of `3 * v + 1` between two and four. -/
def triplingClockTwentyFivePhaseFortyOneProfile (i : Fin 3) : TriplingClockTwentyFivePhaseFortyOneProfile :=
  match i.val with
  | 0 => ⟨3, ⟨1132410763483410460369, 2626055739156296621016⟩,
      ⟨19637735131958412700, 45539824161222844416⟩,
      [⟨⟨251646836329646768971, 583567942034732582448⟩, true, false, 0, 1⟩,
       ⟨⟨125823418164823384486, 291783971017366291224⟩, true, false, 4, 3⟩,
       ⟨⟨161081178660293050324, 373546567492618420224⟩, false, false, 3, 62⟩,
       ⟨⟨13091823421305608467, 30359882774148562944⟩, true, false, 62, 14⟩]⟩
  | 1 => ⟨4, ⟨2445438633061558770877, 5252111478312593242032⟩,
      ⟨42407647212569834908, 91079648322445688832⟩,
      [⟨⟨543430807347013060195, 1167135884069465164896⟩, true, false, 0, 1⟩,
       ⟨⟨322033071020452183819, 691636079448571949568⟩, true, false, 5, 9⟩,
       ⟨⟨347854462406602260436, 747093134985236840448⟩, false, false, 9, 63⟩,
       ⟨⟨28271764808379889939, 60719765548297125888⟩, true, false, 63, 15⟩]⟩
  | _ => ⟨5, ⟨10323605850530448633925, 10504222956625186484064⟩,
      ⟨179027119696238368156, 182159296644891377664⟩,
      [⟨⟨2294134633451210807539, 2334271768138930329792⟩, true, false, 0, 1⟩,
       ⟨⟨1359487190193310108171, 1383272158897143899136⟩, true, false, 6, 10⟩,
       ⟨⟨1432216957569906945232, 1457274373159131021312⟩, true, false, 10, 18⟩,
       ⟨⟨119351413130825578771, 121439531096594251776⟩, true, false, 18, 16⟩]⟩

def TriplingClockTwentyFivePhaseFortyOneProfile.budget
    (p : TriplingClockTwentyFivePhaseFortyOneProfile) : EarlySignedAffine :=
  ⟨p.cofactor.seed / 4, p.cofactor.stride / 4⟩

private def clock25Phase41ReplayEnd (a : EarlySignedAffine) : List (ℕ × EarlySignedAffine) → EarlySignedAffine
  | [] => a
  | (_, b) :: rest => clock25Phase41ReplayEnd b rest

private def clock25Phase41ReplayCheck (a : EarlySignedAffine) : List (ℕ × EarlySignedAffine) → Bool
  | [] => true
  | (k, b) :: rest => earlySignedCheck ⟨0, 0⟩ b 0 (k, 0) a [] && clock25Phase41ReplayCheck b rest

private theorem clock25Phase41ReplayLabel {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {j b : ℕ} (hbelow : TriplingAgreementBelowWith W P b)
    (a : EarlySignedAffine) (path : List (ℕ × EarlySignedAffine))
    (h : clock25Phase41ReplayCheck a path = true) :
    P (a.value j) ↔ P ((clock25Phase41ReplayEnd a path).value j) := by
  induction path generalizing a with
  | nil => rfl
  | cons p path ih =>
    rcases p with ⟨k, x⟩
    simp only [clock25Phase41ReplayCheck, Bool.and_eq_true] at h
    have hzero : (⟨0, 0⟩ : EarlySignedAffine).value j ≤ b := by simp [EarlySignedAffine.value]
    exact (earlySignedCheck_sound hp hW h.1 j hzero hbelow).trans (ih x h.2)

private theorem clock25Phase41Bridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {j b : ℕ} (hbelow : TriplingAgreementBelowWith W P b)
    {a c : EarlySignedAffine} (left right : List (ℕ × EarlySignedAffine))
    (hl : clock25Phase41ReplayCheck a left = true) (hr : clock25Phase41ReplayCheck c right = true)
    (hm : clock25Phase41ReplayEnd a left = clock25Phase41ReplayEnd c right) :
    P (a.value j) ↔ P (c.value j) := by
  have ha := clock25Phase41ReplayLabel hp hW (j := j) hbelow a left hl
  rw [hm] at ha
  exact ha.trans (clock25Phase41ReplayLabel hp hW (j := j) hbelow c right hr).symm

private theorem clock25Phase41R2 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W) {j b : ℕ}
    (hbudget : (triplingClockTwentyFivePhaseFortyOneProfile 0).budget.value j ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let p := triplingClockTwentyFivePhaseFortyOneProfile 0
    P (p.cofactor.value j) ↔ P (p.landing.value j) := by
  let p := triplingClockTwentyFivePhaseFortyOneProfile 0
  let c₁ : EarlySignedAffine := ⟨125823418164823384486, 291783971017366291224⟩
  let c₂ : EarlySignedAffine := ⟨161081178660293050324, 373546567492618420224⟩
  let q₂ : EarlySignedAffine := ⟨1449730607942637452915, 3361919107433565782016⟩
  let c₃ : EarlySignedAffine := ⟨13091823421305608467, 30359882774148562944⟩
  let q₃ : EarlySignedAffine := ⟨117826410791750476202, 273238944967337066496⟩
  have hfirst : P (p.cofactor.value j) ↔ P (c₁.value j) :=
    triplingAgreement_of_fundedAffineCheck hp hW (b := p.budget) (target := c₁) (start := p.cofactor)
      (rows := p.steps.take 2) (finish := (0, 0)) (by decide) hbudget hbelow
  have hentry : P (c₁.value j) ↔ P (c₂.value j) :=
    clock25Phase41Bridge hp hW (a := c₁) (c := c₂) hbelow [(3, ⟨141551345435426307548, 328256967394537077627⟩)]
      [(16, ⟨145136757182489690111, 336571521970697404416⟩),
       (16, ⟨95331748859853817377131, 221073919720733357899776⟩),
       (16, ⟨3181313091377262857114, 7377451514118100795392⟩),
       (14, ⟨141551345435426307548, 328256967394537077627⟩)] (by decide) (by decide) rfl
  have hpaid : P (c₂.value j) ↔ P (q₂.value j) :=
    triplingAgreement_of_fundedAffineCheck hp hW (b := p.budget) (target := q₂) (start := c₂)
      (rows := [⟨c₂, false, false, 0, 0⟩]) (finish := (0, 0)) (by decide) hbudget hbelow
  have hexit : P (q₂.value j) ↔ P (q₃.value j) :=
    clock25Phase41Bridge hp hW (a := q₂) (c := q₃) hbelow
      [(16, ⟨48378919060829896691, 112190507323565801472⟩),
       (16, ⟨43590191522566903229, 101085468550861160448⟩),
       (16, ⟨39275470263916825397, 91079648322445688832⟩),
       (14, ⟨582515824837145300, 1350851717672992089⟩)]
      [(14, ⟨582515824837145300, 1350851717672992089⟩)] (by decide) (by decide) rfl
  have hlast : P (q₃.value j) ↔ P (p.landing.value j) :=
    triplingAgreement_of_fundedAffineCheck hp hW (b := p.budget) (target := p.landing) (start := q₃)
      (rows := [⟨c₃, true, false, 0, 0⟩]) (finish := (12, 11)) (by decide) hbudget hbelow
  exact hfirst.trans (hentry.trans (hpaid.trans (hexit.trans hlast)))

private theorem clock25Phase41R3 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W) {j b : ℕ}
    (hbudget : (triplingClockTwentyFivePhaseFortyOneProfile 1).budget.value j ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let p := triplingClockTwentyFivePhaseFortyOneProfile 1
    P (p.cofactor.value j) ↔ P (p.landing.value j) := by
  let p := triplingClockTwentyFivePhaseFortyOneProfile 1
  let c₁ : EarlySignedAffine := ⟨322033071020452183819, 691636079448571949568⟩
  let c₂ : EarlySignedAffine := ⟨347854462406602260436, 747093134985236840448⟩
  let q₂ : EarlySignedAffine := ⟨3130690161659420343923, 6723838214867131564032⟩
  let c₃ : EarlySignedAffine := ⟨28271764808379889939, 60719765548297125888⟩
  let q₃ : EarlySignedAffine := ⟨254445883275419009450, 546477889934674132992⟩
  have hfirst : P (p.cofactor.value j) ↔ P (c₁.value j) :=
    triplingAgreement_of_fundedAffineCheck hp hW (b := p.budget) (target := c₁) (start := p.cofactor)
      (rows := p.steps.take 2) (finish := (0, 0)) (by decide) hbudget hbelow
  have hentry : P (c₁.value j) ↔ P (c₂.value j) :=
    clock25Phase41Bridge hp hW (a := c₁) (c := c₂) hbelow [(9, ⟨152839914566347423181, 328256967394537077627⟩)]
      [(16, ⟨313422518167838392319, 673143043941394808832⟩),
       (16, ⟨205868708720220496327019, 442147839441466715799552⟩),
       (16, ⟨6870038848436313254810, 14754903028236201590784⟩),
       (15, ⟨152839914566347423181, 328256967394537077627⟩)] (by decide) (by decide) rfl
  have hpaid : P (c₂.value j) ↔ P (q₂.value j) :=
    triplingAgreement_of_fundedAffineCheck hp hW (b := p.budget) (target := q₂) (start := c₂)
      (rows := [⟨c₂, false, false, 0, 0⟩]) (finish := (0, 0)) (by decide) hbudget hbelow
  have hexit : P (q₂.value j) ↔ P (q₃.value j) :=
    clock25Phase41Bridge hp hW (a := q₂) (c := q₃) hbelow
      [(16, ⟨104474172722612797427, 224381014647131602944⟩),
       (16, ⟨94132925797997483453, 202170937101722320896⟩),
       (16, ⟨84815294425139669813, 182159296644891377664⟩),
       (15, ⟨209656947278940224, 450283905890997363⟩)]
      [(15, ⟨209656947278940224, 450283905890997363⟩)] (by decide) (by decide) rfl
  have hlast : P (q₃.value j) ↔ P (p.landing.value j) :=
    triplingAgreement_of_fundedAffineCheck hp hW (b := p.budget) (target := p.landing) (start := q₃)
      (rows := [⟨c₃, true, false, 0, 0⟩]) (finish := (12, 11)) (by decide) hbudget hbelow
  exact hfirst.trans (hentry.trans (hpaid.trans (hexit.trans hlast)))

private theorem clock25Phase41ChartSound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (i : Fin 3) {j b : ℕ} (hbudget : (triplingClockTwentyFivePhaseFortyOneProfile i).budget.value j ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let p := triplingClockTwentyFivePhaseFortyOneProfile i
    P (p.cofactor.value j) ↔ P (p.landing.value j) := by
  fin_cases i
  · exact clock25Phase41R2 hp hW hbudget hbelow
  · exact clock25Phase41R3 hp hW hbudget hbelow
  · exact triplingAgreement_of_fundedAffineCheck hp hW
      (b := (triplingClockTwentyFivePhaseFortyOneProfile 2).budget)
      (target := (triplingClockTwentyFivePhaseFortyOneProfile 2).landing)
      (start := (triplingClockTwentyFivePhaseFortyOneProfile 2).cofactor)
      (rows := (triplingClockTwentyFivePhaseFortyOneProfile 2).steps) (finish := (12, 11))
      (by decide) hbudget hbelow

private theorem clock25Phase41Arithmetic (i : Fin 3) :
    let p := triplingClockTwentyFivePhaseFortyOneProfile i
    p.cofactor.stride = 2 ^ p.width * 3 ^ 43 ∧ p.cofactor.seed < p.cofactor.stride ∧
      (1 + 2 ^ 25 * p.cofactor.seed) % 3 ^ 43 = (3 ^ 41 * 7) % 3 ^ 43 ∧
      4 * p.budget.seed ≤ p.cofactor.seed ∧ 4 * p.budget.stride = p.cofactor.stride ∧
      3 ^ 10 * p.landing.seed = 104444 + 2 ^ 10 * p.cofactor.seed ∧
      3 ^ 10 * p.landing.stride = 2 ^ 10 * p.cofactor.stride := by
  fin_cases i <;> decide

/-- At the exact binary and ternary progression for the selected halving
count, all four protected comparisons fit within `v / 4`. -/
theorem triplingAgreement_of_clockTwentyFivePhaseFortyOneCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (i : Fin 3) {b v : ℕ}
    (hres : v % (triplingClockTwentyFivePhaseFortyOneProfile i).cofactor.stride =
      (triplingClockTwentyFivePhaseFortyOneProfile i).cofactor.seed)
    (hprice : v ≤ 4 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let p := triplingClockTwentyFivePhaseFortyOneProfile i
  let j := v / p.cofactor.stride
  obtain ⟨_, _, _, hpSeed, hpSlope, hFSeed, hFSlope⟩ := clock25Phase41Arithmetic i
  have hv : p.cofactor.value j = v := by
    change p.cofactor.seed + p.cofactor.stride * j = v
    rw [← hres]
    exact Nat.mod_add_div _ _
  have hb : p.budget.value j ≤ b := by
    have h : 4 * p.budget.value j ≤ v := calc
      _ = 4 * p.budget.seed + (4 * p.budget.stride) * j := by
        rw [EarlySignedAffine.value, Nat.mul_add, ← Nat.mul_assoc]
      _ ≤ p.cofactor.seed + p.cofactor.stride * j := by
        rw [hpSlope]
        exact Nat.add_le_add_right hpSeed _
      _ = v := hv
    exact Nat.le_of_mul_le_mul_left (h.trans hprice) (by decide)
  have hF : 3 ^ 10 * p.landing.value j = 104444 + 2 ^ 10 * v := calc
    _ = 3 ^ 10 * p.landing.seed + (3 ^ 10 * p.landing.stride) * j := by
      rw [EarlySignedAffine.value, Nat.mul_add, ← Nat.mul_assoc]
    _ = 104444 + 2 ^ 10 * p.cofactor.value j := by
      rw [hFSeed, hFSlope, EarlySignedAffine.value, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
    _ = _ := by rw [hv]
  have h := clock25Phase41ChartSound hp hW i hb hbelow
  change P (p.cofactor.value j) ↔ P (p.landing.value j) at h
  rw [hv] at h
  rw [← hF, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  exact h.symm

def TriplingClockTwentyFivePhaseFortyOneCovered (v : ℕ) : Prop :=
  4 ∣ 3 * v + 1 ∧ ¬ 32 ∣ 3 * v + 1

private theorem clock25Phase41SmallResidue : ∀ x : Fin 32, (3 * x.val + 1) % 4 = 0 →
    (3 * x.val + 1) % 32 ≠ 0 → x.val % 8 = 1 ∨ x.val % 16 = 13 ∨ x.val = 5 := by decide

private theorem clock25Phase41Select {v : ℕ} (hcover : TriplingClockTwentyFivePhaseFortyOneCovered v) :
    ∃ i : Fin 3, let p := triplingClockTwentyFivePhaseFortyOneProfile i
      Nat.ModEq (2 ^ p.width) v p.cofactor.seed := by
  obtain ⟨hfour, hthirtyTwo⟩ := hcover
  rw [Nat.dvd_iff_mod_eq_zero] at hfour hthirtyTwo
  have hv : Nat.ModEq 32 (v % 32) v := Nat.mod_mod v 32
  have h4eq : (3 * (v % 32) + 1) % 4 = (3 * v + 1) % 4 :=
    ((hv.of_dvd (by decide : 4 ∣ 32)).mul_left 3).add_right 1
  have h32eq : (3 * (v % 32) + 1) % 32 = (3 * v + 1) % 32 := (hv.mul_left 3).add_right 1
  have h := clock25Phase41SmallResidue ⟨v % 32, Nat.mod_lt v (by decide)⟩
    (h4eq.trans hfour) (fun he => hthirtyTwo (h32eq.symm.trans he))
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 32), Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)] at h
  rcases h with h | h | h
  · refine ⟨0, ?_⟩
    change v % 8 = 1132410763483410460369 % 8
    rwa [show 1132410763483410460369 % 8 = 1 by decide]
  · refine ⟨1, ?_⟩
    change v % 16 = 2445438633061558770877 % 16
    rwa [show 2445438633061558770877 % 16 = 13 by decide]
  · refine ⟨2, ?_⟩
    change v % 32 = 10323605850530448633925 % 32
    rwa [show 10323605850530448633925 % 32 = 5 by decide]

private theorem clock25Phase41AdmissibleOddPart : ∀ x : Fin 9, (4 * x.val) % 9 = 1 → x.val = 7 := by decide

private theorem clock25Phase41Ternary {u v : ℕ}
    (hshape : 3 ^ 41 * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ 38 * u) % 9 = 1) :
    Nat.ModEq (3 ^ 43) (1 + 2 ^ 25 * v) (3 ^ 41 * 7) := by
  have hreduce : (4 * (u % 9)) % 9 = 1 := by
    rwa [Nat.mul_mod, show (2 : ℕ) ^ 38 % 9 = 4 by decide] at hadm
  have hu : Nat.ModEq 9 u 7 := by
    change u % 9 = 7 % 9
    exact (clock25Phase41AdmissibleOddPart ⟨u % 9, Nat.mod_lt u (by decide)⟩ hreduce).trans (by decide)
  have hm := hu.mul_left' (3 ^ 41)
  have he : (3 : ℕ) ^ 41 * 9 = 3 ^ 43 := by
    calc
      _ = 3 ^ 41 * 3 ^ 2 := rfl
      _ = _ := (pow_add 3 41 2).symm
  rw [he, hshape] at hm
  exact hm

private theorem clock25Phase41CofactorResidue (i : Fin 3) {u v : ℕ}
    (hshape : 3 ^ 41 * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ 38 * u) % 9 = 1)
    (hbinary : let p := triplingClockTwentyFivePhaseFortyOneProfile i
      Nat.ModEq (2 ^ p.width) v p.cofactor.seed) :
    let p := triplingClockTwentyFivePhaseFortyOneProfile i
    v % p.cofactor.stride = p.cofactor.seed := by
  let p := triplingClockTwentyFivePhaseFortyOneProfile i
  change v % p.cofactor.stride = p.cofactor.seed
  obtain ⟨hs, ht, hseed, _⟩ := clock25Phase41Arithmetic i
  have hseed' : Nat.ModEq (3 ^ 43) (1 + 2 ^ 25 * p.cofactor.seed) (3 ^ 41 * 7) := hseed
  have he := (clock25Phase41Ternary hshape hadm).trans hseed'.symm
  have hcop : Nat.Coprime (3 ^ 43) (2 ^ 25) := ((by decide : Nat.Coprime 3 2).pow_left 43).pow_right 25
  have htri := (Nat.ModEq.add_left_cancel' 1 he).cancel_left_of_coprime hcop
  have hboth : Nat.ModEq (2 ^ p.width * 3 ^ 43) v p.cofactor.seed := (Nat.modEq_and_modEq_iff_modEq_mul
    (((by decide : Nat.Coprime 2 3).pow_left p.width).pow_right 43)).mp ⟨hbinary, htri⟩
  rw [← hs] at hboth
  change v % p.cofactor.stride = p.cofactor.seed % p.cofactor.stride at hboth
  exact hboth.trans (Nat.mod_eq_of_lt ht)

/-- The phase-41 depth-38 fork returns at clock 25 when `3 * v + 1`
has two, three, or four initial halvings. -/
theorem triplingAgreement_of_clockTwentyFivePhaseFortyOneReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (hshape : 3 ^ 41 * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ 38 * u) % 9 = 1)
    (hcover : TriplingClockTwentyFivePhaseFortyOneCovered v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 38 * u)) :
    P (2 ^ 38 * u) ↔ P (9 * (2 ^ 38 * u) - 1) := by
  obtain ⟨i, hbinary⟩ := clock25Phase41Select hcover
  have hprice : v ≤ 4 * (2 ^ 38 * u) := by
    have hb : 3 ^ 41 * (2 ^ 38 * u) = 2 ^ 38 + 2 ^ 63 * v := by
      rw [Nat.mul_left_comm, hshape, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← pow_add]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ 41)
    rw [Nat.mul_left_comm (3 ^ 41) 4, hb]
    calc
      _ ≤ (4 * 2 ^ 63) * v := Nat.mul_le_mul_right v (by decide)
      _ = 4 * (2 ^ 63 * v) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have h := triplingAgreement_of_clockTwentyFivePhaseFortyOneCofactor hp hW i
    (clock25Phase41CofactorResidue i hshape hadm hbinary) hprice hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW (d := 38) (D := 41) (g := 25) (by decide)
    (by decide) (by decide) (by decide) hshape hadm h hbelow

#print axioms triplingAgreement_of_clockTwentyFivePhaseFortyOneCofactor
#print axioms triplingAgreement_of_clockTwentyFivePhaseFortyOneReturn

end CollatzConjecture
