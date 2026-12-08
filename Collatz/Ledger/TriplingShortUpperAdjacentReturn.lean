import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture

open Function

private theorem adjacentReturn_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem adjacentReturn_oddParent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x : ℕ} (hx : Odd x) : P x ↔ P (3 * x + 1) := by
  have he : Even (3 * x + 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hx; omega)
  have h : shortcutStep x = shortcutStep (3 * x + 1) := by
    simp [shortcutStep, Nat.not_even_iff_odd.mpr hx, he]
  have hpx := hp x
  rw [h] at hpx
  exact hpx.trans (hp (3 * x + 1)).symm

private theorem adjacentReturn_replay {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k x : ℕ) : P (1 + 4 ^ k * x) ↔ P (1 + 3 ^ k * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have ht : shortcutStep^[2] (1 + 4 * (4 ^ k * x)) = 1 + 3 * (4 ^ k * x) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow,
        show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    rw [show 4 ^ (k + 1) * x = 4 * (4 ^ k * x) by rw [pow_succ]; ring,
      show 3 ^ (k + 1) * x = 3 ^ k * (3 * x) by rw [pow_succ]; ring]
    rw [show 3 * (4 ^ k * x) = 4 ^ k * (3 * x) by ring] at ht
    exact (adjacentReturn_label hp ht).trans (ih (3 * x))

private theorem adjacentReturn_belowWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (b : ℕ) : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem adjacentReturn_light {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {x : ℕ} (hx : x % 16 = 10 ∨ x % 16 = 11)
    (h1 : x % 4782969 ≠ 1) (h17 : x % 4782969 ≠ 4782952) : W x = x := by
  have avoid (m r : ℕ) (hm : 16 ∣ m) (h10 : r % 16 ≠ 10) (h11 : r % 16 ≠ 11) : x % m ≠ r := by
    intro he
    have h := congrArg (fun n : ℕ => n % 16) he
    rw [Nat.mod_mod_of_dvd _ hm] at h
    exact hx.elim (fun a => h10 (h.symm.trans a)) (fun a => h11 (h.symm.trans a))
  have h16 : x % 16 ≠ 1 := by omega
  have h4 : x % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd x (show 4 ∣ 16 by decide)]
    rcases hx with h | h <;> rw [h] <;> decide
  have hcore : extendedTriplingWeight x = x := by
    simp only [extendedTriplingWeight, avoid 8192 2031 (by decide) (by decide) (by decide),
      h16, h1, h17, avoid 1099511627776 1099511627759 (by decide) (by decide) (by decide),
      avoid 1099511627776 1099511627768 (by decide) (by decide) (by decide),
      avoid 1099511627776 1099511627775 (by decide) (by decide) (by decide),
      avoid 1099511627776 0 (by decide) (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 x hcore (Or.inl h4)
    (avoid 262144 194543 (by decide) (by decide) (by decide))) (adjacentReturn_belowWeight hW x)

/-- The light comparison advancing two positive phase indices. -/
def triplingPositiveTwoIndexBase (i u : ℕ) : ℕ :=
  10 + 2 ^ 21 * (3 ^ (i - 8) * u)

/-- Both ternary charges are the exact rank exceptions for this comparison. -/
theorem triplingPositiveTwoIndex_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (i u : ℕ) (h1 : triplingPositiveTwoIndexBase i u % 4782969 ≠ 1)
    (h17 : triplingPositiveTwoIndexBase i u % 4782969 ≠ 4782952) :
    W (triplingPositiveTwoIndexBase i u) = triplingPositiveTwoIndexBase i u := by
  apply adjacentReturn_light hW _ h1 h17
  left
  unfold triplingPositiveTwoIndexBase
  omega

private theorem adjacentReturn_twoIndexWithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b i u : ℕ} (hi : 10 ≤ i) (hu : Odd u) (hcost : W (triplingPositiveTwoIndexBase i u) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * u) ↔ P (3 ^ (i + 2) * u) := by
  let q := 3 ^ (i - 8) * u
  let c := triplingPositiveTwoIndexBase i u
  have hc : c = 10 + 2 ^ 21 * q := rfl
  have hq9 : 9 ∣ q := by
    exact (show (9 : ℕ) ∣ 3 ^ (i - 8) from Nat.pow_dvd_pow 3 (show 2 ≤ i - 8 by omega)).trans
      (dvd_mul_right _ _)
  have hc9 : c % 9 = 1 := by
    obtain ⟨a, ha⟩ := hq9
    rw [hc, ha]
    omega
  have hpaid := hbelow c (by omega) hc9 hcost
  have hleft : shortcutStep^[5] c = 1 + 4 ^ 8 * (3 * q) := by
    rw [hc, show 2 ^ 21 * q = 2 ^ 5 * (4 ^ 8 * q) by ring, shortcutIterate_add_pow,
      show shortcutStep^[5] 10 = 1 by decide, show shortcutSlope 5 10 = 3 by decide]
    ring
  have hright : shortcutStep^[21] (9 * c - 1) = 1 + 3 ^ 11 * q := by
    rw [show 9 * c - 1 = 89 + 2 ^ 21 * (9 * q) by rw [hc]; omega,
      shortcutIterate_add_pow, show shortcutStep^[21] 89 = 1 by decide,
      show shortcutSlope 21 89 = 3 ^ 9 by decide]
    ring
  have hiPow : (3 : ℕ) ^ i = 3 ^ 8 * 3 ^ (i - 8) :=
    (congrArg (fun n : ℕ => (3 : ℕ) ^ n) (show i = 8 + (i - 8) by omega)).trans (pow_add _ _ _)
  have hiPow' : (3 : ℕ) ^ (i + 2) = 3 ^ 10 * 3 ^ (i - 8) :=
    (congrArg (fun n : ℕ => (3 : ℕ) ^ n) (show i + 2 = 10 + (i - 8) by omega)).trans (pow_add _ _ _)
  have hL : P c ↔ P (3 ^ i * u) := by
    have h := (adjacentReturn_label hp hleft).trans (adjacentReturn_replay hp 8 (3 * q))
    rw [show 1 + 3 ^ 8 * (3 * q) = 3 * (3 ^ i * u) + 1 by dsimp [q]; rw [hiPow]; ring] at h
    exact h.trans (adjacentReturn_oddParent hp (((by decide : Odd 3).pow).mul hu)).symm
  have hR : P (9 * c - 1) ↔ P (3 ^ (i + 2) * u) := by
    have h := adjacentReturn_label hp hright
    rw [show 1 + 3 ^ 11 * q = 3 * (3 ^ (i + 2) * u) + 1 by dsimp [q]; rw [hiPow']; ring] at h
    exact h.trans (adjacentReturn_oddParent hp (((by decide : Odd 3).pow).mul hu)).symm
  exact hL.symm.trans (hpaid.trans hR)

/-- A single admissible light comparison connects the positive phases at indices `i` and `i+2`. -/
theorem triplingPositive_twoIndexBridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b i u : ℕ} (hi : 10 ≤ i) (hu : Odd u) (hcost : triplingPositiveTwoIndexBase i u < b)
    (h1 : triplingPositiveTwoIndexBase i u % 4782969 ≠ 1)
    (h17 : triplingPositiveTwoIndexBase i u % 4782969 ≠ 4782952)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * u) ↔ P (3 ^ (i + 2) * u) :=
  adjacentReturn_twoIndexWithPrice hp hi hu
    ((triplingPositiveTwoIndex_weight hW i u h1 h17).le.trans_lt
      (hcost.trans_le (adjacentReturn_belowWeight hW b))) hbelow

private theorem adjacentReturn_phaseOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b q : ℕ} (hq : Odd q) (hq3 : q % 3 = 0)
    (hcost12 : W (1 + 12 * q) < W b) (hcost24 : W (1 + 24 * q) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * q) ↔ P (9 * q) := by
  have ha := hbelow (1 + 12 * q) (by omega) (by omega) hcost12
  have hb := hbelow (1 + 24 * q) (by omega) (by omega) hcost24
  have hleft := adjacentReturn_replay hp 1 (3 * q)
  rw [show 1 + 4 ^ 1 * (3 * q) = 1 + 12 * q by ring,
    show 1 + 3 ^ 1 * (3 * q) = 3 * (3 * q) + 1 by ring] at hleft
  rw [show 9 * (1 + 12 * q) - 1 = 2 ^ 2 * (27 * q + 2) by omega] at ha
  rw [show 9 * (1 + 24 * q) - 1 = 2 ^ 3 * (3 * (9 * q) + 1) by omega] at hb
  have hr : shortcutStep^[3] (1 + 24 * q) = 27 * q + 2 := by
    rw [show 1 + 24 * q = 1 + 2 ^ 3 * (3 * q) by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide]
    ring
  calc
    P (3 * q) ↔ P (3 * (3 * q) + 1) := adjacentReturn_oddParent hp ((by decide : Odd 3).mul hq)
    _ ↔ P (1 + 12 * q) := hleft.symm
    _ ↔ P (2 ^ 2 * (27 * q + 2)) := ha
    _ ↔ P (27 * q + 2) := adjacentReturn_label hp (shortcutFork_halvings 2 _)
    _ ↔ P (1 + 24 * q) := (adjacentReturn_label hp hr).symm
    _ ↔ P (2 ^ 3 * (3 * (9 * q) + 1)) := hb
    _ ↔ P (3 * (9 * q) + 1) := adjacentReturn_label hp (shortcutFork_halvings 3 _)
    _ ↔ P (9 * q) := (adjacentReturn_oddParent hp ((by decide : Odd 9).mul hq)).symm

/-- A path may use either one-index or two-index steps whenever the corresponding comparisons fit. -/
def TriplingPositivePhaseStep (W : ℕ → ℕ) (b u i j : ℕ) : Prop :=
  (j = i + 1 ∧ 2 ≤ i ∧ W (1 + 12 * (3 ^ (i - 1) * u)) < W b ∧
    W (1 + 24 * (3 ^ (i - 1) * u)) < W b) ∨
  (j = i + 2 ∧ 10 ≤ i ∧ W (triplingPositiveTwoIndexBase i u) < W b)

theorem triplingPositive_phasePath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b u i j : ℕ} (hu : Odd u)
    (hpath : Relation.ReflTransGen (TriplingPositivePhaseStep W b u) i j)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * u) ↔ P (3 ^ j * u) := by
  induction hpath with
  | refl => rfl
  | @tail k l _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with ⟨rfl, hk, h12, h24⟩ | ⟨rfl, hk, hprice⟩
    · let q := 3 ^ (k - 1) * u
      have hq3 : 3 ∣ q := (show (3 : ℕ) ∣ 3 ^ (k - 1) from
        Nat.pow_dvd_pow 3 (show 1 ≤ k - 1 by omega)).trans (dvd_mul_right _ _)
      have h := adjacentReturn_phaseOne hp (((by decide : Odd 3).pow).mul hu)
        (Nat.mod_eq_zero_of_dvd hq3) h12 h24 hbelow
      have hpow : (3 : ℕ) ^ k = 3 * 3 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      change P (3 * q) ↔ P (9 * q) at h
      rw [show 3 * q = 3 ^ k * u by dsimp [q]; rw [hpow]; ring,
        show 9 * q = 3 ^ (k + 1) * u by dsimp [q]; rw [pow_succ, hpow]; ring] at h
      exact h
    · exact adjacentReturn_twoIndexWithPrice hp hk hu hprice hbelow

private theorem adjacentReturn_lowLadder {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {u : ℕ} (hu : Odd u) (hbelow : TriplingAgreementBelowWith W P (2 ^ 38 * u)) :
    P (3 ^ 3 * u) ↔ P (3 ^ 10 * u) := by
  have huPos := hu.pos
  have hcap : 1048576 * (1 + 24 * (3 ^ 8 * u)) < 2 ^ 38 * u := by
    norm_num [Nat.mul_add, Nat.mul_assoc]
    omega
  have hchain (k : ℕ) (hk : k ≤ 7) :
      Relation.ReflTransGen (TriplingPositivePhaseStep W (2 ^ 38 * u) u) 3 (3 + k) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      let q := 3 ^ (3 + k - 1) * u
      have hq : q ≤ 3 ^ 8 * u := Nat.mul_le_mul_right u
        (Nat.pow_le_pow_right (by decide) (show 3 + k - 1 ≤ 8 by omega))
      have htop := hcap.trans_le (adjacentReturn_belowWeight hW (2 ^ 38 * u))
      have hbound (m : ℕ) (hm : m ≤ 24) : W (1 + m * q) < W (2 ^ 38 * u) :=
        (hW.2.1 _).trans_lt ((Nat.mul_le_mul_left 1048576 (Nat.add_le_add_left
          ((Nat.mul_le_mul_right q hm).trans (Nat.mul_le_mul_left 24 hq)) 1)).trans_lt htop)
      rw [Nat.add_succ]
      exact .tail (ih (by omega)) (Or.inl ⟨rfl, by omega, hbound 12 (by decide), hbound 24 (by decide)⟩)
  exact triplingPositive_phasePath hp hu (hchain 7 (by decide)) hbelow

private theorem adjacentReturn_highLadder {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {u : ℕ} (hu : Odd u) (hu81 : u % 81 = 25)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 38 * u)) :
    P (3 ^ 10 * u) ↔ P (3 ^ 18 * u) := by
  have huPos := hu.pos
  have hstep (i : ℕ) (hi : i = 10 ∨ i = 12 ∨ i = 14 ∨ i = 16) :
      P (3 ^ i * u) ↔ P (3 ^ (i + 2) * u) := by
    have hmax : 3 ^ (i - 8) ≤ (3 : ℕ) ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmax' := Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ 21) (Nat.mul_le_mul_right u hmax)) 10
    have hcost' : 10 + 2 ^ 21 * (3 ^ 8 * u) < 2 ^ 38 * u := by
      norm_num [Nat.mul_assoc]
      omega
    have hmod : Nat.ModEq 81 (triplingPositiveTwoIndexBase i u) (triplingPositiveTwoIndexBase i 25) :=
      (((show Nat.ModEq 81 u 25 from hu81).mul_left (3 ^ (i - 8))).mul_left (2 ^ 21)).add_left 10
    have hs : triplingPositiveTwoIndexBase i u % 81 = 10 ∨ triplingPositiveTwoIndexBase i u % 81 = 28 := by
      change triplingPositiveTwoIndexBase i u % 81 = triplingPositiveTwoIndexBase i 25 % 81 at hmod
      rw [hmod]
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    have avoid (r : ℕ) (h10 : r % 81 ≠ 10) (h28 : r % 81 ≠ 28) :
        triplingPositiveTwoIndexBase i u % 4782969 ≠ r := by
      intro he
      have hh := congrArg (fun n : ℕ => n % 81) he
      rw [Nat.mod_mod_of_dvd _ (show 81 ∣ 4782969 by decide)] at hh
      exact hs.elim (fun a => h10 (hh.symm.trans a)) (fun a => h28 (hh.symm.trans a))
    exact triplingPositive_twoIndexBridge hp hW (by omega) hu (hmax'.trans_lt hcost')
      (avoid 1 (by decide) (by decide)) (avoid 4782952 (by decide) (by decide)) hbelow
  exact (hstep 10 (by decide)).trans ((hstep 12 (by decide)).trans
    ((hstep 14 (by decide)).trans (hstep 16 (by decide))))

private theorem adjacentReturn_attachLow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {u : ℕ} (hu : Odd u) (hu81 : u % 81 = 25)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 38 * u)) : P u ↔ P (3 ^ 3 * u) := by
  let j := u / 81
  have hj : u = 25 + 81 * j := by rw [← hu81]; exact (Nat.mod_add_div u 81).symm
  let c := 5689 + 18432 * j
  have hcShape : 9 * c = 2 ^ 11 * u + 1 := by rw [hj]; dsimp [c, j]; omega
  have hcpos : 0 < c := by dsimp [c]; omega
  have hc9 : c % 9 = 1 := by dsimp [c]; omega
  have hcost : 1048576 * c < 2 ^ 38 * u := by rw [hj]; dsimp [c, j]; omega
  have hpay := hbelow c hcpos hc9 ((hW.2.1 c).trans_lt
    (hcost.trans_le (adjacentReturn_belowWeight hW _)))
  have hL : shortcutStep^[3] c = 1 + 4 ^ 4 * u := by
    rw [show c = 5689 + 2 ^ 3 * (2304 * j) by dsimp [c]; ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 5689 = 6401 by decide,
      show shortcutSlope 3 5689 = 9 by decide, hj]
    ring
  have hR : P (9 * c - 1) ↔ P u := by
    rw [hcShape, Nat.add_sub_cancel]
    exact adjacentReturn_label hp (shortcutFork_halvings 11 u)
  have hLow := (adjacentReturn_label hp hL).trans (adjacentReturn_replay hp 4 u)
  rw [show 1 + 3 ^ 4 * u = 3 * (3 ^ 3 * u) + 1 by ring] at hLow
  exact hR.symm.trans (hpay.symm.trans
    (hLow.trans (adjacentReturn_oddParent hp (((by decide : Odd 3).pow).mul hu)).symm))

/-- The protected attachment joins the adjacent lower input to the compressed upper input. -/
theorem triplingAgreement_of_adjacentHighAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : b % 243 = 154)
    (h1 : ((16 * b - 7) / 27) % 4782969 ≠ 1)
    (h17 : ((16 * b - 7) / 27) % 4782969 ≠ 4782952)
    (hbelow : TriplingAgreementBelowWith W P b) : P (b + 1) ↔ P (2 * b - 1) := by
  let j := b / 243
  have hj : b = 154 + 243 * j := by rw [← hb]; exact (Nat.mod_add_div b 243).symm
  let c := 91 + 144 * j
  have hcDef : (16 * b - 7) / 27 = c := by rw [hj]; dsimp [c, j]; omega
  have hcpos : 0 < c := by dsimp [c]; omega
  have hc9 : c % 9 = 1 := by dsimp [c]; omega
  have hc16 : c % 16 = 11 := by dsimp [c]; omega
  have hcost : c < b := by rw [hj]; dsimp [c, j]; omega
  rw [hcDef] at h1 h17
  have hpay := hbelow c hcpos hc9 ((adjacentReturn_light hW (Or.inr hc16) h1 h17).le.trans_lt
    (hcost.trans_le (adjacentReturn_belowWeight hW _)))
  have hL : shortcutStep^[4] c = b + 1 := by
    rw [show c = 91 + 2 ^ 4 * (9 * j) by dsimp [c]; ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 91 = 155 by decide,
      show shortcutSlope 4 91 = 27 by decide, hj]
    ring
  have hR : shortcutStep^[3] (9 * c - 1) = 2 * b - 1 := by
    rw [show 9 * c - 1 = 818 + 2 ^ 3 * (162 * j) by dsimp [c]; omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 818 = 307 by decide,
      show shortcutSlope 3 818 = 3 by decide, hj]
    omega
  exact (adjacentReturn_label hp hL).symm.trans (hpay.trans (adjacentReturn_label hp hR))

/-- At depth 38 the adjacent return is paid by an independent lower attachment and positive phase bridges. -/
def TriplingShortUpperAdjacentCovered (b : ℕ) : Prop :=
  ∃ u : ℕ, b = 2 ^ 38 * u ∧ Odd u ∧ u % 4 = 1 ∧ b % 243 = 154 ∧
    ((16 * b - 7) / 27) % 4782969 ≠ 1 ∧ ((16 * b - 7) / 27) % 4782969 ≠ 4782952

/-- The covered joint return profile descends without an adjacent-pair hypothesis. -/
theorem triplingAgreement_of_shortUpperAdjacentCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingShortUpperAdjacentCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨u, rfl, hu, hu4, h243, h1, h17⟩ := h
  have h81 : (2 ^ 38 * u) % 81 = 73 := by
    rw [← Nat.mod_mod_of_dvd _ (show 81 ∣ 243 by decide), h243]
  have hm : Nat.ModEq 81 (2 ^ 38 * u) 73 := h81
  have hmul := hm.mul_left 7
  rw [← mul_assoc] at hmul
  have hcanon := (show Nat.ModEq 81 (7 * 2 ^ 38) 1 by decide).mul_right u
  have hu81 : u % 81 = 25 := by
    simpa [Nat.ModEq] using hcanon.symm.trans hmul
  have hleft := adjacentReturn_label hp (shortcutFork_halvings 38 u)
  have hw := adjacentReturn_replay hp 19 u
  rw [show 1 + 4 ^ 19 * u = 2 ^ 38 * u + 1 by ring,
    show 1 + 3 ^ 19 * u = 3 * (3 ^ 18 * u) + 1 by ring] at hw
  have hright : P (2 ^ 38 * u + 1) ↔ P (3 ^ 18 * u) :=
    hw.trans (adjacentReturn_oddParent hp (((by decide : Odd 3).pow).mul hu)).symm
  let x := 3 ^ 38 * u
  have hx : (3 * x) % 4 = 3 := by dsimp [x]; omega
  have ht := adaptive_odd_shift 39 u hu.pos
  rw [show (2 : ℕ) ^ 39 * u = 2 * (2 ^ 38 * u) by ring,
    show (3 : ℕ) ^ 39 * u = 3 * x by dsimp [x]; ring] at ht
  have hQ := adaptive_odd_shift 38 (9 * u) (Nat.mul_pos (by decide) hu.pos)
  rw [show (2 : ℕ) ^ 38 * (9 * u) = 9 * (2 ^ 38 * u) by ring,
    show (3 : ℕ) ^ 38 * (9 * u) = 3 * (3 * x) by dsimp [x]; ring] at hQ
  calc
    P (2 ^ 38 * u) ↔ P u := hleft
    _ ↔ P (3 ^ 3 * u) := adjacentReturn_attachLow hp hW hu hu81 hbelow
    _ ↔ P (3 ^ 10 * u) := adjacentReturn_lowLadder hp hW hu hbelow
    _ ↔ P (3 ^ 18 * u) := adjacentReturn_highLadder hp hW hu hu81 hbelow
    _ ↔ P (2 ^ 38 * u + 1) := hright.symm
    _ ↔ P (2 * (2 ^ 38 * u) - 1) := triplingAgreement_of_adjacentHighAttachment hp hW h243 h1 h17 hbelow
    _ ↔ P (3 * x - 1) := adjacentReturn_label hp ht
    _ ↔ P (3 * (3 * x) - 1) := adaptive_free_phase hp hx
    _ ↔ P (9 * (2 ^ 38 * u) - 1) := (adjacentReturn_label hp hQ).symm

#print axioms triplingPositiveTwoIndex_weight
#print axioms triplingPositive_twoIndexBridge
#print axioms triplingPositive_phasePath
#print axioms triplingAgreement_of_adjacentHighAttachment
#print axioms triplingAgreement_of_shortUpperAdjacentCovered

end CollatzConjecture
