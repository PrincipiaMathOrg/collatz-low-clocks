import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

private theorem oddRunInterval_label {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {i x y : ℕ}
    (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The actual odd run from the normalized upper arm, followed by any
available halvings, preserves its label. -/
theorem triplingOrdinaryOddRun_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {v r H t y : ℕ}
    (hrun : v + 1 = 2 ^ r * t) (hhalf : 3 ^ r * t = 1 + 2 ^ H * y) :
    P v ↔ P y := by
  have ht : 0 < t := by
    by_contra! h
    simp [show t = 0 by omega] at hrun
  have hstart : 2 ^ r * t - 1 = v := by omega
  have hend : 3 ^ r * t - 1 = 2 ^ H * y := by omega
  have hodd := adaptive_odd_shift r t ht
  rw [hstart, hend] at hodd
  exact (oddRunInterval_label hp hodd).trans
    (oddRunInterval_label hp (shortcutFork_halvings H y))

/-- Two strictly priced ordinary interval visits at the original parent suffice.
The lower replay can continue past the odd cofactor. -/
theorem triplingAgreement_of_ordinaryOddRunIntervalVisits {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D g u v r H t y m x : ℕ} (hb : b = 2 ^ d * u)
    (hg : 2 ≤ g) (hphase : D = d + 2 ∨ D = d + 3)
    (hu : 0 < u) (hy : 0 < y) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hrun : v + 1 = 2 ^ r * t) (hhalf : 3 ^ r * t = 1 + 2 ^ H * y)
    (hlowerReplay : shortcutStep^[m] u = x) (hx : 0 < x)
    (hlower : 38 * x < W b) (hupper : 38 * y < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  subst b
  have hleft := (oddRunInterval_label hp (shortcutFork_halvings d u)).trans
    (oddRunInterval_label hp hlowerReplay)
  have hright := (triplingUpperHalving_upperLabel hp hu hg hphase hshape).trans
    (triplingOrdinaryOddRun_label hp hrun hhalf)
  have hlu := TriplingInitialInterval38.initial_interval hp hW hbelow hx hlower
  have huy := TriplingInitialInterval38.initial_interval hp hW hbelow hy hupper
  exact hleft.trans (hlu.trans (huy.symm.trans hright.symm))

theorem triplingAgreement_of_ordinaryOddRunIntervalPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D g u v r H t y : ℕ} (hb : b = 2 ^ d * u)
    (hg : 2 ≤ g) (hphase : D = d + 2 ∨ D = d + 3)
    (hu : 0 < u) (hy : 0 < y) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hrun : v + 1 = 2 ^ r * t) (hhalf : 3 ^ r * t = 1 + 2 ^ H * y)
    (hlower : 38 * u < W b) (hupper : 38 * y < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_ordinaryOddRunIntervalVisits hp hW hb hg hphase hu hy hshape hrun hhalf
    (rfl : shortcutStep^[0] u = u) hu hlower hupper hbelow

/-- A coefficient-only condition guaranteeing the upper endpoint costs
less than the original unweighted parent for every positive cofactor. -/
theorem triplingOrdinaryOddRunInterval_price_of_coefficient
    {d D g u v r H t y : ℕ} (hu : 0 < u) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hrun : v + 1 = 2 ^ r * t) (hhalf : 3 ^ r * t = 1 + 2 ^ H * y)
    (hcoefficient :
      38 * (3 ^ (D + r) + ((2 ^ g - 1) * 3 ^ r - 2 ^ (g + r))) <
        2 ^ (d + g + r + H)) :
    38 * y < 2 ^ d * u := by
  let scale := (2 : ℕ) ^ (g + r + H)
  let slope := (3 : ℕ) ^ (D + r)
  let offset := ((2 : ℕ) ^ g - 1) * 3 ^ r
  let correction := (2 : ℕ) ^ (g + r)
  have hpow : 0 < (2 : ℕ) ^ g := by positivity
  have hproduct : (1 + 2 ^ g * v) + (2 ^ g - 1) = 2 ^ g * (v + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hscaled : scale * y + correction = slope * u + offset := by
    dsimp [scale, correction, slope, offset]
    calc
      _ = 2 ^ (g + r) * (1 + 2 ^ H * y) := by rw [pow_add (2 : ℕ) (g + r) H]; ring
      _ = 3 ^ r * (2 ^ g * (2 ^ r * t)) := by rw [← hhalf, pow_add (2 : ℕ) g r]; ring
      _ = 3 ^ r * ((1 + 2 ^ g * v) + (2 ^ g - 1)) := by rw [hproduct, hrun]
      _ = _ := by rw [← hshape, pow_add (3 : ℕ) D r]; ring
  have hyBound : scale * y ≤ slope * u + (offset - correction) := by omega
  have hconstant := Nat.le_mul_of_pos_right (offset - correction) hu
  have hbound : scale * y ≤ (slope + (offset - correction)) * u := by
    rw [Nat.add_mul]
    exact hyBound.trans (Nat.add_le_add_left hconstant _)
  change 38 * (slope + (offset - correction)) < 2 ^ (d + g + r + H) at hcoefficient
  suffices h : scale * (38 * y) < scale * (2 ^ d * u) from Nat.lt_of_mul_lt_mul_left h
  calc
    scale * (38 * y) = 38 * (scale * y) := by ring
    _ ≤ 38 * ((slope + (offset - correction)) * u) := Nat.mul_le_mul_left _ hbound
    _ = (38 * (slope + (offset - correction))) * u := by ring
    _ < 2 ^ (d + g + r + H) * u := Nat.mul_lt_mul_of_pos_right hcoefficient hu
    _ = scale * (2 ^ d * u) := by
      dsimp [scale]
      rw [show d + g + r + H = d + (g + r + H) by omega, pow_add]
      ring

/-- The rank-independent coverage guard uses the two actual replays and
their strict prices at the raw parent. The coefficient bound above supplies
the upper price uniformly when constructing entire progressions. -/
def TriplingOrdinaryOddRunIntervalCovered (b : ℕ) : Prop :=
  ∃ d D g u v r H t y m x : ℕ,
    b = 2 ^ d * u ∧ 2 ≤ g ∧ (D = d + 2 ∨ D = d + 3) ∧ 0 < u ∧ 0 < y ∧
    3 ^ D * u = 1 + 2 ^ g * v ∧ v + 1 = 2 ^ r * t ∧
    3 ^ r * t = 1 + 2 ^ H * y ∧ shortcutStep^[m] u = x ∧ 0 < x ∧ 38 * x < b ∧ 38 * y < b

theorem triplingAgreement_of_ordinaryOddRunIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingOrdinaryOddRunIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, g, u, v, r, H, t, y, m, x, hb, hg, hphase, hu, hy, hshape, hrun, hhalf,
    hxReplay, hx, hlu, huy⟩ := h
  have hmin := (extendedTriplingWeight_ge b).trans (hW.1 b)
  exact triplingAgreement_of_ordinaryOddRunIntervalVisits hp hW hb hg hphase hu hy hshape hrun hhalf
    hxReplay hx (hlu.trans_le hmin) (huy.trans_le hmin) hbelow

/-- A signed rational lower reference supplies the interval visit at depths
three and four, with no requirement on the price of the native cofactor. -/
theorem triplingClockThreePhaseSixOddRunCovered {d u v r H w y : ℕ}
    (hd : d = 3 ∨ d = 4) (hu : 0 < u) (hw : 0 < w) (hy : 0 < y) (hr : 9 ≤ r)
    (hshape : 729 * u = 1 + 8 * v) (hrun : v + 1 = 2 ^ r * w)
    (hhalf : 3 ^ r * w = 1 + 2 ^ H * y)
    (hfit : 27702 * 3 ^ r < 2 ^ (d + H) * (2 ^ (r + 3) - 7)) :
    TriplingOrdinaryOddRunIntervalCovered (2 ^ d * u) := by
  have hlin : 729 * u + 7 = 2 ^ (r + 3) * w := calc
    _ = 8 * (v + 1) := by omega
    _ = _ := by rw [hrun, pow_add]; ring
  have huShape : u = 545 + 2 ^ 12 * (u / 4096) := by
    have hdiv : 2 ^ 12 ∣ 729 * u + 7 := by
      rw [hlin]
      exact (Nat.pow_dvd_pow 2 (show 12 ≤ r + 3 by omega)).trans (dvd_mul_right _ _)
    obtain ⟨j, hj⟩ := hdiv
    change 729 * u + 7 = 4096 * j at hj
    change u = 545 + 4096 * (u / 4096)
    omega
  let x := 98 + 729 * (u / 4096)
  have hleft : shortcutStep^[12] u = x := by
    conv_lhs => rw [huShape]
    rw [shortcutIterate_add_pow, show shortcutStep^[12] 545 = 98 by decide,
      show shortcutSlope 12 545 = 729 by decide]
  have hdepth : 3 ≤ d := by omega
  have hd8 : 8 ≤ (2 : ℕ) ^ d :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hdepth
  have hlow : 38 * x < 8 * u := by
    clear * - huShape
    dsimp [x]
    change u = 545 + 4096 * (u / 4096) at huShape
    omega
  have huBound : (2 ^ (r + 3) - 7) * w ≤ 729 * u := by
    rw [Nat.sub_mul, ← hlin]
    have hw7 := Nat.le_mul_of_pos_right 7 hw
    omega
  have hyBound : 2 ^ H * y ≤ 3 ^ r * w := by omega
  have hupper : 38 * y < 2 ^ d * u := by
    apply Nat.lt_of_mul_lt_mul_left (a := 729 * 2 ^ H)
    calc
      _ = 27702 * (2 ^ H * y) := by ring
      _ ≤ 27702 * (3 ^ r * w) := Nat.mul_le_mul_left _ hyBound
      _ = (27702 * 3 ^ r) * w := by ring
      _ < (2 ^ (d + H) * (2 ^ (r + 3) - 7)) * w := Nat.mul_lt_mul_of_pos_right hfit hw
      _ = 2 ^ (d + H) * ((2 ^ (r + 3) - 7) * w) := by rw [mul_assoc]
      _ ≤ 2 ^ (d + H) * (729 * u) := Nat.mul_le_mul_left _ huBound
      _ = _ := by rw [pow_add]; ring
  have hphase : 6 = d + 2 ∨ 6 = d + 3 := by omega
  refine ⟨d, 6, 3, u, v, r, H, w, y, 12, x, rfl, by decide, hphase, hu, hy,
    hshape, hrun, hhalf, hleft, ?_, hlow.trans_le (Nat.mul_le_mul_right _ hd8), hupper⟩
  dsimp [x]
  positivity

/-- The coefficient price is uniform on the cone of at least twelve odds
and at least four more halvings than odds. -/
theorem triplingClockThreePhaseSixOddRunPrice {d r H : ℕ}
    (hd : 3 ≤ d) (hr : 12 ≤ r) (hH : r + 4 ≤ H) :
    27702 * 3 ^ r < 2 ^ (d + H) * (2 ^ (r + 3) - 7) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hk : 0 < (2 : ℕ) ^ k := by positivity
  have hleft : (27702 : ℕ) * 3 ^ (12 + k) ≤ (27702 * 3 ^ 12) * (2 ^ k * 2 ^ k) := by
    rw [pow_add, show (2 : ℕ) ^ k * 2 ^ k = 4 ^ k by rw [← mul_pow]; rfl, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) k)
  have hscale : (8 : ℕ) * 65536 * 2 ^ k ≤ 2 ^ (d + H) := by
    rw [show (8 : ℕ) * 65536 * 2 ^ k = 2 ^ (19 + k) by rw [pow_add]; rfl]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu : (32761 : ℕ) * 2 ^ k ≤ 2 ^ (12 + k + 3) - 7 := by
    rw [show 12 + k + 3 = 15 + k by omega, pow_add]
    have hk7 := Nat.le_mul_of_pos_right 7 hk
    change 32761 * 2 ^ k ≤ 32768 * 2 ^ k - 7
    omega
  calc
    _ ≤ _ := hleft
    _ < (8 * 65536 * 32761) * (2 ^ k * 2 ^ k) :=
      Nat.mul_lt_mul_of_pos_right (by decide +kernel) (Nat.mul_pos hk hk)
    _ = (8 * 65536 * 2 ^ k) * (32761 * 2 ^ k) := by ring
    _ ≤ _ := Nat.mul_le_mul hscale hu

#print axioms triplingOrdinaryOddRun_label
#print axioms triplingAgreement_of_ordinaryOddRunIntervalVisits
#print axioms triplingAgreement_of_ordinaryOddRunIntervalPrice
#print axioms triplingOrdinaryOddRunInterval_price_of_coefficient
#print axioms triplingAgreement_of_ordinaryOddRunIntervalCovered
#print axioms triplingClockThreePhaseSixOddRunCovered
#print axioms triplingClockThreePhaseSixOddRunPrice

end CollatzConjecture
