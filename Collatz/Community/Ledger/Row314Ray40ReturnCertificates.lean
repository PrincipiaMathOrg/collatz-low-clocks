import Collatz.Community.Ledger.Row314BatchMixedPrice
import Collatz.Ledger.TriplingLowerPositiveAffine
/-!
# Ray-40 return certificates beyond the named mask (n-c1beebdc00)

Direct ray-40 buyer `B(t) = 27023769890578 + 21134460321792 t`. On four explicit
subprogressions the 33-step E contact followed by an ordinary straight or crossed return
reaches a donor `D`: on three of them the registered direct Shield `DirectImages.ray3`
(stock `2^30 D`), on the fourth the live Interior gate `b124416_46258[0]` (stock `D`).
Both are below `2^30 B ≤ stock B`, so `old D < old B` at the actual buyer price.
-/
namespace CollatzConjecture.Row314Ray40ReturnCertificates
open Row314CommonRank (parent)
open Row314SmallerTransfers (Meets)
open Row314PaidCrossed (PaidCrossed)
open Row314BatchRetainedShield (stock K)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight

/-- The direct ray-40 buyer. -/
def buyer (t : ℕ) : ℕ := 27023769890578+21134460321792*t

theorem joins {a b : TriplingLowerAffineForm} {i j : ℕ} (hit : a.Joins b i j) (v : ℕ) :
    shortcutStep^[i] (a.value v) = shortcutStep^[j] (b.value v) := by
  obtain ⟨l,r,e,s⟩ := hit
  rw [iterate_value a i v l, iterate_value b j v r, e, s]

/-- The buyer at `t₀ + 2^d u` as an affine form in `u`. -/
def arm (t₀ d : ℕ) : TriplingLowerAffineForm := ⟨buyer t₀, 21134460321792*2^d⟩

theorem arm_value (t₀ d u : ℕ) : (arm t₀ d).value u = buyer (t₀+2^d*u) := by
  simp only [arm, buyer, TriplingLowerAffineForm.value]; ring

/-- A `DirectImages.ray3` donor below the buyer is strictly cheaper at the old rank. -/
theorem price {t p : ℕ} (small : 386091154+254803968*p < buyer t) :
    old (386091154+254803968*p) < old (buyer t) := by
  classical
  have keep : ¬Row314CostedPointed.Discounted Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep Extra (buyer t) :=
    Row314BatchShieldCrossed.unmarked (m:=18345885696) (r:=280260370) (by decide)
      (by simp only [buyer]; omega)
  have eqB : old (buyer t) = K*stock (buyer t) := Row314CostlyTerminalLift.at_retained keep
  have lowB : 2^30*buyer t ≤ stock (buyer t) := oneLower _ (by simp only [buyer]; omega)
  have eqD : stock (386091154+254803968*p) = 2^30*(386091154+254803968*p) :=
    shield_stock (by omega) (Row314CarrySixShield.direct (.ray3 p))
  have ceil : old (386091154+254803968*p) ≤ K*stock (386091154+254803968*p) :=
    Row314BatchMixedPrice.ceiling Extra _
  rw [eqB]
  calc old (386091154+254803968*p) ≤ K*stock (386091154+254803968*p) := ceil
    _ = K*(2^30*(386091154+254803968*p)) := by rw [eqD]
    _ < K*(2^30*buyer t) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left small (by positivity))
          (Nat.succ_pos _)
    _ ≤ K*stock (buyer t) := Nat.mul_le_mul_left _ lowB

/-- The ray-3 bound with the donor written in its own chart. -/
theorem ray3_price {a s p₀ p₁ t u : ℕ} (form : a+s*u = 386091154+254803968*(p₀+p₁*u))
    (small : a+s*u < buyer t) : old (a+s*u) < old (buyer t) := by
  rw [form] at small ⊢; exact price small

/-- The row-9 donor is the first gate of the Interior book `b124416_46258`:
    a live companion-five Floor entry with fee 1, so its stock is itself. -/
theorem interior_stock (u : ℕ) :
    stock (8851529338795215154+10661358011223638016*u) =
      8851529338795215154+10661358011223638016*u := by
  have row : (8851529338795215154+10661358011223638016*u)%288 = 82 := by omega
  have openD : ThreeLowPairRank.Open (8851529338795215154+10661358011223638016*u) := by
    refine Or.inr (Or.inr ⟨30734476870816719+37018604205637632*u, by omega, ?_⟩)
    rintro (e|e|⟨g,w,e,_⟩)
    · simp only [Nat.reducePow] at e; omega
    · simp only [Nat.reducePow] at e; omega
    · have e' : 3*(8851529338795215154+10661358011223638016*u) = 278+4194304*(4^g*w) := by
        rw [e, pow_add]; ring
      omega
  have live : ThreeRow224Price.Live (8851529338795215154+10661358011223638016*u) :=
    ⟨openD, Or.inr row⟩
  have donor : Row314JointInterior.Donors (8851529338795215154+10661358011223638016*u) :=
    ⟨_, .b124416_46258Path, _, List.Mem.head _,
      by show (8851529338795215154+10661358011223638016*u) % 1019215872 = 2417379634 % 1019215872
         omega⟩
  have fee1 : Row314TwoFamilyIndependentPointed.fee
      (8851529338795215154+10661358011223638016*u) = 1 := by
    change Row314TwoFamilyPrice.price _ _ _ _ Row314OwnOneFullGradeTable.grade _ = 1
    rw [Row314TwoFamilyPrice.off_six _ (by omega), Row314FlexiblePrice.at_not_one _ (by omega)]
    apply Row314StratifiedPrice.of_A _ (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
    exact Or.inr (Or.inl donor)
  exact (ThreeRow314Price.at_open314 (L:=ThreeRow224Closed.scale)
    (price:=Row314TwoFamilyIndependentPointed.fee) (multiplier:=_) live row).trans
    (by rw [fee1, one_mul])

/-- The Interior donor below the buyer is strictly cheaper at the old rank. -/
theorem interior_price {t u : ℕ} (small : 8851529338795215154+10661358011223638016*u < buyer t) :
    old (8851529338795215154+10661358011223638016*u) < old (buyer t) := by
  classical
  have keep : ¬Row314CostedPointed.Discounted Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep Extra (buyer t) :=
    Row314BatchShieldCrossed.unmarked (m:=18345885696) (r:=280260370) (by decide)
      (by simp only [buyer]; omega)
  have eqB : old (buyer t) = K*stock (buyer t) := Row314CostlyTerminalLift.at_retained keep
  have lowB : 2^30*buyer t ≤ stock (buyer t) := oneLower _ (by simp only [buyer]; omega)
  have ceil : old (8851529338795215154+10661358011223638016*u) ≤
      K*stock (8851529338795215154+10661358011223638016*u) :=
    Row314BatchMixedPrice.ceiling Extra _
  rw [eqB]
  calc old (8851529338795215154+10661358011223638016*u)
      ≤ K*stock (8851529338795215154+10661358011223638016*u) := ceil
    _ = K*(8851529338795215154+10661358011223638016*u) := by rw [interior_stock]
    _ < K*(2^30*buyer t) :=
        Nat.mul_lt_mul_of_pos_left
          (small.trans_le (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.succ_pos _)
    _ ≤ K*stock (buyer t) := Nat.mul_le_mul_left _ lowB

/-- Crossed return: the lower buyer arm meets `9D-1`, the upper arm meets `D`. -/
theorem crossed (t₀ d a s i u h : ℕ) (eq : parent h = buyer (t₀+2^d*u))
    (ap : 0 < a) (bp : 0 < buyer t₀)
    (lo : (arm t₀ d).Joins (⟨a, s⟩ : TriplingLowerAffineForm).upper i 0)
    (hi : (arm t₀ d).upper.Joins ⟨a, s⟩ i 0) (unit : (a+s*u)%9 = 1)
    (cheap : old (a+s*u) < old (buyer (t₀+2^d*u))) : PaidCrossed old h := by
  refine Or.inr ⟨a+s*u, Nat.add_pos_left ap _, unit, by rw [eq]; exact cheap, ?_, ?_⟩
  · rw [eq, ← arm_value]
    have e := joins lo u
    rw [upper_value (a:=⟨a,s⟩) ap u] at e
    exact ⟨i, 0, e⟩
  · rw [eq, ← arm_value, ← upper_value (a:=arm t₀ d) bp u]
    exact ⟨i, 0, joins hi u⟩

/-- Straight return: the lower arm meets `D`, the upper arm meets `9D-1`. -/
theorem straight (t₀ d a s i u h : ℕ) (eq : parent h = buyer (t₀+2^d*u))
    (ap : 0 < a) (bp : 0 < buyer t₀)
    (lo : (arm t₀ d).Joins ⟨a, s⟩ i 0)
    (hi : (arm t₀ d).upper.Joins (⟨a, s⟩ : TriplingLowerAffineForm).upper i 0)
    (unit : (a+s*u)%9 = 1)
    (cheap : old (a+s*u) < old (buyer (t₀+2^d*u))) : PaidCrossed old h := by
  refine Or.inl (Or.inr (Or.inr (Or.inl ⟨a+s*u, Nat.add_pos_left ap _, unit, by rw [eq]; exact cheap, ?_, ?_⟩)))
  · rw [eq, ← arm_value]
    exact ⟨i, 0, joins lo u⟩
  · rw [eq, ← arm_value, ← upper_value (a:=arm t₀ d) bp u]
    have e := joins hi u
    rw [upper_value (a:=⟨a,s⟩) ap u] at e
    exact ⟨i, 0, e⟩

/-- Start residue 93: straight return at clock 33+8 to `DirectImages.ray3`. -/
theorem row93 (u h : ℕ) (eq : parent h = buyer (89886025+2^31*u)) : PaidCrossed old h :=
  straight 89886025 31 37187210065430674 888446500935303168 41 u h eq
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by omega)
    (ray3_price (p₀:=145944390) (p₁:=3486784401) (by omega)
      (by simp only [buyer, Nat.reducePow]; omega))

/-- Start residue 185: crossed return at clock 33+9 to `DirectImages.ray3`. -/
theorem row185 (u h : ℕ) (eq : parent h = buyer (2908373801+2^32*u)) : PaidCrossed old h :=
  crossed 2908373801 32 601619139324496018 888446500935303168 42 u h eq
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by omega)
    (ray3_price (p₀:=2361105848) (p₁:=3486784401) (by omega)
      (by simp only [buyer, Nat.reducePow]; omega))

/-- Start residue 929: crossed return at clock 33+11 to `DirectImages.ray3`. -/
theorem row929 (u h : ℕ) (eq : parent h = buyer (1924054121+2^34*u)) : PaidCrossed old h :=
  crossed 1924054121 34 298503871171610770 2665339502805909504 44 u h eq
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by omega)
    (ray3_price (p₀:=1171504012) (p₁:=10460353203) (by omega)
      (by simp only [buyer, Nat.reducePow]; omega))

/-- Start residue 9: crossed return at clock 33+10 to Interior `b124416_46258[0]`. -/
theorem row9 (u h : ℕ) (eq : parent h = buyer (28526969257+2^35*u)) : PaidCrossed old h :=
  crossed 28526969257 35 8851529338795215154 10661358011223638016 43 u h eq
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by omega)
    (interior_price (by simp only [buyer, Nat.reducePow]; omega))

#print axioms row93
#print axioms row185
#print axioms row929
#print axioms row9
end CollatzConjecture.Row314Ray40ReturnCertificates
