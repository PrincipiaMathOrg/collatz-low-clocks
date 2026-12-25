import Collatz.Community.Ledger.Row314HeightOneCarryReceipts

/-!
# Per-gate height-one payments for the four signed-form pairs (lean-ef86da6796bf)

The sixteen receipts of n-de8f6d062c (landed in `Row314HeightOneCarryReceipts*`
and `RationalShieldPayment`) use four caller/helper signed-form pairs with ratios
R = 64/3, 32, 256, 4 (n-cecb1bce2d). Each pair is fixed here on its whole
integrality class `M ≡ r (mod 3^9)` (unique per pair), with `X = 2^60*M`,
caller `C = (11*2^(e_c)*X + c_c)/3^(-t_c)` and helper `H` likewise. For every
`M` in the class we prove, with no hypothesis:
* both affine contacts `T^a C = T^b H` and `T^c (9C-1) = T^d (9H-1)`;
* `C = 82+288*h` with `h` even, and `Live C`;
* the helper lies on the Floor127 chart: `H = Row314Floor127PromotionAudit.caller t`;
* `H < 2^30*C`, so the helper is cheaper than the caller's Shield-or-grade price.
The single remaining hypothesis is the Foot gate of the helper's buyer,
`Row314FootRank.Foot (buyer t)`, at ANY registered gate. Under it we obtain
`Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h` and the payment `Q`.
So each of the 16 landed receipts (and any further Foot gate hit in the same
class) is an instance. Collatz is not proved; neither open step is discharged.
-/

namespace CollatzConjecture.PerGateHeightOnePairs
open Function
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1300

theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

theorem shifted_div (x d y m : ℕ) (good : d ≤ x) (pm : 0 < m) :
    (x+m*y-d)/m=(x-d)/m+y := by
  rw [show x+m*y-d=x-d+m*y by omega,Nat.add_mul_div_left _ _ pm]

theorem along (x a v j : ℕ) (dvd : 2^j∣a) :
    shortcutStep^[j] (x+a*v)=shortcutStep^[j] x+(shortcutSlope j x*(a/2^j))*v := by
  have form : a*v=2^j*((a/2^j)*v) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
  rw [form,shortcutIterate_add_pow,mul_assoc]

theorem upper_chart (a d z : ℕ) (pos : 0<a) :
    9*(a+d*z)-1=(9*a-1)+(9*d)*z := by
  rw [mul_add,←mul_assoc]
  omega

theorem off_seed {n : ℕ} (phase : n%4194304=1681042) :
    ¬ (2^22 : ℕ) ∣ 3*n-278 := by
  rintro ⟨k,hk⟩
  have raw := Nat.mod_add_div n 4194304
  rw [phase] at raw
  change 3*n-278=4194304*k at hk
  omega

/-- Generic caller side: a row-314 caller with `c%576=82` and the 2-adic seed
residue is `Live`, has even height index, and costs at least `2^30*c`. -/
theorem caller_side {c : ℕ} (row : c%576=82) (seed : c%4194304=1681042) (L : ℕ) :
    ∃ h, c=82+288*h ∧ h%2=0 ∧ Live c ∧ 2^30*c ≤ weight L c := by
  refine ⟨c/288,by omega,by omega,?_⟩
  have r288 : c%288=82 := by omega
  have live : Live c := by
    have even : (c/288)%2=0 := by omega
    have own : ¬ (2^6 : ℕ) ∣ 46+162*(c/288) := by
      generalize c/288 = h at even
      rintro ⟨k,eq⟩
      omega
    have comp : ¬ (2^7 : ℕ) ∣ 56+216*(c/288) := by
      generalize c/288 = h at even
      rintro ⟨k,eq⟩
      omega
    apply ThreeRow224Price.live_of_cheap ?_ (.inr r288)
    exact Or.inr (Or.inr ⟨r288,own,comp,off_seed seed⟩)
  refine ⟨live,?_⟩
  rw [show weight L c=Row314MiddleRaise.price Row314MiddleFootprints.Allowed c*c from
    ThreeRow314Price.at_open314 live r288]
  exact Nat.mul_le_mul_right _
    (Row314HeightOneCarryReceipts.price_ge row (by omega) (by omega))

/-- Generic payment assembly: contacts, a unit helper on the Floor127 chart
whose buyer passes a Foot gate, and `H < 2^30*C` give `Paid`. -/
theorem paid_of {c a t L : ℕ} (row : c%576=82) (seed : c%4194304=1681042)
    (chart : a=Row314Floor127PromotionAudit.caller t)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t))
    (cheap : a<2^30*c)
    (lower : Row314SmallerTransfers.Meets c a)
    (upper : Row314SmallerTransfers.Meets (9*c-1) (9*a-1)) :
    ∃ h, c=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h := by
  obtain ⟨h,form,even,_,ge⟩ := caller_side row seed L
  have hw : weight L a=a := by
    rw [chart]; exact Row314Floor127PromotionAudit.old_weight foot L
  have unit : a%9=1 := by rw [chart,Row314Floor127PromotionAudit.caller_chart]; omega
  have pos : 0<a := by rw [chart,Row314Floor127PromotionAudit.caller_chart]; omega
  refine ⟨h,form,even,Or.inr (Or.inr (Or.inl ⟨a,pos,unit,?_,?_,?_⟩))⟩
  · change weight L a<weight L (82+288*h)
    rw [←form,hw]
    exact cheap.trans_le ge
  · change Row314SmallerTransfers.Meets (82+288*h) a
    rw [←form]; exact lower
  · change Row314SmallerTransfers.Meets (9*(82+288*h)-1) (9*a-1)
    rw [←form]; exact upper

/- Pair R = 64/3: caller form (-3970059214,27,-4), helper form (-257026952074,33,-5),
clocks (36,42,87,93), integrality class `M ≡ 14605 (mod 3^9)`. -/
namespace PairR64over3
def c0 : ℕ := (11*2^87*14605-3970059214)/81
def cStep : ℕ := 11*2^87*3^5
def a0 : ℕ := (11*2^93*14605-257026952074)/243
def aStep : ℕ := 11*2^93*3^4
def t0 : ℕ := (a0-36658)/82944
def tStep : ℕ := aStep/82944

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z
/-- The Floor127 chart index of the helper. -/
def tOf (z : ℕ) := t0+tStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^87*(14605+19683*z)-3970059214)/81 ∧
      helper z=(11*2^93*(14605+19683*z)-257026952074)/243 := by
  have cAdd : (11:ℕ)*2^87*(14605+19683*z) =
      11*2^87*14605+81*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^87*19683=81*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^93*(14605+19683*z) =
      11*2^93*14605+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^93*19683=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 3970059214≤11*(2:ℕ)^87*14605 := by decide +kernel
  have ap : 257026952074≤11*(2:ℕ)^93*14605 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<81)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[36] (caller z)=shortcutStep^[42] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[36] c0=shortcutStep^[42] a0 by decide +kernel,
      show shortcutSlope 36 c0*(cStep/2^36)=shortcutSlope 42 a0*(aStep/2^42) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[87] (9*caller z-1)=shortcutStep^[93] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[87] (9*c0-1)=shortcutStep^[93] (9*a0-1) by decide +kernel,
      show shortcutSlope 87 (9*c0-1)*((9*cStep)/2^87)=
        shortcutSlope 93 (9*a0-1)*((9*aStep)/2^93) by decide +kernel]

theorem helper_chart (z : ℕ) : helper z=Row314Floor127PromotionAudit.caller (tOf z) := by
  have h1 : a0=36658+82944*t0 := by decide +kernel
  have h2 : aStep=82944*tStep := by decide +kernel
  rw [Row314Floor127PromotionAudit.caller_chart]
  unfold helper tOf
  rw [h1,h2]
  ring

theorem caller_row (z : ℕ) : caller z%576=82 :=
  chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

theorem caller_seed (z : ℕ) : caller z%4194304=1681042 :=
  chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

theorem cheap (z : ℕ) : helper z<2^30*caller z := by
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  rw [chart]
  unfold helper
  exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
    (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))

/-- Caller side without any hypothesis: `C = 82+288*h`, `h` even, `Live C`,
and the caller costs at least `2^30*C`. -/
theorem caller_live (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ Live (caller z) ∧ 2^30*caller z ≤ weight L (caller z) :=
  caller_side (caller_row z) (caller_seed z) L

/-- Per-gate payment: the Foot gate of the helper's buyer, at any registered
gate, is the only hypothesis. -/
theorem paid (z L : ℕ)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer (tOf z))) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h :=
  paid_of (caller_row z) (caller_seed z) (helper_chart z) foot (cheap z)
    ⟨36,42,lower z⟩ ⟨87,93,upper z⟩

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z L : ℕ)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer (tOf z)))
    (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,_,receipt⟩ := paid z L foot
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below

/-- The same statement indexed by `M` itself: every `M ≡ 14605 (mod 3^9)`. -/
theorem paid_of_class (M L : ℕ) (hM : M%19683=14605)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer
      (((11*2^93*M-257026952074)/243-36658)/82944))) :
    ∃ h, (11*2^87*M-3970059214)/81=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h := by
  have hz : M=14605+19683*(M/19683) := by omega
  obtain ⟨cz,hz'⟩ := coordinates (M/19683)
  rw [←hz] at cz hz'
  rw [←cz]
  have ht : (helper (M/19683)-36658)/82944=tOf (M/19683) := by
    rw [helper_chart,Row314Floor127PromotionAudit.caller_chart]; omega
  rw [←hz',ht] at foot
  exact paid _ L foot

end PairR64over3

/- Pair R = 32: caller form (-2003231594,26,-5), helper form (-64108577674,31,-5),
clocks (38,43,86,91), integrality class `M ≡ 10564 (mod 3^9)`. -/
namespace PairR32
def c0 : ℕ := (11*2^86*10564-2003231594)/243
def cStep : ℕ := 11*2^86*3^4
def a0 : ℕ := (11*2^91*10564-64108577674)/243
def aStep : ℕ := 11*2^91*3^4
def t0 : ℕ := (a0-36658)/82944
def tStep : ℕ := aStep/82944

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z
/-- The Floor127 chart index of the helper. -/
def tOf (z : ℕ) := t0+tStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^86*(10564+19683*z)-2003231594)/243 ∧
      helper z=(11*2^91*(10564+19683*z)-64108577674)/243 := by
  have cAdd : (11:ℕ)*2^86*(10564+19683*z) =
      11*2^86*10564+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^86*19683=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^91*(10564+19683*z) =
      11*2^91*10564+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^91*19683=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2003231594≤11*(2:ℕ)^86*10564 := by decide +kernel
  have ap : 64108577674≤11*(2:ℕ)^91*10564 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[43] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[43] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 43 a0*(aStep/2^43) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[91] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[91] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 91 (9*a0-1)*((9*aStep)/2^91) by decide +kernel]

theorem helper_chart (z : ℕ) : helper z=Row314Floor127PromotionAudit.caller (tOf z) := by
  have h1 : a0=36658+82944*t0 := by decide +kernel
  have h2 : aStep=82944*tStep := by decide +kernel
  rw [Row314Floor127PromotionAudit.caller_chart]
  unfold helper tOf
  rw [h1,h2]
  ring

theorem caller_row (z : ℕ) : caller z%576=82 :=
  chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

theorem caller_seed (z : ℕ) : caller z%4194304=1681042 :=
  chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

theorem cheap (z : ℕ) : helper z<2^30*caller z := by
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  rw [chart]
  unfold helper
  exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
    (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))

/-- Caller side without any hypothesis: `C = 82+288*h`, `h` even, `Live C`,
and the caller costs at least `2^30*C`. -/
theorem caller_live (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ Live (caller z) ∧ 2^30*caller z ≤ weight L (caller z) :=
  caller_side (caller_row z) (caller_seed z) L

/-- Per-gate payment: the Foot gate of the helper's buyer, at any registered
gate, is the only hypothesis. -/
theorem paid (z L : ℕ)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer (tOf z))) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h :=
  paid_of (caller_row z) (caller_seed z) (helper_chart z) foot (cheap z)
    ⟨38,43,lower z⟩ ⟨86,91,upper z⟩

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z L : ℕ)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer (tOf z)))
    (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,_,receipt⟩ := paid z L foot
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below

/-- The same statement indexed by `M` itself: every `M ≡ 10564 (mod 3^9)`. -/
theorem paid_of_class (M L : ℕ) (hM : M%19683=10564)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer
      (((11*2^91*M-64108577674)/243-36658)/82944))) :
    ∃ h, (11*2^86*M-2003231594)/243=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h := by
  have hz : M=10564+19683*(M/19683) := by omega
  obtain ⟨cz,hz'⟩ := coordinates (M/19683)
  rw [←hz] at cz hz'
  rw [←cz]
  have ht : (helper (M/19683)-36658)/82944=tOf (M/19683) := by
    rw [helper_chart,Row314Floor127PromotionAudit.caller_chart]; omega
  rw [←hz',ht] at foot
  exact paid _ L foot

end PairR32

/- Pair R = 256: caller form (-2003231594,26,-5), helper form (-512474121098,34,-5),
clocks (38,46,86,94), integrality class `M ≡ 4003 (mod 3^9)`. -/
namespace PairR256
def c0 : ℕ := (11*2^86*4003-2003231594)/243
def cStep : ℕ := 11*2^86*3^4
def a0 : ℕ := (11*2^94*4003-512474121098)/243
def aStep : ℕ := 11*2^94*3^4
def t0 : ℕ := (a0-36658)/82944
def tStep : ℕ := aStep/82944

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z
/-- The Floor127 chart index of the helper. -/
def tOf (z : ℕ) := t0+tStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^86*(4003+19683*z)-2003231594)/243 ∧
      helper z=(11*2^94*(4003+19683*z)-512474121098)/243 := by
  have cAdd : (11:ℕ)*2^86*(4003+19683*z) =
      11*2^86*4003+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^86*19683=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^94*(4003+19683*z) =
      11*2^94*4003+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^94*19683=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2003231594≤11*(2:ℕ)^86*4003 := by decide +kernel
  have ap : 512474121098≤11*(2:ℕ)^94*4003 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[46] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[46] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 46 a0*(aStep/2^46) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[94] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[94] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 94 (9*a0-1)*((9*aStep)/2^94) by decide +kernel]

theorem helper_chart (z : ℕ) : helper z=Row314Floor127PromotionAudit.caller (tOf z) := by
  have h1 : a0=36658+82944*t0 := by decide +kernel
  have h2 : aStep=82944*tStep := by decide +kernel
  rw [Row314Floor127PromotionAudit.caller_chart]
  unfold helper tOf
  rw [h1,h2]
  ring

theorem caller_row (z : ℕ) : caller z%576=82 :=
  chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

theorem caller_seed (z : ℕ) : caller z%4194304=1681042 :=
  chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

theorem cheap (z : ℕ) : helper z<2^30*caller z := by
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  rw [chart]
  unfold helper
  exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
    (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))

/-- Caller side without any hypothesis: `C = 82+288*h`, `h` even, `Live C`,
and the caller costs at least `2^30*C`. -/
theorem caller_live (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ Live (caller z) ∧ 2^30*caller z ≤ weight L (caller z) :=
  caller_side (caller_row z) (caller_seed z) L

/-- Per-gate payment: the Foot gate of the helper's buyer, at any registered
gate, is the only hypothesis. -/
theorem paid (z L : ℕ)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer (tOf z))) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h :=
  paid_of (caller_row z) (caller_seed z) (helper_chart z) foot (cheap z)
    ⟨38,46,lower z⟩ ⟨86,94,upper z⟩

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z L : ℕ)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer (tOf z)))
    (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,_,receipt⟩ := paid z L foot
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below

/-- The same statement indexed by `M` itself: every `M ≡ 4003 (mod 3^9)`. -/
theorem paid_of_class (M L : ℕ) (hM : M%19683=4003)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer
      (((11*2^94*M-512474121098)/243-36658)/82944))) :
    ∃ h, (11*2^86*M-2003231594)/243=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h := by
  have hz : M=4003+19683*(M/19683) := by omega
  obtain ⟨cz,hz'⟩ := coordinates (M/19683)
  rw [←hz] at cz hz'
  rw [←cz]
  have ht : (helper (M/19683)-36658)/82944=tOf (M/19683) := by
    rw [helper_chart,Row314Floor127PromotionAudit.caller_chart]; omega
  rw [←hz',ht] at foot
  exact paid _ L foot

end PairR256

/- Pair R = 4: caller form (-2003231594,26,-5), helper form (-8040489866,28,-5),
clocks (38,40,86,88), integrality class `M ≡ 12751 (mod 3^9)`. -/
namespace PairR4
def c0 : ℕ := (11*2^86*12751-2003231594)/243
def cStep : ℕ := 11*2^86*3^4
def a0 : ℕ := (11*2^88*12751-8040489866)/243
def aStep : ℕ := 11*2^88*3^4
def t0 : ℕ := (a0-36658)/82944
def tStep : ℕ := aStep/82944

def caller (z : ℕ) := c0+cStep*z
def helper (z : ℕ) := a0+aStep*z
/-- The Floor127 chart index of the helper. -/
def tOf (z : ℕ) := t0+tStep*z

theorem coordinates (z : ℕ) :
    caller z=(11*2^86*(12751+19683*z)-2003231594)/243 ∧
      helper z=(11*2^88*(12751+19683*z)-8040489866)/243 := by
  have cAdd : (11:ℕ)*2^86*(12751+19683*z) =
      11*2^86*12751+243*(cStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^86*19683=243*cStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have aAdd : (11:ℕ)*2^88*(12751+19683*z) =
      11*2^88*12751+243*(aStep*z) := by
    rw [mul_add]
    have step : (11:ℕ)*2^88*19683=243*aStep := by decide +kernel
    rw [←mul_assoc, step]
    exact congrArg (fun n : ℕ => _+n) (Nat.mul_assoc _ _ _)
  have cp : 2003231594≤11*(2:ℕ)^86*12751 := by decide +kernel
  have ap : 8040489866≤11*(2:ℕ)^88*12751 := by decide +kernel
  constructor
  · unfold caller c0
    rw [cAdd, shifted_div _ _ _ _ cp (by decide : 0<243)]
  unfold helper a0
  rw [aAdd, shifted_div _ _ _ _ ap (by decide : 0<243)]

theorem lower (z : ℕ) :
    shortcutStep^[38] (caller z)=shortcutStep^[40] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[38] c0=shortcutStep^[40] a0 by decide +kernel,
      show shortcutSlope 38 c0*(cStep/2^38)=shortcutSlope 40 a0*(aStep/2^40) by decide +kernel]

theorem upper (z : ℕ) :
    shortcutStep^[86] (9*caller z-1)=shortcutStep^[88] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart c0 cStep z (by decide +kernel),upper_chart a0 aStep z (by decide +kernel),
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[86] (9*c0-1)=shortcutStep^[88] (9*a0-1) by decide +kernel,
      show shortcutSlope 86 (9*c0-1)*((9*cStep)/2^86)=
        shortcutSlope 88 (9*a0-1)*((9*aStep)/2^88) by decide +kernel]

theorem helper_chart (z : ℕ) : helper z=Row314Floor127PromotionAudit.caller (tOf z) := by
  have h1 : a0=36658+82944*t0 := by decide +kernel
  have h2 : aStep=82944*tStep := by decide +kernel
  rw [Row314Floor127PromotionAudit.caller_chart]
  unfold helper tOf
  rw [h1,h2]
  ring

theorem caller_row (z : ℕ) : caller z%576=82 :=
  chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

theorem caller_seed (z : ℕ) : caller z%4194304=1681042 :=
  chart_mod c0 cStep z _ _ (by decide +kernel) (by decide +kernel)

theorem cheap (z : ℕ) : helper z<2^30*caller z := by
  have chart : (2:ℕ)^30*caller z=2^30*c0+(2^30*cStep)*z := by
    unfold caller
    rw [mul_add,←mul_assoc (2^30) cStep z]
  rw [chart]
  unfold helper
  exact Nat.add_lt_add_of_lt_of_le (by decide +kernel : a0<2^30*c0)
    (Nat.mul_le_mul_right z (by decide +kernel : aStep≤2^30*cStep))

/-- Caller side without any hypothesis: `C = 82+288*h`, `h` even, `Live C`,
and the caller costs at least `2^30*C`. -/
theorem caller_live (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ Live (caller z) ∧ 2^30*caller z ≤ weight L (caller z) :=
  caller_side (caller_row z) (caller_seed z) L

/-- Per-gate payment: the Foot gate of the helper's buyer, at any registered
gate, is the only hypothesis. -/
theorem paid (z L : ℕ)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer (tOf z))) :
    ∃ h, caller z=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h :=
  paid_of (caller_row z) (caller_seed z) (helper_chart z) foot (cheap z)
    ⟨38,40,lower z⟩ ⟨86,88,upper z⟩

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z L : ℕ)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer (tOf z)))
    (below : TriplingAgreementBelowWith (weight L) P (caller z)) :
    Q P (caller z) := by
  obtain ⟨h,form,_,receipt⟩ := paid z L foot
  rw [form] at below ⊢
  exact Row314CommonRank.pay inv receipt below

/-- The same statement indexed by `M` itself: every `M ≡ 12751 (mod 3^9)`. -/
theorem paid_of_class (M L : ℕ) (hM : M%19683=12751)
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer
      (((11*2^88*M-8040489866)/243-36658)/82944))) :
    ∃ h, (11*2^86*M-2003231594)/243=82+288*h ∧ h%2=0 ∧ Row314CommonRank.Paid (weight L) h := by
  have hz : M=12751+19683*(M/19683) := by omega
  obtain ⟨cz,hz'⟩ := coordinates (M/19683)
  rw [←hz] at cz hz'
  rw [←cz]
  have ht : (helper (M/19683)-36658)/82944=tOf (M/19683) := by
    rw [helper_chart,Row314Floor127PromotionAudit.caller_chart]; omega
  rw [←hz',ht] at foot
  exact paid _ L foot

end PairR4

end CollatzConjecture.PerGateHeightOnePairs
