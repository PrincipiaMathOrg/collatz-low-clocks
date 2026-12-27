import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.M331OwnerCore
import Collatz.Community.Ledger.Row314M331OwnerLow
import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Row314M331PartnerOffBooks

/-! The partner of the M331 owner line is never cheap (note n-a3b15ebc06).

Owner line `P(s) = 23186861362 + 36691771392*s = parent (h s)` (`M331OwnerCore`), partner line
`c(s) = partner s = 13740362290 + 21743271936*s` (`Row314M331PartnerOffBooks`), with
`27*c(s) = 16*P(s) + 38`, so `c(s) < P(s) < 2*c(s)`. `W` is the stock weight
`Row314CostedPointed.oldWeight Row314FootRank.high fee` of `H2TariffAnchor`.

For every natural `s`:
* `lower_join`: `T^23 P(s) = T^27 c(s)`, so `Meets (P s) (partner s)`.
* `upper_gap`: `T^24 (9*P(s)-1) = T^28 (9*c(s)-1) + 4`. The two upper arms arrive four apart;
  whether they meet later depends on `s` and is not decided here.
* `not_keep`, `fee_partner`: `c(s)` is not `Keep`, so its fee is the high charge `2^632`.
* `weight_partner`, `weight_owner`: `W (c(s)) = 2^632 * c(s)` and `W (P(s)) = 2^65 * P(s)`.
* `dearer`: `W (P(s)) < W (c(s))`. The smaller number is the dearer one, so `c(s)` can never be
  the helper of a straight or crossed transfer for `P(s)`.
* `order_fails`, `paid_iff`, `paidCrossed_iff`: `c(s)` is a live row-82 number below `P(s)` that
  is not cheaper, so the order condition of the path-cover disjunct of `Row314CommonRank.Paid`
  fails. At the stock weight that disjunct can be dropped on the whole owner line.

Nothing here says that `P(s)` is or is not paid, and nothing about reaching 1. -/
namespace CollatzConjecture.Row314M331PartnerPrice
open Row314CommonRank (Guard Paid parent)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentPointed (fee)
open Row314LocalizedFootprints (LowDonors)
open Row314SmallerTransfers (Meets)
open H2TariffAnchor (W)
open M331OwnerCore (P)
open Row314M331PartnerOffBooks (partner not_foot not_low)
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The header of the partner: `partner s = parent (header s)`. -/
def header (s : ℕ) : ℕ := 47709591+75497472*s

theorem identities (s : ℕ) :
    27 * partner s = 16 * P s + 38 ∧ partner s < P s ∧ P s < 2 * partner s ∧
    partner s % 2304 = 2098 ∧ partner s % 9 = 1 ∧ partner s = 82+288*header s := by
  simp only [partner, P, header]; omega

private theorem segment (k a s d b e n : ℕ)
    (hs : s=2^k*d) (ha : shortcutStep^[k] a=b) (hd : shortcutSlope k a*d=e) :
    shortcutStep^[k] (a+s*n) = b+e*n := by
  rw [hs,Nat.mul_assoc,shortcutIterate_add_pow,ha,←Nat.mul_assoc,hd]

/-- The lower arm of the partner after 27 steps. -/
theorem partner_lower (s : ℕ) :
    shortcutStep^[27] (partner s) = 489650123+774840978*s := by
  unfold partner
  rw [show 27 = 9+18 by decide, Function.iterate_add_apply,
    segment 18 13740362290 21743271936 82944 3095072378 4897760256 s
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 9 3095072378 4897760256 9565938 489650123 774840978 s
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The lower arm of the owner after 23 steps: the same point. -/
theorem owner_lower (s : ℕ) :
    shortcutStep^[23] (P s) = 489650123+774840978*s := by
  unfold M331OwnerCore.P
  rw [show 23 = 5+18 by decide, Function.iterate_add_apply,
    segment 18 23186861362 36691771392 139968 1740978212 2754990144 s
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 5 1740978212 2754990144 86093442 489650123 774840978 s
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The upper arm of the partner after 28 steps. -/
theorem partner_upper (s : ℕ) :
    shortcutStep^[28] (9*partner s-1) = 178477469464+282429536481*s := by
  have origin : 9*partner s-1 = 123663260609+195689447424*s := by
    simp only [partner]; omega
  rw [origin, show 28 = 10+18 by decide, Function.iterate_add_apply,
    segment 18 123663260609 195689447424 746496 83566954151 132239526912 s
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 10 83566954151 132239526912 129140163 178477469464 282429536481 s
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The upper arm of the owner after 24 steps: four more. -/
theorem owner_upper (s : ℕ) :
    shortcutStep^[24] (9*P s-1) = 178477469468+282429536481*s := by
  have origin : 9*P s-1 = 208681752257+330225942528*s := by
    simp only [P]; omega
  rw [origin, show 24 = 6+18 by decide, Function.iterate_add_apply,
    segment 18 208681752257 330225942528 1259712 15668803903 24794911296 s
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 6 15668803903 24794911296 387420489 178477469468 282429536481 s
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The lower arms join, for every `s`. -/
theorem lower_join (s : ℕ) : shortcutStep^[23] (P s) = shortcutStep^[27] (partner s) :=
  (owner_lower s).trans (partner_lower s).symm

theorem meets_lower (s : ℕ) : Meets (P s) (partner s) :=
  ⟨23, 27, lower_join s⟩

/-- The upper arms arrive four apart, for every `s`. -/
theorem upper_gap (s : ℕ) :
    shortcutStep^[24] (9*P s-1) = shortcutStep^[28] (9*partner s-1) + 4 := by
  have a := owner_upper s
  have b := partner_upper s
  omega

theorem guard (s : ℕ) : Guard (header s) := by
  rintro (a | b | ⟨g, w, e, _⟩)
  · simp only [header] at a; omega
  · simp only [header] at b; omega
  · have d : 256 ∣ 4^(g+11) :=
      (show 256 ∣ 4^11 by norm_num).trans (pow_dvd_pow 4 (by omega))
    obtain ⟨c, hc⟩ := d
    change 3*(82+288*header s) = 278+4^(g+11)*w at e
    rw [hc, mul_assoc] at e
    generalize c*w = X at e
    simp only [header] at e
    omega

theorem live (s : ℕ) : Live (partner s) := by
  have l : Live (82+288*header s) := H2TariffAnchor.live_of_guard (guard s)
  rwa [← (identities s).2.2.2.2.2] at l

theorem not_raised (s : ℕ) : ¬Row314OwnThreeFourFive.Raised (partner s) := by
  change ¬(_ % 2304 = 1522 ∨ _ % 4608 = 370 ∨ _ % 9216 = 2674 ∨ _ % 9437184 = 6010930)
  simp only [partner]; omega

/-- The partner is in no donor footprint: not a Foot gate, not a low donor, and not one of the
two images `parent (127+288*t)`, `parent (1007+1728*t)`. -/
theorem not_keep (s : ℕ) : ¬ Row314TwoFamilyIndependentPointed.Keep (partner s) := by
  rintro ((foot | low | nope) | ⟨t, e, _⟩ | ⟨t, e, _⟩)
  · exact not_foot s foot
  · exact not_low s low
  · exact nope
  · change partner s = 82+288*(127+288*t) at e
    simp only [partner] at e; omega
  · change partner s = 82+288*(1007+1728*t) at e
    simp only [partner] at e; omega

theorem highCharge_eq : Row314StratifiedPrice.highCharge = 2^632 := by
  decide +kernel

/-- The fee of the partner is the high charge. -/
theorem fee_partner (s : ℕ) : fee (partner s) = 2^632 := by
  have five : partner s % 2304 = 2098 := (identities s).2.2.2.1
  rw [H2TariffAnchor.fee_eq (by omega) (by omega)]
  exact (Row314StratifiedPrice.at_high Row314OwnOneFullGradeTable.grade five
    (not_raised s) (not_keep s)).trans highCharge_eq

theorem weight_partner (s : ℕ) : W (partner s) = 2^632 * partner s := by
  have five : partner s % 2304 = 2098 := (identities s).2.2.2.1
  have row : partner s % 288 = 82 := by omega
  rw [H2TariffAnchor.W_eq (live s) row, fee_partner]

/-- The owner is in the Foot gate `b243_136[15] = 235629874 + 150994944*t`. -/
theorem foot_owner (s : ℕ) : Row314FootRank.Foot (P s) := by
  refine ⟨Row314FootRank.b243_136, .of243_136,
    Row314FootRank.b243_136[15]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (23186861362+36691771392*s) % 150994944 = 235629874 % 150994944
  omega

theorem weight_owner (s : ℕ) : W (P s) = 2^65 * P s :=
  M331OwnerCore.weight_P s (foot_owner s) (Row314M331OwnerLow.no_low s)

/-- The smaller number is the dearer one. -/
theorem dearer (s : ℕ) : W (P s) < W (partner s) := by
  rw [weight_owner, weight_partner]
  have lt : P s < 2 * partner s := (identities s).2.2.1
  have big : (2:ℕ)^65 * 2 ≤ 2^632 := by decide +kernel
  calc 2^65 * P s < 2^65 * (2 * partner s) :=
        Nat.mul_lt_mul_of_pos_left lt (by decide +kernel)
    _ = 2^65 * 2 * partner s := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2^632 * partner s := Nat.mul_le_mul_right _ big

/-- The partner is never cheaper than the owner, so it is never the helper of a transfer. -/
theorem not_cheaper (s : ℕ) : ¬ W (partner s) < W (P s) :=
  Nat.lt_asymm (dearer s)

/-- The order condition of the path-cover disjunct of `Paid` fails on the whole owner line. -/
theorem order_fails (s : ℕ) :
    ¬ ∀ c, Live c → c % 288 = 82 → c < P s → W c < W (P s) := by
  intro order
  have five : partner s % 2304 = 2098 := (identities s).2.2.2.1
  have row : partner s % 288 = 82 := by omega
  exact not_cheaper s (order (partner s) (live s) row (identities s).2.1)

theorem parent_h (s : ℕ) : parent (M331OwnerCore.h s) = P s :=
  ((M331OwnerCore.identities s).2.2.2.2.2.1).symm

/-- At the stock weight, `Paid` on the owner line is: merged, contracted, or one cheaper helper. -/
theorem paid_iff (s : ℕ) :
    Paid W (M331OwnerCore.h s) ↔
      OriginalPaidRayResidual.Merged (P s) ∨
      Row314SeedContraction.Contracted W (M331OwnerCore.h s) ∨
      ∃ c, 0 < c ∧ c % 9 = 1 ∧ W c < W (P s) ∧
        Meets (P s) c ∧ Meets (9 * P s - 1) (9 * c - 1) := by
  unfold Row314CommonRank.Paid
  rw [parent_h]
  constructor
  · rintro (m | c | t | ⟨_, order⟩)
    · exact Or.inl m
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr t)
    · exact absurd order (order_fails s)
  · rintro (m | c | t)
    · exact Or.inl m
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (Or.inl t))

/-- The same for the crossed criterion of the marked tile. -/
theorem paidCrossed_iff (s : ℕ) :
    Row314PaidCrossed.PaidCrossed W (M331OwnerCore.h s) ↔
      (OriginalPaidRayResidual.Merged (P s) ∨
        Row314SeedContraction.Contracted W (M331OwnerCore.h s) ∨
        ∃ c, 0 < c ∧ c % 9 = 1 ∧ W c < W (P s) ∧
          Meets (P s) c ∧ Meets (9 * P s - 1) (9 * c - 1)) ∨
      Row314PaidCrossed.Crossed W (M331OwnerCore.h s) := by
  unfold Row314PaidCrossed.PaidCrossed
  rw [paid_iff]

#print axioms lower_join
#print axioms upper_gap
#print axioms not_keep
#print axioms fee_partner
#print axioms weight_partner
#print axioms weight_owner
#print axioms dearer
#print axioms order_fails
#print axioms paid_iff
#print axioms paidCrossed_iff
end CollatzConjecture.Row314M331PartnerPrice
