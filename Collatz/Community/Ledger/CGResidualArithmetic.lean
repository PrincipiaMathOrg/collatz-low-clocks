import Collatz.Community.Ledger.CGRowArithmetic
import Collatz.Community.Ledger.Row314BatchPointed
/-! Residual/Discounted assembly arithmetic for rows C-G of the 71
pure binary-slope helper forms (notes n-2d3dd0019b, n-43c0fecfba),
building on `CGRowArithmetic`. For every t: Guard, h%32768 != 20871,
not Six, and OwnOne of the helper. Hence Residual, resp. Discounted,
follow from the remaining explicit inputs Tight, not Extra, not Paid
at the original stock, terminal, and the stock cost comparison.
Selector/Foot-or-Floor/not-Extra and terminal are NOT proved here. -/
namespace CollatzConjecture.CGResidualArithmetic

theorem guard_C (t : ℕ) : Row314CommonRank.Guard (CGWholeClassMergers.hC t) := by
  intro bad
  rcases bad with dvd | dvd | ⟨g, w, eq, _⟩
  · have e : 46 + 162 * CGWholeClassMergers.hC t =
        60 + 64 * (12219471441517379264698 + 17019715481382426771456 * t) := by
      unfold CGWholeClassMergers.hC
      ring
    rw [e] at dvd
    omega
  · have e : 56 + 216 * CGWholeClassMergers.hC t =
        32 + 128 * (8146314294344919509799 + 11346476987588284514304 * t) := by
      unfold CGWholeClassMergers.hC
      ring
    rw [e] at dvd
    omega
  · have hmod : (3 * Row314CommonRank.parent (CGWholeClassMergers.hC t)) % 4194304 =
        1461910 := by
      have e : 3 * Row314CommonRank.parent (CGWholeClassMergers.hC t) =
          1461910 + 4194304 * (994423131633901307 + 1385067991648960512 * t) := by
        unfold CGWholeClassMergers.hC Row314CommonRank.parent
        ring
      rw [e, Nat.add_mul_mod_self_left]
    have hpow : (4 : ℕ) ^ (g + 11) = 4194304 * 4 ^ g := by
      rw [pow_add]
      ring
    rw [hpow] at eq
    have e2 : 3 * Row314CommonRank.parent (CGWholeClassMergers.hC t) =
        278 + 4194304 * (4 ^ g * w) := by
      rw [eq]
      ring
    rw [e2, Nat.add_mul_mod_self_left] at hmod
    norm_num at hmod

theorem not_six_C (t : ℕ) :
    ¬ Row314CompSixCuts.Six (CGWholeClassMergers.hC t) := by
  intro hit
  obtain ⟨s, e | e | e | e | e | e⟩ := hit <;>
    · have hmod := (CGRowArithmetic.row_C t).2.2.2.2.1
      omega

theorem own_one_C (t : ℕ) :
    Row314OwnTwoLift.OwnOne (CGRowArithmetic.cC t) := by
  refine ⟨(CGRowArithmetic.row_C t).1, ?_⟩
  have e : CGRowArithmetic.cC t =
      44434 + 147456 * (7732634271585216565942 + 10770288703062316941312 * t) := by
    unfold CGRowArithmetic.cC CGRowArithmetic.wC
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem residual_C (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hC t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hC t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hC t) := by
  have hmod := (CGRowArithmetic.row_C t).2.2.2.2.1
  exact ⟨tight, by omega, not_six_C t, unpaid, extra⟩

theorem discounted_C (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hC t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hC t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hC t)
      (CGRowArithmetic.cC t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hC t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cC t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cC t) :=
  ⟨own_one_C t, CGWholeClassMergers.hC t, guard_C t,
    residual_C t tight extra unpaid,
    (CGRowArithmetic.row_C t).2.2.2.1, term, cost⟩

theorem guard_D (t : ℕ) : Row314CommonRank.Guard (CGWholeClassMergers.hD t) := by
  intro bad
  rcases bad with dvd | dvd | ⟨g, w, eq, _⟩
  · have e : 46 + 162 * CGWholeClassMergers.hD t =
        12 + 64 * (1876213011465329318015524 + 2326382359861460459323392 * t) := by
      unfold CGWholeClassMergers.hD
      ring
    rw [e] at dvd
    omega
  · have e : 56 + 216 * CGWholeClassMergers.hD t =
        96 + 128 * (1250808674310219545343682 + 1550921573240973639548928 * t) := by
      unfold CGWholeClassMergers.hD
      ring
    rw [e] at dvd
    omega
  · have hmod : (3 * Row314CommonRank.parent (CGWholeClassMergers.hD t)) % 4194304 =
        2983318 := by
      have e : 3 * Row314CommonRank.parent (CGWholeClassMergers.hD t) =
          2983318 + 4194304 * (152686605750759221843 + 189321481108517289984 * t) := by
        unfold CGWholeClassMergers.hD Row314CommonRank.parent
        ring
      rw [e, Nat.add_mul_mod_self_left]
    have hpow : (4 : ℕ) ^ (g + 11) = 4194304 * 4 ^ g := by
      rw [pow_add]
      ring
    rw [hpow] at eq
    have e2 : 3 * Row314CommonRank.parent (CGWholeClassMergers.hD t) =
        278 + 4194304 * (4 ^ g * w) := by
      rw [eq]
      ring
    rw [e2, Nat.add_mul_mod_self_left] at hmod
    norm_num at hmod

theorem not_six_D (t : ℕ) :
    ¬ Row314CompSixCuts.Six (CGWholeClassMergers.hD t) := by
  intro hit
  obtain ⟨s, e | e | e | e | e | e⟩ := hit <;>
    · have hmod := (CGRowArithmetic.row_D t).2.2.2.2.1
      omega

theorem own_one_D (t : ℕ) :
    Row314OwnTwoLift.OwnOne (CGRowArithmetic.cD t) := by
  refine ⟨(CGRowArithmetic.row_D t).1, ?_⟩
  have e : CGRowArithmetic.cD t =
      6994 + 147456 * (469053252866332329503881 + 581595589965365114830848 * t) := by
    unfold CGRowArithmetic.cD CGRowArithmetic.wD
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem residual_D (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hD t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hD t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hD t) := by
  have hmod := (CGRowArithmetic.row_D t).2.2.2.2.1
  exact ⟨tight, by omega, not_six_D t, unpaid, extra⟩

theorem discounted_D (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hD t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hD t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hD t)
      (CGRowArithmetic.cD t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hD t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cD t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cD t) :=
  ⟨own_one_D t, CGWholeClassMergers.hD t, guard_D t,
    residual_D t tight extra unpaid,
    (CGRowArithmetic.row_D t).2.2.2.1, term, cost⟩

theorem guard_E (t : ℕ) : Row314CommonRank.Guard (CGWholeClassMergers.hE t) := by
  intro bad
  rcases bad with dvd | dvd | ⟨g, w, eq, _⟩
  · have e : 46 + 162 * CGWholeClassMergers.hE t =
        28 + 64 * (8295838320693324999591 + 8509857740691213385728 * t) := by
      unfold CGWholeClassMergers.hE
      ring
    rw [e] at dvd
    omega
  · have e : 56 + 216 * CGWholeClassMergers.hE t =
        32 + 128 * (5530558880462216666394 + 5673238493794142257152 * t) := by
      unfold CGWholeClassMergers.hE
      ring
    rw [e] at dvd
    omega
  · have hmod : (3 * Row314CommonRank.parent (CGWholeClassMergers.hE t)) % 4194304 =
        3814550 := by
      have e : 3 * Row314CommonRank.parent (CGWholeClassMergers.hE t) =
          3814550 + 4194304 * (675117050837672932 + 692533995824480256 * t) := by
        unfold CGWholeClassMergers.hE Row314CommonRank.parent
        ring
      rw [e, Nat.add_mul_mod_self_left]
    have hpow : (4 : ℕ) ^ (g + 11) = 4194304 * 4 ^ g := by
      rw [pow_add]
      ring
    rw [hpow] at eq
    have e2 : 3 * Row314CommonRank.parent (CGWholeClassMergers.hE t) =
        278 + 4194304 * (4 ^ g * w) := by
      rw [eq]
      ring
    rw [e2, Nat.add_mul_mod_self_left] at hmod
    norm_num at hmod

theorem not_six_E (t : ℕ) :
    ¬ Row314CompSixCuts.Six (CGWholeClassMergers.hE t) := by
  intro hit
  obtain ⟨s, e | e | e | e | e | e⟩ := hit <;>
    · have hmod := (CGRowArithmetic.row_E t).2.2.2.2.1
      omega

theorem own_one_E (t : ℕ) :
    Row314OwnTwoLift.OwnOne (CGRowArithmetic.cE t) := by
  refine ⟨(CGRowArithmetic.row_E t).1, ?_⟩
  have e : CGRowArithmetic.cE t =
      90514 + 147456 * (51208878522798302466 + 52529986053649465344 * t) := by
    unfold CGRowArithmetic.cE CGRowArithmetic.wE
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem residual_E (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hE t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hE t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hE t) := by
  have hmod := (CGRowArithmetic.row_E t).2.2.2.2.1
  exact ⟨tight, by omega, not_six_E t, unpaid, extra⟩

theorem discounted_E (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hE t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hE t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hE t)
      (CGRowArithmetic.cE t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hE t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cE t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cE t) :=
  ⟨own_one_E t, CGWholeClassMergers.hE t, guard_E t,
    residual_E t tight extra unpaid,
    (CGRowArithmetic.row_E t).2.2.2.1, term, cost⟩

theorem guard_F (t : ℕ) : Row314CommonRank.Guard (CGWholeClassMergers.hF t) := by
  intro bad
  rcases bad with dvd | dvd | ⟨g, w, eq, _⟩
  · have e : 46 + 162 * CGWholeClassMergers.hF t =
        28 + 64 * (2622599826899182742439 + 8509857740691213385728 * t) := by
      unfold CGWholeClassMergers.hF
      ring
    rw [e] at dvd
    omega
  · have e : 56 + 216 * CGWholeClassMergers.hF t =
        32 + 128 * (1748399884599455161626 + 5673238493794142257152 * t) := by
      unfold CGWholeClassMergers.hF
      ring
    rw [e] at dvd
    omega
  · have hmod : (3 * Row314CommonRank.parent (CGWholeClassMergers.hF t)) % 4194304 =
        3814550 := by
      have e : 3 * Row314CommonRank.parent (CGWholeClassMergers.hF t) =
          3814550 + 4194304 * (213427720288019428 + 692533995824480256 * t) := by
        unfold CGWholeClassMergers.hF Row314CommonRank.parent
        ring
      rw [e, Nat.add_mul_mod_self_left]
    have hpow : (4 : ℕ) ^ (g + 11) = 4194304 * 4 ^ g := by
      rw [pow_add]
      ring
    rw [hpow] at eq
    have e2 : 3 * Row314CommonRank.parent (CGWholeClassMergers.hF t) =
        278 + 4194304 * (4 ^ g * w) := by
      rw [eq]
      ring
    rw [e2, Nat.add_mul_mod_self_left] at hmod
    norm_num at hmod

theorem not_six_F (t : ℕ) :
    ¬ Row314CompSixCuts.Six (CGWholeClassMergers.hF t) := by
  intro hit
  obtain ⟨s, e | e | e | e | e | e⟩ := hit <;>
    · have hmod := (CGRowArithmetic.row_F t).2.2.2.2.1
      omega

theorem own_one_F (t : ℕ) :
    Row314OwnTwoLift.OwnOne (CGRowArithmetic.cF t) := by
  refine ⟨(CGRowArithmetic.row_F t).1, ?_⟩
  have e : CGRowArithmetic.cF t =
      90514 + 147456 * (16188887820365325570 + 52529986053649465344 * t) := by
    unfold CGRowArithmetic.cF CGRowArithmetic.wF
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem residual_F (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hF t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hF t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hF t) := by
  have hmod := (CGRowArithmetic.row_F t).2.2.2.2.1
  exact ⟨tight, by omega, not_six_F t, unpaid, extra⟩

theorem discounted_F (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hF t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hF t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hF t)
      (CGRowArithmetic.cF t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hF t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cF t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cF t) :=
  ⟨own_one_F t, CGWholeClassMergers.hF t, guard_F t,
    residual_F t tight extra unpaid,
    (CGRowArithmetic.row_F t).2.2.2.1, term, cost⟩

theorem guard_G (t : ℕ) : Row314CommonRank.Guard (CGWholeClassMergers.hG t) := by
  intro bad
  rcases bad with dvd | dvd | ⟨g, w, eq, _⟩
  · have e : 46 + 162 * CGWholeClassMergers.hG t =
        12 + 64 * (20635579947584438343604491460 + 27134923845424074797548044288 * t) := by
      unfold CGWholeClassMergers.hG
      ring
    rw [e] at dvd
    omega
  · have e : 56 + 216 * CGWholeClassMergers.hG t =
        96 + 128 * (13757053298389625562402994306 + 18089949230282716531698696192 * t) := by
      unfold CGWholeClassMergers.hG
      ring
    rw [e] at dvd
    omega
  · have hmod : (3 * Row314CommonRank.parent (CGWholeClassMergers.hG t)) % 4194304 =
        3212694 := by
      have e : 3 * Row314CommonRank.parent (CGWholeClassMergers.hG t) =
          3212694 + 4194304 * (1679327795213577339160521 + 2208245755649745670373376 * t) := by
        unfold CGWholeClassMergers.hG Row314CommonRank.parent
        ring
      rw [e, Nat.add_mul_mod_self_left]
    have hpow : (4 : ℕ) ^ (g + 11) = 4194304 * 4 ^ g := by
      rw [pow_add]
      ring
    rw [hpow] at eq
    have e2 : 3 * Row314CommonRank.parent (CGWholeClassMergers.hG t) =
        278 + 4194304 * (4 ^ g * w) := by
      rw [eq]
      ring
    rw [e2, Nat.add_mul_mod_self_left] at hmod
    norm_num at hmod

theorem not_six_G (t : ℕ) :
    ¬ Row314CompSixCuts.Six (CGWholeClassMergers.hG t) := by
  intro hit
  obtain ⟨s, e | e | e | e | e | e⟩ := hit <;>
    · have hmod := (CGRowArithmetic.row_G t).2.2.2.2.1
      omega

theorem own_one_G (t : ℕ) :
    Row314OwnTwoLift.OwnOne (CGRowArithmetic.cG t) := by
  refine ⟨(CGRowArithmetic.row_G t).1, ?_⟩
  have e : CGRowArithmetic.cG t =
      145810 + 147456 * (127380123133237273725953650 + 167499529910025153071284224 * t) := by
    unfold CGRowArithmetic.cG CGRowArithmetic.wG
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem residual_G (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hG t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hG t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hG t) := by
  have hmod := (CGRowArithmetic.row_G t).2.2.2.2.1
  exact ⟨tight, by omega, not_six_G t, unpaid, extra⟩

theorem discounted_G (t : ℕ)
    (tight : Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hG t))
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hG t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hG t)
      (CGRowArithmetic.cG t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hG t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cG t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cG t) :=
  ⟨own_one_G t, CGWholeClassMergers.hG t, guard_G t,
    residual_G t tight extra unpaid,
    (CGRowArithmetic.row_G t).2.2.2.1, term, cost⟩

#print axioms guard_C
#print axioms not_six_G
#print axioms own_one_E
#print axioms discounted_D

end CollatzConjecture.CGResidualArithmetic
