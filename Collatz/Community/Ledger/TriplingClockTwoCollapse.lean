import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingSynchronizedCollateralResidual

/-! On clock-two collateral parents (`SynchronizedCollateral.ClockTwoPaid`) the
symmetric recognizer `TriplingSymmetricResidual.test` and the full-horizon recognizer
`TriplingFullHorizonResidual.test4` coincide with the short-ancestor recognizer
`TriplingShortAncestorResidual.extended`, which there equals
`bank B (6B-1) || shortAncestor B (9B-1)`, B = 10+144k.
Part lean-33b784c8f4fb, from findings n-ead992ac34 (Lemma A, @mali).
Lower arm: forward payment at clock 81 (TriplingSparseLowerLabel.first_label), with
2^80 ≤ B from the tower identity via the ternary order of 2 modulo 3^6.
Upper arm: the first r+L+5 iterates of 9B-1 stay ≥ B, covering the clock B.log2+1,
for every height L ≥ 77. -/

namespace CollatzConjecture.ClockTwoCollapse
open Function
set_option maxHeartbeats 1000000

private theorem iter_pos' (i x : ℕ) (hx : 0 < x) : 0 < shortcutStep^[i] x := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    unfold shortcutStep
    split
    · rename_i h
      have := Nat.even_iff.mp h
      omega
    · omega

private theorem odd_floor (j l v : ℕ) (hj : j ≤ l) (vp : 0 < v) :
    2^l*v-1 ≤ shortcutStep^[j] (2^l*v-1) := by
  obtain ⟨rest,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add,Nat.mul_assoc,
    (ResistantTwoBlockNative.Price.odd_run_exact j (2^rest*v) (by positivity)).2]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) j)) 1

private theorem tower_long {L r w : ℕ} (hL : 77 ≤ L) (tower : 3^(L+2)*w+1 = 2^(r+1)) :
    243 ≤ r+1 := by
  obtain ⟨c,hc⟩ : 3^(5+1) ∣ 3^(L+2)*w := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) w
  have mod : 2^(r+1) ≡ 1 [MOD 3^(5+1)] := by
    rw [← tower, hc]
    unfold Nat.ModEq
    norm_num
  have d := ResistantTwoBlockNative.Single.ternary_order_lower (by omega) mod
  have := Nat.le_of_dvd (by omega) d
  norm_num at this
  omega

private theorem sixteen_le (L : ℕ) (hL : 2 ≤ L) : 16*2^L ≤ 3^(L+2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [show 2+m+2 = m+4 by omega, pow_add, pow_add]
  have := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) m
  norm_num
  omega

/-- Every clock-two collateral parent is at least 2^80. -/
theorem big_parent {k L r w : ℕ} (hL : 77 ≤ L) (wp : 0 < w)
    (shape : 27*(10+144*k)+2 = 16*(2^L*w)) (tower : 3^(L+2)*w+1 = 2^(r+1)) :
    2^80 ≤ 10+144*k := by
  have p80 : 0 < (2:ℕ)^80 := by positivity
  by_cases hi : 81 ≤ L
  · have h1 : 2^81 ≤ 2^L := Nat.pow_le_pow_right (by decide) hi
    have h2 : 2^L ≤ 2^L*w := Nat.le_mul_of_pos_right _ wp
    have h3 : (2:ℕ)^81 = 2*2^80 := by norm_num
    omega
  · have long := tower_long hL tower
    have h1 : 3^(L+2) ≤ 3^82 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 3^(L+2)*w ≤ 3^82*w := Nat.mul_le_mul_right w h1
    have h3 : 2^243 ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) long
    have w14 : 14 ≤ w := by
      by_contra! small
      have h4 : 3^82*w ≤ 3^82*13 := Nat.mul_le_mul_left _ (by omega)
      have h5 : (3:ℕ)^82*13+1 < 2^243 := by norm_num
      omega
    have h6 : 2^77*14 ≤ 2^L*w :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hL) w14
    have h7 : (2:ℕ)^80 = 8*2^77 := by norm_num
    omega

private theorem lower_pay (k L w : ℕ) (hL : 77 ≤ L) (shape : 27*(10+144*k)+2 = 16*(2^L*w)) :
    196609*shortcutStep^[81] (10+144*k) < 10+144*k := by
  have div : 2^77 ∣ 2^L*w := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hL) w
  exact (TriplingSparseLowerLabel.first_label (10+144*k) (2^L*w) shape div).1

private theorem lower_clock (k : ℕ) (big : 2^80 ≤ 10+144*k) : 80 ≤ (10+144*k).log2 := by
  rw [Nat.le_log2 (by omega)]
  exact big

private theorem lower_check (k : ℕ) (lg : 80 ≤ (10+144*k).log2)
    (pos : 0 < shortcutStep^[81] (10+144*k))
    (low : 196609*shortcutStep^[81] (10+144*k) < 10+144*k) :
    ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) = true := by
  apply (ResistantTwoBlockNative.forwardCheck_true _ _).mpr
  refine ⟨81, ?_, pos, low.le⟩
  omega

/-- The lower operand of a clock-two collateral parent pays forward at clock 81. -/
theorem lower_forward (k : ℕ) (h : SynchronizedCollateral.ClockTwoPaid k) :
    ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) = true := by
  obtain ⟨L,r,w,a,H,hL,wp,_,shape,tower,_,_⟩ := h
  exact lower_check k (lower_clock k (big_parent hL wp shape tower))
    (iter_pos' 81 (10+144*k) (by omega)) (lower_pay k L w hL shape)

/-- The upper operand 9B-1 of a clock-two collateral parent never pays forward
within the original clock, at every height L ≥ 77 (generalises Height77.upper_noForward). -/
theorem upper_no_forward (k : ℕ) (h : SynchronizedCollateral.ClockTwoPaid k) :
    ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) = false := by
  obtain ⟨L,r,w,a,H,hL,wp,_,shape,tower,_,_⟩ := h
  set B := 10+144*k with hB
  have bp : 0 < B := by omega
  have tp : 0 < 2^L*w := by positivity
  have e4 : 2^(L+2)*w = 4*(2^L*w) := by rw [pow_add]; ring
  have first : shortcutStep (9*B-1) = 8*(2^L*w)-2 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have two : shortcutStep^[2] (9*B-1) = 2^(L+2)*w-1 := by
    change shortcutStep (shortcutStep (9*B-1)) = _
    rw [first, e4, shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]; omega
  have run : shortcutStep^[L+2] (2^(L+2)*w-1) = 3^(L+2)*w-1 :=
    (ResistantTwoBlockNative.Price.odd_run_exact _ _ wp).2
  have tw : 3^(L+2)*w+1 = 2*2^r := by rw [tower, pow_succ]; ring
  have p2r : 0 < (2:ℕ)^r := by positivity
  have bridge : shortcutStep (3^(L+2)*w-1) = 2^r-1 := by
    rw [show 3^(L+2)*w-1 = 2*(2^r-1) by omega, shortcutStep,
      ite_eq_left (by rw [Nat.even_iff]; omega)]; omega
  have mers : shortcutStep^[L+5] (9*B-1) = 2^r-1 := by
    rw [show L+5 = 1+((L+2)+2) by omega, iterate_add_apply, iterate_add_apply, two, run,
      iterate_one, bridge]
  have size : 16*(2^L*w) ≤ 3^(L+2)*w := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right w (sixteen_le L (by omega))
  have large : B < 2^r := by omega
  have lim : B.log2 < r := (Nat.log2_lt bp.ne').mpr large
  apply Bool.eq_false_iff.mpr
  intro good
  obtain ⟨i,hi,_,cost⟩ := (ResistantTwoBlockNative.forwardCheck_true _ _).mp good
  have floor : B ≤ shortcutStep^[i] (9*B-1) := by
    rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i ≤ L+4) ∨ L+5 ≤ i by omega) with h0|h1|⟨a2,a3⟩|h5
    · subst h0; simp only [iterate_zero, id_eq]; omega
    · subst h1; simp only [iterate_one, first]; omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a2
      rw [Nat.add_comm 2 j, iterate_add_apply, two]
      exact le_trans (by omega) (odd_floor j (L+2) w (by omega) wp)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h5
      rw [Nat.add_comm (L+5) j, iterate_add_apply, mers]
      have := odd_floor j r 1 (by omega) (by decide)
      rw [Nat.mul_one] at this
      omega
  omega

private theorem sa_of_search {B c x : ℕ} (hc : c ≤ B.log2+1)
    (h : TriplingShortAncestorResidual.search B c x = true) :
    TriplingShortAncestorResidual.shortAncestor B x = true := by
  obtain ⟨y,j,yp,pay,jc,orb⟩ := (TriplingShortAncestorResidual.search_iff ..).mp h
  exact (TriplingShortAncestorResidual.shortAncestor_iff ..).mpr ⟨y,j,yp,pay,by omega,orb⟩

/-- On ClockTwoPaid parents R₄ = R₃ = R₂, and R₂ is the bank-or-short-ancestor test. -/
theorem collapse (k : ℕ) (h : SynchronizedCollateral.ClockTwoPaid k) :
    TriplingFullHorizonResidual.test4 k = TriplingShortAncestorResidual.extended k ∧
    TriplingSymmetricResidual.test k = TriplingShortAncestorResidual.extended k ∧
    TriplingShortAncestorResidual.extended k =
      (TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1) ||
        TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1)) := by
  have lo := lower_forward k h
  have up := upper_no_forward k h
  have e3 : TriplingShortAncestorResidual.extended k =
      (TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1) ||
        TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1)) := by
    change (((ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) ||
        TriplingExactWordDecision.bank (10+144*k) (10+144*k)) &&
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) ||
        TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1))) ||
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) &&
        TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1))) = _
    rw [lo, up]
    simp only [Bool.true_or, Bool.true_and, Bool.false_or]
  have ext_of_sa (hs : TriplingShortAncestorResidual.shortAncestor (10+144*k)
      (9*(10+144*k)-1) = true) : TriplingShortAncestorResidual.extended k = true := by
    rw [e3, hs, Bool.or_true]
  have e2 : TriplingSymmetricResidual.test k = TriplingShortAncestorResidual.extended k := by
    change (TriplingShortAncestorResidual.extended k || TriplingSymmetricResidual.pairSearch k) = _
    cases hp : TriplingSymmetricResidual.pairSearch k
    · rw [Bool.or_false]
    · change (TriplingShortAncestorResidual.search (10+144*k)
          (TriplingSymmetricResidual.clock (10+144*k)) (10+144*k) &&
        TriplingShortAncestorResidual.search (10+144*k)
          (TriplingSymmetricResidual.clock (10+144*k)) (9*(10+144*k)-1)) = true at hp
      have c : TriplingSymmetricResidual.clock (10+144*k) ≤ (10+144*k).log2+1 :=
        Nat.min_le_left _ _
      rw [ext_of_sa (sa_of_search c (Bool.and_eq_true_iff.mp hp).2)]
      rfl
  have e1 : TriplingFullHorizonResidual.test4 k = TriplingShortAncestorResidual.extended k := by
    change (TriplingSymmetricResidual.test k || TriplingFullHorizonResidual.fullPair k) = _
    rw [e2]
    cases hp : TriplingFullHorizonResidual.fullPair k
    · rw [Bool.or_false]
    · change (TriplingShortAncestorResidual.search (10+144*k) ((10+144*k).log2+1) (10+144*k) &&
        TriplingShortAncestorResidual.search (10+144*k) ((10+144*k).log2+1)
          (9*(10+144*k)-1)) = true at hp
      rw [ext_of_sa (sa_of_search le_rfl (Bool.and_eq_true_iff.mp hp).2)]
      rfl
  exact ⟨e1, e2, e3⟩

#print axioms collapse
#print axioms lower_forward
#print axioms upper_no_forward
end CollatzConjecture.ClockTwoCollapse
