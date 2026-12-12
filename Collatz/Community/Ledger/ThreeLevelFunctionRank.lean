import Collatz.Community.Ledger.ThreeFourLevelRank

namespace CollatzConjecture.ThreeLevelFunctionRank
open TriplingNineStackedThree
open ThreeLowPairRank (Q tariff step)
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Height6)
open ThreeHeightSixRank (earlier_below height6_paid)
open ThreeFourLevelRank (Open)
open private cap cap_bound off_price earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private full prior_below cheap7_imp_cheap from Collatz.Community.Ledger.ThreeCompanionSevenRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

/-- A level function on the bottom callers: every caller that is not an unraised cheap one
sits on the top level.  The rank multiplies the landed weight by `step ^ level`, so a caller
may buy every cheap helper of a strictly lower level inside the budget. -/
structure Levels where
  top : ℕ
  lvl : ℕ → ℕ
  le_top : ∀ b, lvl b ≤ top
  full : ∀ b, ¬Cheap7 b ∨ Height6 b → lvl b = top

noncomputable def W (L : Levels) (D b : ℕ) : ℕ := step D ^ L.lvl b * ThreeHeightSixRank.W b

private theorem step_pos (D : ℕ) : 0 < step D := Nat.succ_pos _

private theorem lvl_bound (L : Levels) (D c : ℕ) : step D ^ L.lvl c ≤ step D ^ L.top :=
  Nat.pow_le_pow_right (step_pos D) (L.le_top c)

private theorem inherits (L : Levels) {D b : ℕ} {P : ℕ → Prop} (full : ¬Cheap7 b ∨ Height6 b)
    (below : TriplingAgreementBelowWith (W L D) P b) :
    TriplingAgreementBelowWith ThreeHeightSixRank.W P b := by
  intro c pos unit h
  apply below c pos unit
  unfold W
  rw [L.full b full]
  exact (Nat.mul_le_mul_right _ (lvl_bound L D c)).trans_lt
    (Nat.mul_lt_mul_of_pos_left h (pow_pos (step_pos D) _))

private theorem old_floor (b : ℕ) (hb : Bottom b) : b ≤ ThreeHeightSixRank.W b := by
  have old : b ≤ ThreeCompanionSevenRank.W b := by have := earlier_floor b hb; omega
  unfold ThreeHeightSixRank.W
  split
  · exact old
  · exact old.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < ThreeCompanionSevenRank.K))

/-- The one purchase rule: a bottom caller buys every unraised cheap helper of a strictly
lower level whose size is at most `D` times its own. -/
theorem buy (L : Levels) {D b c : ℕ} {P : ℕ → Prop} (hb : Bottom b) (bp : 0 < b)
    (lower : L.lvl c < L.lvl b)
    (cheap : Cheap7 c) (six : ¬ Height6 c) (pos : 0 < c) (unit : c%9 = 1)
    (size : c ≤ D*b) (below : TriplingAgreementBelowWith (W L D) P b) : Q P c := by
  apply below c pos unit
  have fee := ThreeHeightSixCallerWalletRank.tariff c cheap six pos unit
  have gap : tariff * D < step D := Nat.lt_succ_self _
  have lp : 0 < step D ^ L.lvl c := pow_pos (step_pos D) _
  have upper : step D ^ L.lvl c * step D ≤ step D ^ L.lvl b := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (step_pos D) lower
  calc
    W L D c ≤ step D ^ L.lvl c * (tariff*c) := Nat.mul_le_mul le_rfl fee
    _ ≤ step D ^ L.lvl c * (tariff*(D*b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = step D ^ L.lvl c * ((tariff*D)*b) := by rw [Nat.mul_assoc tariff]
    _ < step D ^ L.lvl c * (step D*b) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right gap bp) lp
    _ = (step D ^ L.lvl c*step D)*b := (Nat.mul_assoc ..).symm
    _ ≤ W L D b := Nat.mul_le_mul upper (old_floor b hb)

private theorem retained (L : Levels) {D b : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bottom : Bottom b) (off : ¬Open b) (below : TriplingAgreementBelowWith (W L D) P b) :
    Q P b := by
  have previous := fun (scope : ¬Cheap7 b ∨ Height6 b) => inherits L scope below
  rcases bottom with row|row|row
  · obtain ⟨k,rfl⟩ : ∃ k,b=244+288*k := ⟨b/288,by omega⟩
    by_cases high : 2^8∣56+72*k
    · have outside : ¬Cheap7 (244+288*k) := by
        rintro (⟨_,lo⟩|⟨bad,_,_,_⟩|⟨bad,_,_,_⟩)
        · apply lo
          simpa only [show (244+288*k)/288=k by omega] using high
        · omega
        · omega
      obtain ⟨m,e⟩ := high
      exact ThreeDeepDropRank.q224_from8 inv k 8 m le_rfl e
        (prior_below (full _ outside) (earlier_below (Or.inl outside) (previous (Or.inl outside))))
    · exact (off (Or.inl ⟨k,rfl,high⟩)).elim
  · obtain ⟨i,rfl⟩ : ∃ i,b=91+144*i := ⟨b/144,by omega⟩
    by_cases top : 2^7∣272+432*i
    · have outside : ¬Cheap7 (91+144*i) := by
        rintro (⟨bad,_⟩|⟨_,lo,_,_⟩|⟨bad,_,_,_⟩)
        · omega
        · apply lo
          simpa only [show 3*(91+144*i)-1=272+432*i by omega] using top
        · omega
      obtain ⟨m,e⟩ := top
      exact ThreeDeepShiftRank.q303_from7 inv i 7 m le_rfl e
        (prior_below (full _ outside) (earlier_below (Or.inl outside) (previous (Or.inl outside))))
    · by_cases mid : 2^6∣272+432*i
      · have shape : 3*(91+144*i)-1=272+432*i := by omega
        have height : Height6 (91+144*i) := ⟨by omega,by rwa [shape],by rwa [shape]⟩
        exact height6_paid inv height (previous (Or.inr height))
      · by_cases mark : i%576=76
        · have outside := fun hc => nc_mark i mark (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside) (earlier_below (Or.inl outside) (previous (Or.inl outside)))
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u,hu⟩ : ∃ u,i=76+576*u := ⟨i/576,by omega⟩
          have hb : 91+144*i=11035+82944*u := by omega
          rw [hb] at bt ⊢
          exact selected_paid inv u bt
        · by_cases nine : Nine (91+144*i)
          · have outside := fun hc => nc_nine i nine (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ outside) (earlier_below (Or.inl outside) (previous (Or.inl outside)))
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_nine i nine)) bd
            have b9 := all_prior_below (full_nine i nine) ba
            exact nine_paid inv _ nine b9
          · exact (off (Or.inr (Or.inl ⟨i,rfl,mid,mark,nine⟩))).elim
  · obtain ⟨h,rfl⟩ : ∃ h,b=82+288*h := ⟨b/288,by omega⟩
    have cursor : (82+288*h)/288=h := by omega
    by_cases own : 2^6∣46+162*h
    · have outside : ¬Cheap7 (82+288*h) := by
        rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|⟨_,lo,_,_⟩)
        · omega
        · omega
        · exact lo (by rwa [cursor])
      obtain ⟨m,e⟩ := own
      exact ThreeDeepShiftRank.q314_from6 inv h 6 m le_rfl e
        (prior_below (full _ outside) (earlier_below (Or.inl outside) (previous (Or.inl outside))))
    · by_cases comp : 2^7∣56+216*h
      · have outside : ¬Cheap7 (82+288*h) := by
          rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|⟨_,_,lo,_⟩)
          · omega
          · omega
          · exact lo (by rwa [cursor])
        obtain ⟨m,e⟩ := comp
        exact ThreeCompanionSevenRank.companion_from7 inv h 7 m le_rfl e
          (earlier_below (Or.inl outside) (previous (Or.inl outside)))
      · by_cases seed : ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19
        · rcases seed with ⟨g,w,e,phase⟩
          have notSeed : (82+288*h)%9437184≠6010930 := by
            have div : 256∣4^(g+11) := by
              have d := Nat.pow_dvd_pow (4:ℕ) (by omega : 4≤g+11)
              norm_num at d
              exact d
            obtain ⟨z,hz⟩ := div
            rw [hz,Nat.mul_assoc] at e
            omega
          have outside := fun hc => nc_seed h g w e (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside) (earlier_below (Or.inl outside) (previous (Or.inl outside)))
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w e)) bd
          have b9 := all_prior_below (full314_of_ns h notSeed) ba
          have bt := nine_prior_below (nine_full314 h notSeed) b9
          have bs := original_below (scale314 h) bt
          exact seed_paid inv h g w e phase bs
        · exact (off (Or.inr (Or.inr ⟨h,rfl,fun bad => bad.elim own (fun rest => rest.elim comp seed)⟩))).elim



/-- For every level function: each paid guard removes its cases at the one rank `W L D`,
preserving the earlier callbacks and the off-bottom part of the rank comparison. -/
theorem criterion (L : Levels) (D : ℕ) (cut : ℕ → Prop) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (paid : ∀ b, Open b → cut b → TriplingAgreementBelowWith (W L D) P b → Q P b) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔
    (∀ b, Open b → ¬cut b → TriplingAgreementBelowWith (W L D) P b → Q P b) := by
  constructor
  · intro all b h _ _
    rcases h with ⟨k,rfl,_⟩ | ⟨i,rfl,_⟩ | ⟨t,rfl,_⟩ <;> exact all _ (by omega) (by omega)
  intro rest n pos unit
  apply agreement_of_rank_change inv (W:=W L D) (M:=(step D ^ L.top) * cap)
    (Nat.mul_pos (pow_pos (step_pos D) _) (by decide +kernel))
    (fun c _ _ => (Nat.mul_le_mul (lvl_bound L D c) (cap_bound c)).trans_eq
      (Nat.mul_assoc ..).symm)
    ?_ ?_ pos unit
  · intro b _ _ off
    have nc : ¬Cheap7 b := by
      rintro (⟨row,_⟩|⟨row,_,_,_⟩|⟨row,_,_,_⟩)
      · exact off (Or.inl row)
      · exact off (Or.inr (Or.inl row))
      · exact off (Or.inr (Or.inr row))
    simp only [W, L.full b (Or.inl nc), off_price b off, Nat.mul_assoc]
  · intro b _ _ _ hb below
    by_cases low : Open b
    · by_cases yes : cut b
      · exact paid b low yes below
      · exact rest b low yes below
    · exact retained L inv hb low below

private theorem invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

/-- Collatz at any level function: exactly the open callers outside the paid cut remain. -/
theorem collatz_iff_rest (L : Levels) (D : ℕ) (cut : ℕ → Prop)
    (paid : ∀ b, Open b → cut b →
      TriplingAgreementBelowWith (W L D) ReachesOne b → Q ReachesOne b) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔
    (∀ b, Open b → ¬cut b → TriplingAgreementBelowWith (W L D) ReachesOne b →
      Q ReachesOne b) :=
  ⟨fun all => (criterion L D cut invariant paid).mp
    (fun n pos _ => ⟨fun _ => all (9*n-1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (criterion L D cut invariant paid).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_rest (L : Levels) (D : ℕ) (cut : ℕ → Prop)
    (paid : ∀ b, Open b → cut b →
      TriplingAgreementBelowWith (W L D) ReachesOne b → Q ReachesOne b) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Open b → ¬cut b → TriplingAgreementBelowWith (W L D) ReachesOne b →
      Q ReachesOne b) :=
  ⟨fun h => (collatz_iff_rest L D cut paid).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_rest L D cut paid).mpr h)⟩

#print axioms buy
#print axioms criterion
#print axioms collatz_iff_rest
#print axioms open_steps_iff_rest
end CollatzConjecture.ThreeLevelFunctionRank
