import Collatz.Community.Ledger.Thin43Transport
import Collatz.Community.Ledger.Row314ExternalPartners

/- The old tariff isolates every live price from every other natural
   index, whether or not that index has the height-one phase.
   See n-a635d8dc5b. Compare the two-live-buyer injection in
   @kelvinleung's n-261425c9b2. -/
namespace CollatzConjecture.Row314SourcePrices
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314BatchRetainedShield (stock)
open Row314ResidualBuyerRank (Source Live)
open Thin43Transport (Mark marked source_price)

set_option maxHeartbeats 10000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 2048

private theorem fees {n : ℕ} (row : n%288=82) :
    (fee n = 1 ∧ n%576=370) ∨ (fee n = 2^30 ∧ n%576=82) ∨ 2^32 ∣ fee n := by
  classical
  unfold Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyPrice.price
  split
  · right; right; decide +kernel
  unfold Row314FlexiblePrice.price
  split
  · rename_i one
    split
    · exact Or.inr (Or.inl ⟨rfl,one⟩)
    · right; right
      unfold Row314FootRank.factor
      exact pow_dvd_pow 2 (by omega)
  rename_i off
  have phase : n%576=370 := by omega
  unfold Row314StratifiedPrice.price
  split
  · split
    · right; right; decide +kernel
    split
    · exact Or.inl ⟨rfl,phase⟩
    split <;> right <;> right <;> decide +kernel
  unfold Row314FootRank.price
  split
  · right; right
    exact dvd_mul_of_dvd_left (by decide +kernel : 2^32 ∣ Row314FootRank.high) _
  split
  · right; right; decide +kernel
  exact Or.inl ⟨rfl,phase⟩

private theorem offrow {n : ℕ} (off : ¬(ThreeRow224Price.Live n ∧ n%288=82)) :
    2^32 ∣ stock n := by
  change 2^32 ∣ ThreeRow314Price.weight ThreeRow224Closed.scale fee
    (Row314TariffBottom.ceiling Row314FootRank.high) n
  rw [ThreeRow314Price.at_protected off]
  apply dvd_mul_of_dvd_left
  unfold Row314TariffBottom.ceiling
  exact dvd_mul_of_dvd_left (by decide +kernel : 2^32 ∣ Row314FootRank.high) _

/-- Outside the high 2-adic block all prices have one of three forms. -/
theorem shape (n : ℕ) :
    (old n = n ∧ n%576=82) ∨ (old n = K*n ∧ n%576=370) ∨
    (old n = K*(2^30*n) ∧ n%576=82) ∨ 2^32 ∣ old n := by
  classical
  by_cases tag : Mark n
  · exact Or.inl ⟨marked tag,tag.1.1⟩
  have full : old n = K*stock n := Row314CostlyTerminalLift.at_retained tag
  right
  rw [full]
  by_cases on : ThreeRow224Price.Live n ∧ n%288=82
  · have rate : stock n = fee n*n :=
      ThreeRow314Price.at_open314 (L:=ThreeRow224Closed.scale) (price:=fee)
        (multiplier:=Row314TariffBottom.ceiling Row314FootRank.high) on.1 on.2
    rw [rate]
    rcases fees on.2 with ⟨eq,phase⟩ | ⟨eq,phase⟩ | high
    · rw [eq, one_mul]
      exact Or.inl ⟨rfl,phase⟩
    · rw [eq]
      exact Or.inr (Or.inl ⟨rfl,phase⟩)
    · exact Or.inr (Or.inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left high _) _))
  · exact Or.inr (Or.inr (dvd_mul_of_dvd_right (offrow on) _))

theorem source_shape {h : ℕ} (src : Source h) :
    old (parent h) = parent h ∨ old (parent h) = K*(2^30*parent h) := by
  by_cases tag : Mark (parent h)
  · exact Or.inl (marked tag)
  exact Or.inr (source_price src tag).2.2

private theorem residues (n : ℕ) : (K*n)%576=n%576 := by
  rw [Nat.mul_mod,show K%576=1 by decide +kernel,one_mul,Nat.mod_mod]

private theorem low_phase {n : ℕ} (one : n%576=82) : (K*(2^30*n))%576=64 := by
  rw [residues,Nat.mul_mod,one]
  decide +kernel

private theorem not_high {n : ℕ} (one : n%576=82) : ¬ 2^32 ∣ K*(2^30*n) := by
  rw [show K*(2^30*n)=2^30*(K*n) by ring,
      show (2:ℕ)^32=2^30*4 by decide +kernel]
  intro div
  have small : 4 ∣ K*n := by
    obtain ⟨x,hx⟩ := div
    refine ⟨x,Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)^30) ?_⟩
    rw [hx,Nat.mul_assoc]
  have t := (residues n).trans one
  omega

/-- Each live price has exactly one owner among all indices. -/
theorem isolate {h n : ℕ} (src : Source h) (same : old n = old (parent h)) :
    n = parent h := by
  have one : parent h%576=82 := (Row314ResidualBuyerRank.live_facts
    (show Live (parent h) from ⟨h,rfl,src⟩)).1
  have kp : 0 < K := Nat.succ_pos _
  rcases source_shape src with light | heavy
  · rw [light] at same
    rcases shape n with ⟨e,_⟩ | ⟨e,phase⟩ | ⟨e,phase⟩ | high
    · exact e.symm.trans same
    · have r := (residues n).trans phase
      rw [← e,same] at r
      omega
    · have r := low_phase phase
      rw [← e,same] at r
      omega
    · rw [same] at high
      omega
  · rw [heavy] at same
    have r := low_phase one
    rw [← same] at r
    rcases shape n with ⟨e,phase⟩ | ⟨e,phase⟩ | ⟨e,_⟩ | high
    · rw [e,phase] at r
      contradiction
    · rw [e,residues,phase] at r
      contradiction
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)^30)
        (Nat.eq_of_mul_eq_mul_left kp (e.symm.trans same))
    · rw [same] at high
      exact (not_high one high).elim

#print axioms shape
#print axioms isolate
end CollatzConjecture.Row314SourcePrices

/- Exact recognition, spectrum and edge representatives for the residual
   rank. See n-a635d8dc5b. The invariant reduction in all_comparisons
   adapts @kelvinleung's OriginalSourceOrbitGraph argument in n-261425c9b2
   to the Community imports. The separation lemma below keeps both the
   original cutoff and the upper bound at the actual residual rank. -/

namespace CollatzConjecture.Row314RankSpectrum
open Row314CommonRank (parent Below)
open Row314ExternalBudget (previous External)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (rank Live Source)
open Row314CertifiedBudgetRank (Supports budget Discounted)
open Row314FundedBasin (Path supports_iff_path)
open Row314ExternalPartners (original_wall rank_eq source_partner)
open Row314SourcePrices (isolate)
open ThreeLowPairRank (Q)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private purchases remaining_iff from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private attained least from Collatz.Community.Ledger.Row314CertifiedBudgetRank
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 4096

private theorem all_comparisons {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (step : ∀ h, Source h → Below rank P (parent h) → Q P (parent h)) :
    ∀ c, 0<c → c%9=1 → Q P c := by
  classical
  have mix : Row314BatchMixedPrice.Remaining P := by
    apply (Row314BatchJointFrontier.remaining_iff inv).mpr
    apply (Row314PrimitiveJointFrontier.remaining_iff inv).mpr
    apply (Row314FloorSourceJointFrontier.remaining_iff inv).mpr
    apply (Row314FloorSquareFrontier.remaining_iff inv).mpr
    apply (Row314PrepaidFrontier.remaining_iff inv).mpr
    apply (Row314ExternalFrontier.remaining_iff inv).mpr
    apply (Row314ResidualBuyerRank.remaining_iff inv).mpr
    apply (Row314Ray40CommonBudget.remaining_iff inv).mpr
    apply (Row314Ray40ThreeGates.remaining_iff inv).mpr
    exact (Row314ExternalPartners.remaining_iff P).mpr step
  apply (Row314CostedPointed.criterion inv tariff positive (purchases inv)).mpr
  apply (remaining_iff inv).mpr
  intro h guard callback unpaid seed below
  by_cases ray : Row314BatchFloorRay16.Cut (parent h)
  · exact Row314BatchFloorRay16.successor_pay inv ray below
  by_cases scale : parent h%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r
  · obtain ⟨one,paid,m,r,member,addr⟩ := scale
    exact Row314BatchFloorAllScales.pay inv member addr one paid below
  by_cases multi : parent h%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)
  · exact Row314BatchMixedPrice.pay inv multi.1 multi.2 below
  exact mix h guard callback unpaid seed ray scale multi below

/-- An unavailable comparison forces a genuine buyer between two prices. -/
theorem separate {c k : ℕ} (cp : 0<c) (cu : c%9=1) (miss : ¬Supports old c k) :
    ∃ h, Source h ∧ k ≤ old (parent h) ∧ rank (parent h) ≤ rank c := by
  classical
  by_contra none
  apply miss
  intro P inv below
  by_cases yes : Q P c
  · exact yes
  refine all_comparisons inv ?_ c cp cu
  intro h src smaller
  by_cases low : old (parent h) < k
  · exact below (parent h) (by unfold parent; omega) (by unfold parent; omega) low
  have lt : rank c < rank (parent h) :=
    lt_of_not_ge (fun le => none ⟨h,src,le_of_not_gt low,le⟩)
  exact (yes (smaller c cp cu lt)).elim

theorem ceiling (c : ℕ) : rank c ≤ 2*old c+1 := by
  have a : rank c ≤ 2*previous c+1 :=
    Row314CertifiedBudgetRank.ceiling previous (fun b => ¬Live b) c
  have b : previous c ≤ old c := Row314PrepaidRank.le_old old c
  omega

/-- Recognition with no guessed helper or representation of the index. -/
theorem live_iff {c : ℕ} (cp : 0<c) (cu : c%9=1) :
    Live c ↔ ¬Supports old c (old c) := by
  constructor
  · rintro ⟨h,rfl,src⟩
    exact original_wall src
  · intro miss
    obtain ⟨h,src,lo,hi⟩ := separate cp cu miss
    rw [rank_eq src] at hi
    have cap := ceiling c
    have same : old c = old (parent h) := by omega
    exact ⟨h,(isolate src same).symm,src⟩

theorem source_iff (h : ℕ) :
    Source h ↔ ¬Path old (old (parent h)) (parent h) (9*parent h-1) := by
  rw [← supports_iff_path,← live_iff (show 0<parent h by unfold parent; omega)
    (by unfold parent; omega)]
  constructor
  · exact fun src => ⟨h,rfl,src⟩
  · rintro ⟨g,eq,src⟩
    have e : g=h := by unfold parent at eq; omega
    exact e ▸ src

private theorem discount {c : ℕ} (cp : 0<c) (cu : c%9=1) (off : ¬Live c) :
    Discounted previous (fun x => ¬Live x) c := by
  classical
  have available : Supports old c (old c) := by
    by_contra blocked
    exact off ((live_iff cp cu).mpr blocked)
  have support : Supports previous c (previous c) :=
    fun P inv => (Row314PrepaidRank.step_iff inv c).mp (available P inv)
  rcases attained previous (fun b => ¬Live b) c with full | done
  · exact ⟨off,by rw [full]; exact support⟩
  exact done

private theorem even_price {c : ℕ} (cp : 0<c) (cu : c%9=1) (off : ¬Live c) :
    rank c = 2*budget previous (fun b => ¬Live b) c := by
  have disc := discount cp cu off
  unfold Row314ResidualBuyerRank.rank Row314CertifiedBudgetRank.weight
  rw [if_pos disc]

theorem odd_iff {c : ℕ} (cp : 0<c) (cu : c%9=1) : rank c % 2 = 1 ↔ Live c := by
  by_cases live : Live c
  · obtain ⟨h,rfl,src⟩ := live
    rw [rank_eq src]
    exact iff_of_true (by omega) ⟨h,rfl,src⟩
  · rw [even_price cp cu live]
    exact iff_of_false (by omega) live

theorem threshold {c : ℕ} (cp : 0<c) (cu : c%9=1) (k : ℕ) :
    Supports old c k ↔ rank c ≤ 2*k := by
  classical
  by_cases live : Live c
  · obtain ⟨h,rfl,src⟩ := live
    rw [supports_iff_path,Row314ExternalPartners.original_threshold src,rank_eq src]
    omega
  rw [even_price cp cu live]
  constructor
  · intro cert
    have prev : Supports previous c k := Row314OriginalWallet.supports_iff.mpr cert
    have upper : budget previous (fun b => ¬Live b) c ≤ k := least (Or.inr ⟨live,prev⟩)
    exact Nat.mul_le_mul_left _ upper
  · intro bound
    have cert := (discount cp cu live).2
    apply Row314OriginalWallet.supports_iff.mp
    exact Row314CertifiedBudgetRank.mono cert (by omega)

theorem path_iff {c : ℕ} (cp : 0<c) (cu : c%9=1) (k : ℕ) :
    Path old k c (9*c-1) ↔ rank c ≤ 2*k := by
  rw [← supports_iff_path,threshold cp cu]

open Relation
open Row314SmallerTransfers (Meets)
open TriplingReceiverUnionGraph (Edge)
open private price from Collatz.Community.Ledger.Row314FundedBasin

theorem zero_iff {c : ℕ} (cp : 0<c) (cu : c%9=1) :
    rank c = 0 ↔ Meets c (9*c-1) := by
  have test : Path old 0 c (9*c-1) ↔ rank c=0 := by
    rw [path_iff cp cu]
    omega
  rw [← test]
  refine ⟨?_,Row314FundedBasin.of_meets⟩
  intro path
  apply (TriplingReceiverUnionGraph.eqvGen_iff_meet shortcutStep c (9*c-1)).mp
  suffices raw : ∀ x y, Path old 0 x y →
      EqvGen (fun x y => y = shortcutStep x) x y from raw _ _ path
  intro x y edgePath
  change EqvGen _ _ _ at edgePath
  induction edgePath with
  | rel a b e =>
    rcases e with step|⟨_,ap,_,charge,_⟩
    · exact .rel _ _ step
    · have bad : old a < 0 := by simpa [price,ap.ne'] using charge
      omega
  | refl a => exact .refl a
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b d _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- The unordered endpoints agree after contracting all strictly
    cheaper gates of the original tariff. -/
def PairedAt (k b c : ℕ) : Prop :=
  (Path old k c b ∧ Path old k (9*c-1) (9*b-1)) ∨
  (Path old k c (9*b-1) ∧ Path old k (9*c-1) b)

private theorem align {k b c : ℕ} (unique : ∀ n, old n=k → n=b)
    (next : Supports old c (k+1)) (miss : ¬Path old k c (9*c-1)) :
    PairedAt k b c := by
  classical
  let E := Edge (price old k) 0 (fun _ => True)
  let R := EqvGen E
  have move {x y : ℕ} (e : E x y) (s : ℕ) : R s x ↔ R s y := by
    have go := EqvGen.rel _ _ e
    exact ⟨fun p => EqvGen.trans _ _ _ p go,
      fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ go)⟩
  have carry (s : ℕ) (same : R s b ↔ R s (9*b-1)) : R s c ↔ R s (9*c-1) := by
    apply next (R s) (fun _ => move (.inl rfl) s)
    intro n pos unit affordable
    by_cases lt : old n < k
    · exact move (.inr ⟨trivial,pos,unit,by simpa [price,pos.ne'] using lt,rfl⟩) s
    rw [unique n (by omega)]
    exact same
  have low : ¬(R c b ↔ R c (9*b-1)) :=
    fun eq => miss ((carry c eq).mp (.refl c))
  have high : ¬(R (9*c-1) b ↔ R (9*c-1) (9*b-1)) :=
    fun eq => miss (EqvGen.symm _ _ ((carry (9*c-1) eq).mpr (.refl (9*c-1))))
  by_cases left : R c b
  · have no : ¬R (9*c-1) b :=
      fun yes => miss (.trans _ _ _ left (.symm _ _ yes))
    exact Or.inl ⟨left,Classical.byContradiction (fun bad => high (iff_of_false no bad))⟩
  · have other : R c (9*b-1) := by
      by_contra bad
      exact low (iff_of_false left bad)
    have no : ¬R (9*c-1) (9*b-1) :=
      fun yes => miss (.trans _ _ _ other (.symm _ _ yes))
    exact Or.inr ⟨other,Classical.byContradiction (fun bad => high (iff_of_false bad no))⟩

private theorem pair_labels {k b c : ℕ} (pair : PairedAt k b c)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (ask : ∀ n, 0<n → n%9=1 → old n<k → Q P n) : Q P b ↔ Q P c := by
  unfold Q
  rcases pair with ⟨a,d⟩ | ⟨a,d⟩
  · have l := Row314FundedBasin.label inv ask a
    have u := Row314FundedBasin.label inv ask d
    exact ⟨fun q => l.trans (q.trans u.symm),fun q => l.symm.trans (q.trans u)⟩
  · have l := Row314FundedBasin.label inv ask a
    have u := Row314FundedBasin.label inv ask d
    exact ⟨fun q => l.trans (q.symm.trans u.symm),fun q => u.symm.trans (q.symm.trans l)⟩

theorem pair_iff {h c : ℕ} (src : Source h) (cp : 0<c) (cu : c%9=1) :
    (rank c = rank (parent h) ∨ rank c = rank (parent h)+1) ↔
      PairedAt (old (parent h)) (parent h) c := by
  rw [rank_eq src]
  constructor
  · intro bounds
    refine align (fun n eq => isolate src eq) ?_ ?_
    · rw [threshold cp cu]
      omega
    · rw [path_iff cp cu]
      omega
  · intro paired
    have lower : ¬Supports old c (old (parent h)) := by
      intro cert
      apply original_wall src
      intro P inv ask
      exact (pair_labels paired inv ask).mpr (cert P inv ask)
    have upper : Supports old c (old (parent h)+1) := by
      intro P inv ask
      exact (pair_labels paired inv (fun n p u fee => ask n p u (by omega))).mp
        (ask (parent h) (by unfold parent; omega) (by unfold parent; omega) (by omega))
    rw [threshold cp cu] at lower upper
    omega

theorem external_gap {h c : ℕ} (src : Source h) (cp : 0<c) (cu : c%9=1)
    (ext : External c)
    (arms : (Meets (parent h) c ∧ Meets (9*parent h-1) (9*c-1)) ∨
            (Meets (parent h) (9*c-1) ∧ Meets (9*parent h-1) c)) :
    rank c = rank (parent h)+1 := by
  have paired : PairedAt (old (parent h)) (parent h) c := by
    rcases arms with ⟨a,d⟩ | ⟨a,d⟩
    · exact Or.inl ⟨.symm _ _ (Row314FundedBasin.of_meets a),
        .symm _ _ (Row314FundedBasin.of_meets d)⟩
    · exact Or.inr ⟨.symm _ _ (Row314FundedBasin.of_meets d),
        .symm _ _ (Row314FundedBasin.of_meets a)⟩
  have off : ¬Live c := fun yes => ext (Row314ResidualBuyerRank.live_facts yes).1
  have parity := mt (odd_iff cp cu).mp off
  rcases (pair_iff src cp cu).mpr paired with tied|gap
  · rw [tied,rank_eq src] at parity
    omega
  exact gap

theorem odd_unique {h c : ℕ} (src : Source h) (cp : 0<c) (cu : c%9=1)
    (same : rank c = rank (parent h)) : c=parent h := by
  rw [rank_eq src] at same
  have live : Live c := (odd_iff cp cu).mp (by omega)
  obtain ⟨g,rfl,src'⟩ := live
  rw [rank_eq src'] at same
  exact isolate src (by omega)

theorem represent {c : ℕ} (cp : 0<c) (cu : c%9=1) (pos : 0<rank c) :
    ∃ h, Source h ∧ (rank c=rank (parent h) ∨ rank c=rank (parent h)+1) := by
  let k := (rank c - 1) / 2
  have lower : 2*k < rank c := by unfold k; omega
  have upper : rank c ≤ 2*k+2 := by unfold k; omega
  have miss : ¬Supports old c k := mt (threshold cp cu k).mp (not_le_of_gt lower)
  obtain ⟨h,src,lo,hi⟩ := separate cp cu miss
  refine ⟨h,src,?_⟩
  rw [rank_eq src] at hi ⊢
  omega

theorem spectrum (r : ℕ) :
    (∃ c, 0<c ∧ c%9=1 ∧ rank c=r) ↔
    r=0 ∨ ∃ h, Source h ∧ (r=2*old (parent h)+1 ∨ r=2*old (parent h)+2) := by
  constructor
  · rintro ⟨c,cp,cu,rfl⟩
    rcases Nat.eq_zero_or_pos (rank c) with zero|pos
    · exact Or.inl zero
    obtain ⟨h,src,inside⟩ := represent cp cu pos
    rw [rank_eq src] at inside
    exact Or.inr ⟨h,src,by omega⟩
  · rintro (rfl | ⟨h,src,lo|hi⟩)
    · refine ⟨1,by decide,by decide,(zero_iff (by decide : 0<1) (by decide)).mpr ?_⟩
      exact ⟨0,3,by decide +kernel⟩
    · exact ⟨parent h,by unfold parent; omega,by unfold parent; omega,
        (rank_eq src).trans lo.symm⟩
    · obtain ⟨c,cp,cu,ext,arms⟩ := source_partner src
      refine ⟨c,cp,cu,?_⟩
      rw [external_gap src cp cu ext arms,rank_eq src]
      omega

theorem residues {c : ℕ} (cp : 0<c) (cu : c%9=1) :
    rank c=0 ∨ rank c%1152=129 ∨ rank c%1152=130 ∨
      rank c%1152=165 ∨ rank c%1152=166 := by
  rcases (spectrum (rank c)).mp ⟨c,cp,cu,rfl⟩ with zero | ⟨h,src,inside⟩
  · exact Or.inl zero
  have one : parent h%576=82 := (Row314ResidualBuyerRank.live_facts
    (show Live (parent h) from ⟨h,rfl,src⟩)).1
  have phase : old (parent h)%576=82 ∨ old (parent h)%576=64 := by
    rcases Row314SourcePrices.source_shape src with a|b
    · exact Or.inl (by rw [a,one])
    · right
      rw [b,Nat.mul_mod,show Row314CostedPointed.K%576=1 by decide +kernel,one_mul,
        Nat.mod_mod,Nat.mul_mod,one]
      decide +kernel
  omega

#print axioms source_iff
#print axioms odd_iff
#print axioms path_iff
#print axioms zero_iff
#print axioms pair_iff
#print axioms external_gap
#print axioms odd_unique
#print axioms spectrum
#print axioms residues
end CollatzConjecture.Row314RankSpectrum
