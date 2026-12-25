import Collatz.Community.Ledger.OneFamilyRecordPriceInterval
import Collatz.Community.Ledger.OneFamilySparseSecondRate

namespace CollatzConjecture.OneFamilyRecordPhysicalBand

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests S)
open OneFamilyChainEndToEnd (V)
open OneFamilySparseMaximumIssuers (R18717 R18808 C18717 C18808)
open OneFamilyRecordPriceInterval (RootedBelow RecordSource UnpricedSource)
open private sibling18717 sibling18808 price from
  Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

/-- The second-rate ceiling at the last source in the interval. -/
def Band (b L : ℕ) := 134217728 * (L-1) + 61963770 < 729*b

private theorem within {b L x : ℕ} (h : Band b L) (hx : x < L) :
    134217728*x + 61963770 < 729*b := by unfold Band at h; omega

private theorem sibling_paid {P : ℕ → Prop} {b : ℕ} (sb : S b)
    (below : TriplingAgreementBelowWith V P b) {c : RequestRay} (reg : c ∈ paperRequests)
    (t : ℕ) (guard : drops (source c t) (Nat.size (source c t)) (source c t) = false)
    (cheap : parent c t < b) : Q P (parent c t) := by
  obtain ⟨step, bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds c reg
  obtain ⟨pos, phase, _⟩ := bounds t
  have live : S (parent c t) := sparse_of_request reg step phase guard
  apply below _ pos (by omega)
  have rb : V b = b := rank_at_sparse sb
  have rc : V (parent c t) = parent c t := rank_at_sparse live
  rw [rb, rc]
  exact cheap

private theorem combine {P : ℕ → Prop} {x C D : ℕ}
    (low : P D ↔ P 1) (left : P C ↔ P x)
    (right : P (9*D-1) ↔ P (9*C-1)) (loan : Q P C) :
    Q P D ↔ (P x ↔ P 1) := by
  have upper := right.trans (loan.symm.trans left)
  exact ⟨fun h => (upper.symm.trans h.symm).trans low,
    fun hx => low.trans (hx.symm.trans upper.symm)⟩

/-- Original physical comparison at an independent Sparse budget b. -/
theorem at_record {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (sb : S b) (below : TriplingAgreementBelowWith V P b)
    {r : RequestRay} (recRow : r = R18717 ∨ r = R18808) (t : ℕ)
    (bound : 196609*(27*source r t+7) ≤ 32*b)
    (guard : drops (source r t) (Nat.size (source r t)) (source r t) = false) :
    Q P (parent r t) ↔ (P (source r t) ↔ P 1) := by
  rcases recRow with rfl | rfl
  · change 196609*(27*(113994523+107495424*t)+7) ≤ 32*b at bound
    have loan := sibling_paid sb below sibling18717 t guard
      (show parent C18717 t < b by dsimp [parent,C18717]; omega)
    have paid : P (96182879+90699264*t) ↔ P 1 :=
      price inv below (by omega) (by omega)
    apply combine (C := parent C18717 t)
    · exact (move inv ((row 22412235390346 21134460321792 24 324617219 306110016 t (by decide) (by decide +kernel)).trans (row 96182879 90699264 3 324617219 306110016 t (by decide) (by decide +kernel)).symm)).trans paid
    · exact move inv ((row 32830422922 30958682112 10 288548639 272097792 t (by decide) (by decide +kernel)).trans (row 113994523 107495424 5 288548639 272097792 t (by decide) (by decide +kernel)).symm)
    · change P (9*(22412235390346+21134460321792*t)-1) ↔ P (9*(32830422922+30958682112*t)-1)
      rw [show 9*(22412235390346+21134460321792*t)-1=201710118513113+190210142896128*t by omega,
        show 9*(32830422922+30958682112*t)-1=295473806297+278628139008*t by omega]
      exact move inv ((row 201710118513113 190210142896128 26 2191166228 2066242608 t (by decide) (by decide +kernel)).trans (row 295473806297 278628139008 15 2191166228 2066242608 t (by decide) (by decide +kernel)).symm)
    · exact loan
  · change 196609*(27*(1661904667+1289945088*t)+7) ≤ 32*b at bound
    have loan := sibling_paid sb below sibling18808 t guard
      (show parent C18808 t < b by dsimp [parent,C18808]; omega)
    have paid : P (1402232063+1088391168*t) ↔ P 1 :=
      price inv below (by omega) (by omega)
    apply combine (C := parent C18808 t)
    · exact (move inv ((row 326743752981898 253613523861504 24 4732533215 3673320192 t (by decide) (by decide +kernel)).trans (row 1402232063 1088391168 3 4732533215 3673320192 t (by decide) (by decide +kernel)).symm)).trans paid
    · exact move inv ((row 478628544394 371504185344 10 4206696191 3265173504 t (by decide) (by decide +kernel)).trans (row 1661904667 1289945088 5 4206696191 3265173504 t (by decide) (by decide +kernel)).symm)
    · change P (9*(326743752981898+253613523861504*t)-1) ↔ P (9*(478628544394+371504185344*t)-1)
      rw [show 9*(326743752981898+253613523861504*t)-1=2940693776837081+2282521714753536*t by omega,
        show 9*(478628544394+371504185344*t)-1=4307656899545+3343537668096*t by omega]
      exact move inv ((row 2940693776837081 2282521714753536 26 31944599201 24794911296 t (by decide) (by decide +kernel)).trans (row 4307656899545 3343537668096 15 31944599201 24794911296 t (by decide) (by decide +kernel)).symm)
    · exact loan

private theorem fee_in_band {b L x : ℕ} (band : Band b L) (hx : x < L) :
    196609*(27*x+7) ≤ 32*b := by
  have mid : 729*(166000*x+50000) ≤ 134217728*x+61963770 := by omega
  have less := lt_of_le_of_lt mid (within band hx)
  have small : 166000*x+50000 < b := Nat.lt_of_mul_lt_mul_left less
  have fee : 196609*(27*x+7) ≤ 32*(166000*x+50000) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right x (by decide)) (by decide)
  exact fee.trans (Nat.mul_le_mul_left 32 small.le)

private theorem classified {b L x : ℕ} (band : Band b L) (hx : x < L)
    (live : UnpricedSource b x) : RecordSource b x := by
  obtain ⟨r, reg, t, src, _, unpriced⟩ := live
  refine ⟨r,t,?_,src,unpriced⟩
  by_contra neither
  have h1 : r ≠ OneFamilySparseSecondRate.topA := fun h => neither (Or.inl h)
  have h2 : r ≠ OneFamilySparseSecondRate.topB := fun h => neither (Or.inr h)
  have cap := OneFamilySparseSecondRate.second_rate reg h1 h2 t
  rw [src] at cap
  have strict := within band hx
  omega

/-- All positive inputs below L are rooted iff the physical Q comparison holds
at each live, unpriced record in that interval, using only Below at b. -/
theorem rooted_iff_physical {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b L : ℕ} (sb : S b) (below : TriplingAgreementBelowWith V P b)
    (band : Band b L) :
    RootedBelow P L ↔
      ∀ r : RequestRay, (r = R18717 ∨ r = R18808) → ∀ t : ℕ,
        source r t < L → b ≤ parent r t →
        drops (source r t) (Nat.size (source r t)) (source r t) = false →
        Q P (parent r t) := by
  constructor
  · intro rooted r recRow t before _ live
    apply (at_record inv sb below recRow t (fee_in_band band before) live).mpr
    have pos : 0 < source r t := by
      rcases recRow with rfl | rfl <;> dsimp [source,R18717,R18808] <;> omega
    exact rooted _ pos before
  · intro purchases
    apply (OneFamilyRecordPriceInterval.rooted_iff inv sb below
      (fun _ _ hx h => classified band hx h)).mpr
    intro x _ hx recSrc live
    obtain ⟨r,t,recRow,rfl,large⟩ := recSrc
    exact (at_record inv sb below recRow t (fee_in_band band hx) live).mp
      (purchases r recRow t hx large live)

/-- At this concrete price the sole remaining record meets at clocks 84/84. -/
theorem example_rooted {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (liveBuyer : S 64681156030906) (below : TriplingAgreementBelowWith V P 64681156030906) :
    RootedBelow P 351313969 := by
  apply (rooted_iff_physical inv liveBuyer below (L := 351313969) (by unfold Band; decide)).mpr
  intro r recRow t hx unpriced _
  rcases recRow with rfl | rfl
  · change 113994523+107495424*t < 351313969 at hx
    change 64681156030906 ≤ 22412235390346+21134460321792*t at unpriced
    have ht : t = 2 := by omega
    subst t
    change P 64681156033930 ↔ P 582130404305369
    exact move inv ((row 64681156033930 0 84 167303 0 0 (by decide) (by decide +kernel)).trans
      (row 582130404305369 0 84 167303 0 0 (by decide) (by decide +kernel)).symm)
  · change 1661904667+1289945088*t < 351313969 at hx
    omega

#print axioms at_record
#print axioms rooted_iff_physical
#print axioms example_rooted

end CollatzConjecture.OneFamilyRecordPhysicalBand
