import Collatz.Community.Ledger.TowerDescentDynamics
import Collatz.Community.Ledger.IteratedRankedTowerQueries

/-!
# Paying a tower descent from the original rank intervals

The three canonical arms visit positive states at most 27z. Their
invariant labels therefore agree at either original rank as soon as
that rank buys the interval through 27z. No terminal relay word accepts
the starting crest, and the earlier direct chart misses its residue.
-/
namespace CollatzConjecture.TowerDescentRank

open TowerDescentDynamics (Trail crest clock)
open PhysicalBinaryWindow (Edge)
open PhysicalBinaryRank (Tower EarlierSparse threeDen threeCap threeCovered)
open SameCofactorTowerGap (Gap)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open AdjacentTowerPayments (OddWindow Funded UpperUnpaid)
open IteratedRankedTowerQueries (PaidPrice)
open private exponents from Collatz.Community.Ledger.RelayTowerWords

abbrev sparseWallet (B n : ℕ) : Prop := 196609*n≤B
abbrev threeWallet (B n : ℕ) : Prop := 1024*n<B

/-- Numerical payment of the two distinct endpoint crests on a
certified descent at its named binary price. -/
def Price (pay : ℕ→Prop) (u : ℕ) : Prop :=
  ∃ k w y z : ℕ, u=2^(4*k)*w ∧ Trail k w y z ∧ pay (27*z)

private theorem odd_factor {g w : ℕ} (h : (3^g*w)%2=1) : w%2=1 := by
  rw [Nat.mul_mod,show 3^g%2=1 by simp [Nat.pow_mod]] at h
  simpa using h

private theorem odd_cofactor {k w y z : ℕ} (h : Trail k w y z) : w%2=1 := by
  exact (TowerDescentPlacement.Witness.cofactor h).2

private theorem representation {k w y z s v : ℕ} (h : Trail k w y z)
    (price : 2^(4*k)*w=2^s*v) (odd : v%2=1) : s=4*k ∧ v=w := by
  have grade := exponents (odd_cofactor h) odd price
  subst s
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left (by positivity) price).symm⟩

/-- The exclusion is at the binary price, across all possible grade
and cofactor representations of the old charts. -/
theorem outside_previous {k w y z : ℕ} (h : Trail k w y z) : ¬PaidPrice (2^(4*k)*w) := by
  rintro (old|⟨xs,s,v,price,_,hit⟩)
  · obtain ⟨s,v,n,price,address⟩ := old
    obtain ⟨q,cert⟩ := TowerClockChart.of_residue address
    obtain ⟨grade,cofactor⟩ := representation h price (Nat.odd_iff.mp cert.odd)
    subst s
    subst v
    have div : 16 ∣ 81*crest k w+58283 := cert.equation ▸
      (show (2:ℕ)^4 ∣ 2^(19+n) from pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
    have phase : crest k w ≡ 13 [MOD 16] := h.phase
    have rem := ((phase.mul_left 81).add_right 58283)
    exact (by decide : ¬(0 ≡ 81*13+58283 [MOD 16]))
      ((Nat.modEq_zero_iff_dvd.mpr div).symm.trans rem)
  · have odd := odd_factor (RelayTowerWords.odd_source hit)
    obtain ⟨grade,cofactor⟩ := representation h price odd
    subst s
    subst v
    exact h.dead xs hit

/-- Each canonical starting label agrees with P 1. This pays the
adjacent and gap-two comparisons and the underlying physical edge. -/
structure Payment (P : ℕ→Prop) (k w : ℕ) : Prop where
  arms : ∀ K∈({1,3,9} : Finset ℕ), P (K*crest k w-1) ↔ P 1
  edge : Edge P (2^(4*k)*w)
  adjacent : Tower P (4*k) w
  gap : Gap P (4*k+2) 2 w

theorem of_interval {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {k w y z : ℕ}
    (h : Trail k w y z) (bank : ∀ n, 0<n → n≤27*z → (P n ↔ P 1)) : Payment P k w := by
  have arms (K : ℕ) (mem : K∈({1,3,9} : Finset ℕ)) : P (K*crest k w-1) ↔ P 1 := by
    obtain ⟨n,pos,cost,move⟩ := h.endpoints K mem
    have transport := OneFamilyChainEndToEnd.label_iterate inv (clock k) (K*crest k w-1)
    rw [move] at transport
    exact transport.trans (bank n pos cost)
  have low : P (crest k w-1) ↔ P 1 := by simpa only [one_mul] using arms 1 (by decide)
  have adj : Tower P (4*k) w := by
    change P (crest k w-1) ↔ P (3^(4*k+3)*w-1)
    rw [show 3^(4*k+3)*w=3*crest k w by unfold crest;ring]
    exact low.trans (arms 3 (by decide)).symm
  have gap : Gap P (4*k+2) 2 w := by
    change P (crest k w-1) ↔ P (3^((4*k+2)+2)*w-1)
    rw [show 3^((4*k+2)+2)*w=9*crest k w by unfold crest;ring]
    exact low.trans (arms 9 (by decide)).symm
  have wp : 0<w := by have ow := odd_cofactor h;omega
  exact ⟨arms,(PhysicalBinaryRank.edge_iff_tower inv wp rfl).mpr adj,adj,gap⟩

theorem sparse {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B k w y z : ℕ}
    (h : Trail k w y z) (site : S B) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (fee : sparseWallet B (27*z)) : Payment P k w :=
  of_interval inv h (fun _ pos le => OneFamilyStepBridge.labels_of_sparse_below inv site below pos
    ((Nat.mul_le_mul_left 196609 le).trans fee))

theorem three {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B k w y z : ℕ}
    (h : Trail k w y z) (bottom : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B)
    (fee : threeWallet B (27*z)) : Payment P k w := by
  have rank := ThreeOriginalPrices.rank_bottom B bottom
  exact of_interval inv h (fun _ pos le => NativeBottom1024.native_interval inv below pos
    (by rw [rank]; exact (Nat.mul_le_mul_left 1024 le).trans_lt fee))

/-- The placement estimate at u pays both ranked wallets at the same B. -/
theorem physical {B k w y z : ℕ} (h : Trail k w y z)
    (price : 4*(2^(4*k)*w)≤B) :
    Price (sparseWallet B) (2^(4*k)*w) ∧ Price (threeWallet B) (2^(4*k)*w) ∧
      ¬PaidPrice (2^(4*k)*w) := by
  have terminal := h.terminal
  have cash := TowerDescentPlacement.Witness.price h
  exact ⟨⟨k,w,y,z,rfl,h,by change 196609*(27*z)≤B;omega⟩,
    ⟨k,w,y,z,rfl,h,by change 1024*(27*z)<B;omega⟩,outside_previous h⟩

/-- The old synchronized donor and both upper odd-exit tests remain
unpaid, despite the payment through the two visited endpoints. -/
theorem previous_gates {B k w y z : ℕ} (h : Trail k w y z) (unit : w%3=1)
    (above : B<8*(2^(4*k)*w)) (below : 4*(2^(4*k)*w)≤B) :
    (3^(4*k)*w)%4=1 ∧ (¬2^(4*(4*k)+13) ∣ 3^(4*k+4)*w-1) ∧
    (∀ pay : ℕ→Prop, ¬Funded pay (4*k) w) ∧
    UpperUnpaid (sparseWallet B) (4*k) w ∧ UpperUnpaid (threeWallet B) (4*k) w := by
  have ph := h.phase
  have initial : (3^(4*k+2)*w)%8=5 := by change crest k w%8=5;omega
  have loc : TowerClockPlacement.Placed B (4*k) 0 w w := ⟨Nat.ModEq.refl _,unit,above,below⟩
  obtain ⟨r,odd,mass,gt,rate,cap,cost⟩ := TowerClockUnpaid.upper_exit loc initial
  have upper {pay : ℕ→Prop} (off : ¬pay r) : UpperUnpaid pay (4*k) w :=
    fun _ => ⟨2,r,le_rfl,odd,mass,rate,off,cap,cost⟩
  refine ⟨TowerClockUnpaid.near initial,TowerClockUnpaid.misses_wall initial,?_,
    upper (by change ¬196609*r≤B;omega),upper (by change ¬1024*r<B;omega)⟩
  intro pay
  rintro ⟨q,t,receipt,_,_⟩
  exact TowerClockUnpaid.no_receipt initial q t receipt.2.2

/-- The physical cofactor, both original payments, and the independent
clock exclusion through the paid endpoints. -/
structure Seat (B k w : ℕ) : Prop where
  location : TowerDescentPlacement.Located B k w
  outside : ¬PaidPrice (2^(4*k)*w)
  named : Price (sparseWallet B) (2^(4*k)*w) ∧ Price (threeWallet B) (2^(4*k)*w)
  no_meeting : ∀ K, K=3 ∨ K=9 → ∀ i≤clock k, ∀ j≤clock k,
    shortcutStep^[i] (crest k w-1)≠shortcutStep^[j] (K*crest k w-1)
  early : ∀ K, 0<K → ∀ i≤2*k, B<shortcutStep^[i] (K*crest k w-1)
  affordable : ∀ K∈({1,3,9} : Finset ℕ), ∃ n, 0<n ∧
    sparseWallet B n ∧ threeWallet B n ∧ shortcutStep^[clock k] (K*crest k w-1)=n
  labels : ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    (S B → TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B → Payment P k w) ∧
    (TriplingNineStackedThree.Bottom B →
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P B → Payment P k w)

theorem seat {B k w : ℕ} (room : 2^(11*k+110)≤B) (loc : TowerDescentPlacement.Located B k w) :
    Seat B k w := by
  obtain ⟨y,z,h⟩ := loc.witness
  have trail : Trail k w y z := h
  have cash := TowerDescentPlacement.Witness.price h
  have cap := loc.below
  have final := h.terminal
  have fs : sparseWallet B (27*z) := by unfold sparseWallet;omega
  have ft : threeWallet B (27*z) := by unfold threeWallet;omega
  obtain ⟨ps,pt,off⟩ := physical trail cap
  refine ⟨loc,off,⟨ps,pt⟩,?_,?_,?_,?_⟩
  · intro K mem i hi j hj
    exact TowerDescentDynamics.Trail.no_meeting trail room loc.above K mem hi hj
  · intro K kp i hi
    exact TowerDescentDynamics.early_floor loc.above K kp hi
  · intro K mem
    obtain ⟨n,pos,le,move⟩ := trail.endpoints K mem
    exact ⟨n,pos,(Nat.mul_le_mul_left 196609 le).trans fs,
      (Nat.mul_le_mul_left 1024 le).trans_lt ft,move⟩
  · intro P inv
    exact ⟨fun site below => sparse inv trail site below fs,
      fun bot below => three inv trail bot below ft⟩

theorem many (B k : ℕ) (room : 2^(11*k+110)≤B) :
    ∃ s : Finset ℕ, s.card=2^k ∧ ∀ w∈s, Seat B k w := by
  obtain ⟨s,count,all⟩ := TowerDescentPlacement.place B k room
  exact ⟨s,count,fun w hw => seat room (all w hw)⟩

theorem moving (B : ℕ) (large : 2^121≤B) :
    let k := TowerDescentPlacement.grade B
    1≤k ∧ ∃ s : Finset ℕ, s.card=2^k ∧ ∀ w∈s, Seat B k w := by
  obtain ⟨grade,s,count,all⟩ := TowerDescentPlacement.diagonal B large
  have nz : B≠0 := (lt_of_lt_of_le (by positivity : 0<(2:ℕ)^121) large).ne'
  have log := (Nat.le_log2 nz).mpr large
  have room : 2^(11*TowerDescentPlacement.grade B+110)≤B :=
    (Nat.le_log2 nz).mp (by unfold TowerDescentPlacement.grade;omega)
  exact ⟨grade,s,count,fun w hw => seat room (all w hw)⟩

private theorem remove {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (d cap : ℕ) (covered pay : ℕ→Prop) (paid : ∀ u, Price pay u → Edge P u) :
    OddWindow P d cap covered pay ↔ OddWindow P d cap (fun u => covered u ∨ Price pay u) pay := by
  constructor
  · intro all s w odd unit near wall fee off earlier fresh upper
    exact all s w odd unit near wall fee (fun h => off (Or.inl h)) earlier fresh upper
  · intro all s w odd unit near wall fee off earlier fresh upper
    by_cases seen : Price pay (2^s*w)
    · have wp : 0<w := by obtain ⟨a,eq⟩ := odd;omega
      exact (PhysicalBinaryRank.edge_iff_tower inv wp rfl).mp (paid _ seen)
    · exact all s w odd unit near wall fee (fun h => h.elim off seen) earlier fresh upper

def SparseRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
    OddWindow P 2 B (fun u => ((196609*(8*u-1)≤B ∨ EarlierSparse B u) ∨ PaidPrice u) ∨
      Price (sparseWallet B) u) (sparseWallet B)

def ThreeRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    OddWindow P (threeDen B) (threeCap B) (fun u => (threeCovered B u ∨ PaidPrice u) ∨
      Price (threeWallet B) u) (threeWallet B)

/-- Either original rank can omit the previous direct prices and all
new tower descents affordable from its own numerical interval. -/
theorem original_ranks :
    ((∀ n, 0<n → ReachesOne n) ↔ SparseRemaining) ∧
    ((∀ n, 0<n → ReachesOne n) ↔ ThreeRemaining) := by
  have banks {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
      (site : S B) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
      ∀ u, Price (sparseWallet B) u → Edge P u := by
    rintro _ ⟨k,w,y,z,rfl,h,fee⟩
    exact (sparse inv h site below fee).edge
  have bankt {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
      (bot : TriplingNineStackedThree.Bottom B) (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) :
      ∀ u, Price (threeWallet B) u → Edge P u := by
    rintro _ ⟨k,w,y,z,rfl,h,fee⟩
    exact (three inv h bot below fee).edge
  constructor
  · apply IteratedRankedTowerQueries.original_ranks.1.trans
    constructor
    · intro all P inv B pos site residual below
      exact (remove inv _ _ _ _ (banks inv site below)).mp (all P inv B pos site residual below)
    · intro all P inv B pos site residual below
      exact (remove inv _ _ _ _ (banks inv site below)).mpr (all P inv B pos site residual below)
  · apply IteratedRankedTowerQueries.original_ranks.2.trans
    constructor
    · intro all P inv B bottom below
      exact (remove inv _ _ _ _ (bankt inv bottom below)).mp (all P inv B bottom below)
    · intro all P inv B bottom below
      exact (remove inv _ _ _ _ (bankt inv bottom below)).mpr (all P inv B bottom below)

#print axioms outside_previous
#print axioms of_interval
#print axioms physical
#print axioms moving
#print axioms original_ranks

end CollatzConjecture.TowerDescentRank
