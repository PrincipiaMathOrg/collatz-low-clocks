import Collatz.Community.Ledger.IteratedTowerMeetings
import Collatz.Community.Ledger.RankedTowerClockMeetings

/-!
# Finite relay words in the two original ranked tower tests

An ordinary meeting pays a binary price for every invariant label. The
old direct chart and all nonempty accepted relay words give disjoint
price classes. Both original ranked tests can omit their union.

At a fixed large parent, each word fitting the clock budget occurs at
many distinct prices in the original sparse and native Three windows.
Different words have disjoint prices even if their elapsed clocks agree.
-/
namespace CollatzConjecture.IteratedRankedTowerQueries

open RelayTowerWords (Hop Accept elapsed)
open PhysicalBinaryRank (Tower EarlierSparse threeDen threeCap threeCovered)
open SameCofactorTowerGap (Gap)
open PhysicalBinaryWindow (Edge)
open RankedTowerClockMeetings (ChartPrice labels_of_both)
open AdjacentTowerPayments (OddWindow)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open private exponents from Collatz.Community.Ledger.RelayTowerWords

/-- The physical binary price of an accepted nonempty word, with the
original grade and cofactor retained in the representation. -/
def WordPrice (xs : List Hop) (u : ℕ) : Prop :=
  ∃ s w : ℕ, u=2^s*w ∧ xs≠[] ∧ Accept xs (3^(s+2)*w)

def RelayPrice (u : ℕ) : Prop := ∃ xs, WordPrice xs u
def PaidPrice (u : ℕ) : Prop := ChartPrice u ∨ RelayPrice u

private theorem odd_cofactor {xs : List Hop} {s w : ℕ} (hit : Accept xs (3^(s+2)*w)) :
    w%2=1 := by
  have h := RelayTowerWords.odd_source hit
  rw [Nat.mul_mod,show 3^(s+2)%2=1 by simp [Nat.pow_mod]] at h
  simpa using h

private theorem same_factor {s t w v : ℕ} (ow : w%2=1) (ov : v%2=1)
    (eqn : 2^s*w=2^t*v) : s=t ∧ w=v := by
  obtain rfl := exponents ow ov eqn
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) eqn⟩

theorem word_unique {xs ys : List Hop} {u : ℕ} (x : WordPrice xs u) (y : WordPrice ys u) :
    xs=ys := by
  obtain ⟨s,w,left,_,hx⟩ := x
  obtain ⟨t,v,right,_,hy⟩ := y
  obtain ⟨rfl,rfl⟩ := same_factor (odd_cofactor hx) (odd_cofactor hy) (left.symm.trans right)
  exact RelayTowerWords.unique hx hy

/-- A six-step entrance has the other crest modulo eight. For a
seven-step entrance the two chart equations disagree modulo sixteen. -/
theorem disjoint_prices {u : ℕ} (relay : RelayPrice u) : ¬ChartPrice u := by
  rintro ⟨s,w,n,old,dyadic⟩
  obtain ⟨z,cert⟩ := TowerClockChart.of_residue dyadic
  obtain ⟨xs,t,v,new,nonempty,hit⟩ := relay
  obtain ⟨rfl,rfl⟩ := same_factor (Nat.odd_iff.mp cert.odd) (odd_cofactor hit) (old.symm.trans new)
  obtain ⟨⟨hd,run⟩,tail,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  cases hd with
  | six =>
    have h := RelayTowerWords.head_residue hit
    change (3^(s+2)*w)%8=1 at h
    have old := cert.crest
    omega
  | seven =>
    let c := 3^(s+2)*w
    obtain ⟨q,_,eqn,_⟩ := hit
    change 9*c+43=2^(run+7)*q at eqn
    have left : 16 ∣ 81*c+58283 := cert.equation ▸
      (show (2:ℕ)^4 ∣ 2^(19+n) from pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
    have right : 16 ∣ 9*c+43 := eqn ▸
      (show (2:ℕ)^4 ∣ 2^(run+7) from pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
    obtain ⟨a,ea⟩ := left
    obtain ⟨b,eb⟩ := right
    omega

theorem labels {xs : List Hop} {s w : ℕ} (nonempty : xs≠[])
    (hit : Accept xs (3^(s+2)*w)) (P : ℕ→Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Edge P (2^s*w) ∧ Tower P s w ∧ Gap P (s+2) 2 w := by
  obtain ⟨z,meet⟩ := IteratedTowerMeetings.direct nonempty hit
  have both := labels_of_both meet P inv
  have wp : 0<w := by have h := odd_cofactor hit;omega
  exact ⟨(PhysicalBinaryRank.edge_iff_tower inv wp rfl).mpr both.1,both⟩

theorem edge_of_paid {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (paid : PaidPrice u) : Edge P u := by
  rcases paid with old|⟨xs,s,w,rfl,nonempty,hit⟩
  · exact RankedTowerClockMeetings.edge_of_chart inv old
  · exact (labels nonempty hit P inv).1

/-- The same removal works for any original price cap and donor wallet. -/
theorem odd_window {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (d cap : ℕ) (covered pay : ℕ→Prop) :
    OddWindow P d cap covered pay ↔
      OddWindow P d cap (fun u => covered u ∨ PaidPrice u) pay := by
  constructor
  · intro all s w odd unit phase wall fee off earlier fresh upper
    exact all s w odd unit phase wall fee (fun h => off (Or.inl h)) earlier fresh upper
  · intro all s w odd unit phase wall fee off earlier fresh upper
    by_cases paid : PaidPrice (2^s*w)
    · have wp : 0<w := by obtain ⟨a,eq⟩ := odd;omega
      exact (PhysicalBinaryRank.edge_iff_tower inv wp rfl).mp (edge_of_paid inv paid)
    · exact all s w odd unit phase wall fee (fun h => h.elim off paid) earlier fresh upper

def SparseRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
    OddWindow P 2 B (fun u => (196609*(8*u-1)≤B ∨ EarlierSparse B u) ∨ PaidPrice u)
      (fun n => 196609*n≤B)

def ThreeRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    OddWindow P (threeDen B) (threeCap B) (fun u => threeCovered B u ∨ PaidPrice u)
      (fun n => 1024*n<B)

theorem original_ranks :
    ((∀ n, 0<n → ReachesOne n) ↔ SparseRemaining) ∧
    ((∀ n, 0<n → ReachesOne n) ↔ ThreeRemaining) := by
  constructor
  · rw [AdjacentTowerPayments.collatz_iff_sparse_odd]
    constructor
    · intro all P inv B pos site residual below
      exact (odd_window inv _ _ _ _).mp (all P inv B pos site residual below)
    · intro all P inv B pos site residual below
      exact (odd_window inv _ _ _ _).mpr (all P inv B pos site residual below)
  · rw [AdjacentTowerPayments.collatz_iff_three_odd]
    constructor
    · intro all P inv B bottom below
      exact (odd_window inv _ _ _ _).mp (all P inv B bottom below)
    · intro all P inv B bottom below
      exact (odd_window inv _ _ _ _).mpr (all P inv B bottom below)

/-- The original price band and the accepted word, together with the
price and coverage tests of both ranks. The full clock and orbit-floor
certificates are fields of the underlying Window. -/
structure Priced (B k w : ℕ) (xs : List Hop) : Prop where
  window : IteratedTowerMeetings.Window B k w xs
  nonempty : xs≠[]
  hard : (3^k*w)%4=1
  sparse_price : 2*(2^k*w)≤B
  three_price : threeDen B*(2^k*w)≤threeCap B
  sparse_open : ¬(196609*(8*(2^k*w)-1)≤B ∨ EarlierSparse B (2^k*w))
  three_open : ¬threeCovered B (2^k*w)

theorem Priced.word_price {xs : List Hop} {B k w : ℕ} (h : Priced B k w xs) :
    WordPrice xs (2^k*w) := ⟨k,w,rfl,h.nonempty,h.window.accepted⟩

theorem Priced.labels {xs : List Hop} {B k w : ℕ} (h : Priced B k w xs) (P : ℕ→Prop)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : Edge P (2^k*w) ∧ Tower P k w ∧ Gap P (k+2) 2 w :=
  IteratedRankedTowerQueries.labels h.nonempty h.window.accepted P inv

theorem Priced.outside_chart {xs : List Hop} {B k w : ℕ} (h : Priced B k w xs) :
    ¬ChartPrice (2^k*w) := disjoint_prices ⟨xs,h.word_price⟩

/-- Every seven-first word also passes the old wall, synchronized
donor and upper odd-exit tests at both wallets. -/
theorem Priced.seven_unpaid {h : Hop} {xs : List Hop} {B k w : ℕ}
    (p : Priced B k w (h::xs)) (seven : h.head=.seven) :
    (¬2^(4*k+13) ∣ 3^(k+4)*w-1) ∧
    (∀ pay : ℕ→Prop, ¬AdjacentTowerPayments.Funded pay k w) ∧
    AdjacentTowerPayments.UpperUnpaid (fun n => 196609*n≤B) k w ∧
    AdjacentTowerPayments.UpperUnpaid (fun n => 1024*n<B) k w := by
  have phase := RelayTowerWords.head_residue p.window.accepted
  rw [seven] at phase
  have loc : TowerClockPlacement.Placed B k k w w :=
    ⟨Nat.ModEq.refl _,p.window.unit,p.window.above,p.window.below⟩
  obtain ⟨r,odd,mass,above,rate,cap,cost⟩ := TowerClockUnpaid.upper_exit loc phase
  have upper {pay : ℕ→Prop} (off : ¬pay r) : AdjacentTowerPayments.UpperUnpaid pay k w :=
    fun _ => ⟨2,r,le_rfl,odd,mass,rate,off,cap,cost⟩
  refine ⟨TowerClockUnpaid.misses_wall phase,?_,upper (by omega),upper (by omega)⟩
  intro pay
  rintro ⟨q,t,receipt,_,_⟩
  exact TowerClockUnpaid.no_receipt phase q t receipt.2.2

private theorem priced {xs : List Hop} {B k w : ℕ} (nonempty : xs≠[]) (grade : 1≤k)
    (win : IteratedTowerMeetings.Window B k w xs) : Priced B k w xs := by
  have lo := win.above
  have hi := win.below
  have native : threeDen B*(2^k*w)≤threeCap B := by
    by_cases a : B%144=91
    · simp [threeDen,threeCap,a]
      omega
    · by_cases b : B%288=244 <;> simp [threeDen,threeCap,a,b] <;> omega
  have hard : (3^k*w)%4=1 := by
    obtain ⟨h,hs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    have crest := RelayTowerWords.source_phase win.accepted
    rw [show 3^(k+2)*w=9*(3^k*w) by ring] at crest
    omega
  refine ⟨win,nonempty,hard,by omega,native,?_,?_⟩
  · rintro (cash|prior)
    · omega
    · exact TowerClockUnpaid.no_sparse_double grade prior.1
  · change ¬1024*(8*(2^k*w)-1)<B
    omega

/-- The first 2^k indices give distinct cofactors and distinct physical
binary prices, all in the same parent window. -/
def Family (B k : ℕ) (xs : List Hop) : Prop :=
  ∃ f : ℕ→ℕ, StrictMono f ∧ StrictMono (fun i => 2^k*f i) ∧ ∀ i<2^k, Priced B k (f i) xs

theorem many {xs : List Hop} {B k : ℕ} (nonempty : xs≠[]) (time : 2*(elapsed xs+2)≤k)
    (room : 2^(3*k+60)≤B) : Family B k xs := by
  obtain ⟨f,inc,all⟩ := IteratedTowerMeetings.many nonempty time room
  exact ⟨f,inc,fun _ _ ij => Nat.mul_lt_mul_of_pos_left (inc ij) (by positivity),
    fun i hi => priced nonempty (by omega) (all i hi)⟩

theorem moving {B : ℕ} (large : 60≤B.log2) : let k := (B.log2-60)/3
    ∀ xs : List Hop, xs≠[] → 2*(elapsed xs+2)≤k → Family B k xs := by
  dsimp only
  have nz : B≠0 := by rintro rfl;exact (by decide : ¬60≤(0:ℕ).log2) large
  intro xs nonempty time
  exact many nonempty time ((Nat.le_log2 nz).mp (by omega))

/-- The same genuine sparse residual parent realizes every admissible word. -/
theorem cofinal_sparse (bound grade : ℕ) : ∃ B>bound, S B ∧ Residual4 B ∧
    let k := (B.log2-60)/3
    grade≤k ∧ ∀ xs : List Hop, xs≠[] → 2*(elapsed xs+2)≤k → Family B k xs := by
  obtain ⟨B,gt,site,residual,prior,_⟩ :=
    RankedTowerClockMeetings.cofinal_sparse bound (max 1 grade)
  exact ⟨B,gt,site,residual,by omega,moving (by omega)⟩

#print axioms disjoint_prices
#print axioms original_ranks
#print axioms moving
#print axioms cofinal_sparse

end CollatzConjecture.IteratedRankedTowerQueries
