import Collatz.Community.Ledger.WalletBottomFork
import Collatz.Community.Ledger.Row314MoreOwnRowBooks
import Collatz.Community.Ledger.Row314NearEightyTwo
import Collatz.Community.Ledger.Row314DirectRank

/-!
Hart's binary class and preservation of the two WalletBottomFork lines.
The 20 calls need face price on only six of the eight Bottom classes modulo 576.
The buyers themselves can have any price at least face.
-/
namespace CollatzConjecture.Row314RelayHart
open TriplingNineStackedThree (Bottom)
open WalletFiveEqualRank (Q)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Chain Hop)
open WalletBottomFork (Paid Line Outside split_line residue OnFloor on_floor
  Joins labels fork EitherSide buyer root leftArm midArm rightArm crossA crossB
  cell16Route cell17aRoute cell17bRoute cell19Route cell20Route cell21Route cell22Route
  ray29Route)
set_option maxRecDepth 70000
set_option maxHeartbeats 30000000

variable {W : ℕ → ℕ} {P : ℕ → Prop} {b c : ℕ}

abbrev Fixed (c : ℕ) := Bottom c ∧ c%576≠82 ∧ c%576≠91

structure Prices (W : ℕ → ℕ) : Prop where
  floor : ∀ b, Bottom b → b ≤ W b
  face : ∀ c, Fixed c → W c = c

def Keep (f : Form) :=
  OnFloor f ∧ f.constant%576≠82 ∧ f.constant%576≠91 ∧ f.slope%576=0

instance (f : Form) : Decidable (Keep f) := by unfold Keep; infer_instance

theorem fixed_at {f : Form} (h : Keep f) (z : ℕ) : Fixed (value f z) := by
  refine ⟨on_floor h.1 z,?_⟩
  have r := h.2.1
  have s := h.2.2.1
  have t := h.2.2.2
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero t
  unfold value
  rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  exact ⟨r,s⟩

def Good (C : Chain) :=
  C.Valid ∧ C.Small ∧ OnFloor C.caller ∧
  (C.hops.all fun h => decide (Keep h.form))=true

instance (C : Chain) : Decidable (Good C) := by unfold Good; infer_instance

theorem path (price : Prices W) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (C : Chain) (ok : Good C) : Line W P C.caller.constant C.caller.slope := by
  intro z below
  refine Chain.pay_small inv ok.1 ok.2.1 z ?_ below
  intro h hm
  have on : Keep h.form := of_decide_eq_true (List.all_eq_true.mp ok.2.2.2 h hm)
  rw [price.face _ (fixed_at on z)]
  exact (Chain.small_values ok.2.1 z h hm).2.1.trans_le (price.floor _ (on_floor ok.2.2.1 z))

def Less (b f : Form) :=
  Keep f ∧ f.constant < b.constant ∧ f.slope ≤ b.slope
instance (b f : Form) : Decidable (Less b f) := by unfold Less; infer_instance

theorem link (price : Prices W) (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : Form} {z : ℕ} (bot : OnFloor b)
    (below : TriplingAgreementBelowWith W P (value b z))
    (f : Form) (j : ℕ) (x y : Form) (small : Less b f) (ok : Joins f j x y) :
    P (value x z) ↔ P (value y z) := by
  have hf := on_floor small.1.1 z
  have fee : W (value f z) < W (value b z) := by
    rw [price.face _ (fixed_at small.1 z)]
    apply lt_of_lt_of_le _ (price.floor _ (on_floor bot z))
    exact Nat.add_lt_add_of_lt_of_le small.2.1 (Nat.mul_le_mul_right z small.2.2)
  obtain ⟨lo,hi⟩ := labels inv ok z
  unfold Bottom at hf
  exact lo.symm.trans ((below _ (by omega) (by omega) fee).trans hi)

variable (price : Prices W) (inv : ∀ n, P n ↔ P (shortcutStep n))

include price inv in
theorem cell18 : Line W P 129265426 150994944 := by
  intro z below
  change TriplingAgreementBelowWith W P (value buyer z) at below
  change Q P (value buyer z)
  have base : Joins buyer 24 root midArm := by decide +kernel
  obtain ⟨lo,hi⟩ := labels inv base z
  have bb : OnFloor buyer := by decide
  have r := link price inv bb below ⟨109067698,127401984⟩ 19 root rightArm
    (by decide) (by decide +kernel)
  have l₁ := link price inv bb below ⟨64632340,75497472⟩ 23 crossA root
    (by decide) (by decide +kernel)
  have l₂ := link price inv bb below ⟨1136116,1327104⟩ 14 crossB crossA
    (by decide) (by decide +kernel)
  have l₃ := link price inv bb below ⟨1514827,1769472⟩ 16 crossB leftArm
    (by decide) (by decide +kernel)
  have l := l₁.symm.trans (l₂.symm.trans l₃)
  have f := fork inv (w := 27*value root z) (by unfold value root; dsimp; omega)
  unfold EitherSide at f
  rw [show 3*(27*value root z)-1=value midArm z by unfold value root midArm; dsimp; omega,
      show 27*value root z-1=value leftArm z by unfold value root leftArm; dsimp; omega,
      show 9*(27*value root z)-1=value rightArm z by unfold value root rightArm; dsimp; omega] at f
  refine lo.trans (Iff.trans ?_ hi.symm)
  rcases f with h|h
  · exact l.trans h.symm
  · exact r.trans h.symm

include price inv in
theorem high : Line W P 16019218 18874368 :=
  (split_line (a := 16019218) (b := 18874368)
    (split_line (a := 16019218) (b := 37748736)
    (split_line (a := 16019218) (b := 75497472)
    (path price inv cell17aRoute (by decide +kernel))
    (path price inv cell17bRoute (by decide +kernel)))
    (split_line (a := 53767954) (b := 75497472)
    (split_line (a := 53767954) (b := 150994944)
    (path price inv cell19Route (by decide +kernel))
    (split_line (a := 204762898) (b := 301989888)
    (path price inv cell20Route (by decide +kernel))
    (split_line (a := 506752786) (b := 603979776)
    (path price inv cell22Route (by decide +kernel))
    (path price inv cell21Route (by decide +kernel)))))
    (cell18 price inv)))
    (path price inv cell16Route (by decide +kernel)))

include price inv in
theorem reduced {x : ℕ} (outside : ¬ Outside x) : Paid W P x := by
  by_cases h : x%18874368=16019218
  · exact residue (high price inv) h
  exact residue (path price inv ray29Route (by decide +kernel))
    (Classical.byContradiction fun hn => outside ⟨h,hn⟩)

/-- The entire neighbourhood v₂(729u+104) ≥ 7, including the large positive shells. -/
abbrev H (b : ℕ) := b%73728=50770

theorem address (u : ℕ) : H (82+576*u) ↔ 128 ∣ 729*u+104 := by
  unfold H
  constructor
  · intro h
    exact ⟨502+729*(u/128),by omega⟩
  rintro ⟨j,h⟩
  have e : u+40=128*(105*j-598*u-85) := by omega
  omega

theorem misses (h : H b) : b%576=82 ∧ Outside b := by
  unfold H at h
  unfold Outside
  refine ⟨?_,?_,?_⟩ <;> omega

def gate : Chain :=
  ⟨⟨50770,73728⟩,13,
    [⟨⟨152308,221184⟩,false,13,13⟩,
     ⟨⟨685387,995328⟩,true,12,12⟩,
     ⟨⟨18505675,26873856⟩,false,12,12⟩,
     ⟨⟨25994251,37748736⟩,true,22,22⟩],13⟩

theorem valid : gate.Valid := by decide +kernel

theorem costs (z : ℕ) (g : Hop) (m : g∈gate.hops) :
    Fixed (value g.form z) ∧ value g.form z ≤ 512*value gate.caller z+11 := by
  simp only [gate,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;>
    simp only [Fixed,Bottom,value,gate] <;>
    refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> omega

include price inv in
theorem step (h : H b) (fee : 512*b+11 < W b) : Paid W P b := by
  obtain ⟨z,hz⟩ : ∃ z, b=value gate.caller z :=
    ⟨b/73728,by simp only [value,gate]; unfold H at h; omega⟩
  rw [hz] at fee ⊢
  intro below
  refine Chain.pay inv valid z ?_ below
  intro g m
  obtain ⟨f,l⟩ := costs z g m
  have r := f.1
  unfold Bottom at r
  rw [price.face _ f]
  exact ⟨by omega,by omega,l.trans_lt fee⟩

/- A broader fallback for callers for which no short chain has been chosen. -/
include price inv in
theorem allE (e : b%576=82) (fee : 2^34*b < W b) : Paid W P b := by
  intro below
  have buy : MenuGateCertificates.Buy P Row314MoreOwnRowBooks.EEven.menu b := by
    intro c _ _ on pos unit bound
    have row : c%288=244 := by
      obtain ⟨x,m,q,_⟩ := on
      change x∈([⟨576,244,576,245⟩,⟨1152,1108,1152,1109⟩,⟨2304,1684,2304,1685⟩,⟨2304,532,512,20⟩,⟨4608,532,1024,20⟩] : List MenuGateCertificates.Cls) at m
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl <;> simp only [] at q <;> omega
    apply below c pos unit
    rw [price.face c ⟨Or.inl row,by omega,by omega⟩]
    exact bound.trans_lt fee
  by_cases deep : (b/576)%524288=0
  · have shape : b=82+301989888*(b/301989888) := by omega
    rw [shape] at buy
    have q := Row314NearEightyTwo.Ball.pay inv (b/301989888) buy
    rw [←shape] at q
    exact q
  · have shape : b=82+576*(b/576) := by omega
    rw [shape] at buy
    have q := Row314MoreOwnRowBooks.E.pay inv (b/576) deep buy
    rw [←shape] at q
    exact q

#print axioms fixed_at
#print axioms path
#print axioms link
#print axioms cell18
#print axioms high
#print axioms reduced
#print axioms address
#print axioms misses
#print axioms valid
#print axioms costs
#print axioms step
#print axioms allE
end CollatzConjecture.Row314RelayHart

namespace CollatzConjecture.Row314RelayWallet
open TriplingNineStackedThree
open WalletFiveEqualRank (Q)
open WalletUnifiedResidual (Residual mark quote V program)
open WalletBottomFork (Paid Outside)
open Row314RelayHart (Fixed Prices)
open WalletScaledReceipts (book Ticket r0 r1 r2 G)
open private label from Collatz.Community.Ledger.WalletReciprocalReplacement
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

variable {F : ℕ → ℕ} {P : ℕ → Prop} {b c : ℕ}

theorem safe {r : Ticket} (m : r∈book) (t : ℕ) : Fixed (G r t) := by
  refine ⟨((WalletScaledReceipts.valid m).prices t).2.1,?_⟩
  simp only [book,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl <;> simp only [G,r0,r1,r2] <;> constructor <;> omega

theorem cheap (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    (low : TriplingAgreementBelowWith F P b) (f : Fixed c) (l : c<F b) : Q P c := by
  have r := f.1
  unfold Bottom at r
  exact low _ (by omega) (by omega) ((price.face _ f).trans_lt l)

theorem scale (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    (low : TriplingAgreementBelowWith F P b) {J : ℕ → ℕ}
    (m : WalletUniformScale.mark J c=true) (lt : c/128<F b) : Q P c := by
  rcases Bool.or_eq_true_iff.mp m with test|tick
  · exact WalletFifteenGap.sound i (Bool.and_eq_true_iff.mp test).2
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp tick
  have v := WalletScaledReceipts.valid mem
  obtain ⟨t,rfl⟩ := WalletScaledReceipts.hit v hit
  obtain ⟨_,_,le,_⟩ := v.prices t
  exact v.inner i t (cheap price i low (safe mem t) (by omega))

theorem native_fee (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    (low : TriplingAgreementBelowWith F P b) {J : ℕ → ℕ}
    (m : WalletNativeAffordable.cheap J c=true) (lt : c/8<F b) : Q P c := by
  rcases Bool.or_eq_true_iff.mp m with test|literal
  · exact WalletFifteenGap.sound i (Bool.and_eq_true_iff.mp test).2
  open WalletLiteralReciprocal in
    have hit : c%21151366139977552040659255296=327160 := of_decide_eq_true literal
    obtain ⟨t,rfl⟩ : ∃ t, c=a t := ⟨c/21151366139977552040659255296,by unfold a;omega⟩
    apply inner i t
    have f : Fixed (g t) := by
      refine ⟨.inr (.inl ?_),?_,?_⟩ <;> unfold g <;> omega
    exact cheap price i low f (by unfold a at lt;unfold g;omega)

/-- Even the union of both kinds of marks can be kept at its former quote. -/
def W (F J : ℕ → ℕ) (c : ℕ) := if mark J c then quote J c else F c

theorem bottom (F J : ℕ → ℕ) (bot : Bottom b) : W F J b=F b :=
  if_neg (fun h => (program J).outside b h bot)

theorem prices (price : Prices F) (J : ℕ → ℕ) : Prices (W F J) where
  floor := fun _ h => (price.floor _ h).trans_eq (bottom F J h).symm
  face := fun _ h => (bottom F J h.1).trans (price.face _ h)

theorem extend (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    (bot : Bottom b) (low : TriplingAgreementBelowWith F P b) (J : ℕ → ℕ) :
    TriplingAgreementBelowWith (W F J) P b := by
  intro c pos unit lt
  rw [bottom F J bot,W] at lt
  split at lt
  · rename_i hit
    unfold quote WalletQuoteUnion.quote at lt
    split at lt
    · rename_i scaled
      exact scale price i low scaled lt
    · rename_i no
      have aff : WalletNativeAffordable.cheap J c=true := by
        rcases Bool.or_eq_true_iff.mp hit with yes|yes
        · exact False.elim (no yes)
        exact yes
      exact native_fee price i low aff lt
  exact low c pos unit lt

theorem budget (price : Prices F) (floor : ∀ x, x ≤ F x)
    (i : ∀ n, P n ↔ P (shortcutStep n)) (bot : Bottom b) (J : ℕ → ℕ) :
    TriplingAgreementBelowWith (W F J) P b ↔ TriplingAgreementBelowWith F P b := by
  refine ⟨?_,fun low => extend price i bot low J⟩
  intro low c pc ac lt
  apply low c pc ac
  rw [bottom F J bot,W]
  split
  · have h := floor c
    unfold quote WalletQuoteUnion.quote WalletUniformScale.quote WalletNativeAffordable.quote
    split <;> omega
  exact lt

theorem scaled_buyer (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    (bot : Bottom b) (low : TriplingAgreementBelowWith F P b) {J : ℕ → ℕ}
    (ok : WalletUniformScale.accepts J b=true) : Q P b := by
  obtain ⟨hit,test⟩ := Bool.and_eq_true_iff.mp ok
  have fact := price.floor b bot
  have pos : 0<b := by unfold Bottom at bot;omega
  have pay := scale price i low hit (by omega)
  have l := label i 6 (64*b)
  have r := label i 6 (9*(64*b)-1)
  rw [WalletUniformScale.lower] at l
  rw [WalletUniformScale.upper _ pos] at r
  exact l.symm.trans (pay.trans (r.trans (WalletFifteenGap.sound i test).symm))

theorem ticket_buyer (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    (bot : Bottom b) (low : TriplingAgreementBelowWith F P b)
    (ok : WalletUniformScale.ticket b=true) : Q P b := by
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp ok
  have v := WalletScaledReceipts.valid mem
  obtain ⟨t,rfl⟩ := WalletScaledReceipts.owner v hit
  obtain ⟨_,_,le,lt⟩ := v.prices t
  have fact := price.floor _ bot
  exact v.outer i t (v.inner i t (cheap price i low (safe mem t) (by omega)))

theorem native_buyer (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    {u : ℕ} (low : TriplingAgreementBelowWith F P (WalletNativeAffordable.b u))
    {J : ℕ → ℕ} (ok : WalletNativeAffordable.accepts J u=true) :
    Q P (WalletNativeAffordable.b u) := by
  obtain ⟨hit,test⟩ := Bool.and_eq_true_iff.mp ok
  have bot : Bottom (WalletNativeAffordable.b u) :=
    .inr (.inr (by unfold WalletNativeAffordable.b WalletFifteenGap.B;omega))
  have fee := (WalletFifteenGap.affordable u).trans_le (price.floor _ bot)
  exact (WalletFifteenGap.agreement i u).mpr
    ((native_fee price i low hit fee).trans (WalletFifteenGap.sound i test).symm)

theorem literal_buyer (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (low : TriplingAgreementBelowWith F P (WalletLiteralReciprocal.b t)) :
    Q P (WalletLiteralReciprocal.b t) := by
  open WalletLiteralReciprocal in
    have bot : Bottom (WalletLiteralReciprocal.b t) :=
      .inr (.inr (by unfold WalletLiteralReciprocal.b;omega))
    have fact := price.floor _ bot
    have f : Fixed (g t) := by
      refine ⟨.inr (.inl ?_),?_,?_⟩ <;> unfold g <;> omega
    apply outer i t
    apply inner i t
    exact cheap price i low f ((show g t < WalletLiteralReciprocal.b t by unfold g WalletLiteralReciprocal.b;omega).trans_le fact)

theorem surviving (price : Prices F) (i : ∀ n, P n ↔ P (shortcutStep n))
    (bot : Bottom b) (low : TriplingAgreementBelowWith F P b) (no : ¬Q P b) :
    Outside b ∧ ∀ J, Residual J b := by
  constructor
  · exact Classical.byContradiction (fun o => no (Row314RelayHart.reduced price i o low))
  intro J
  refine ⟨by unfold Bottom at bot;omega,by unfold Bottom at bot;omega,bot,?_,?_,?_,?_⟩
  · cases e : WalletUniformScale.accepts J b
    · rfl
    exact False.elim (no (scaled_buyer price i bot low e))
  · cases e : WalletUniformScale.ticket b
    · rfl
    exact False.elim (no (ticket_buyer price i bot low e))
  · rintro u ok rfl
    exact no (native_buyer price i low ok)
  · rintro t rfl
    exact no (literal_buyer price i low)

theorem unit_price (bot : Bottom b) : rank b=b := by
  obtain ⟨fb,_,tb⟩ := bottom_data b bot
  simp [rank,fb,tb,weight]

structure Plan where
  factor : ℕ
  charge : ℕ → ℕ
  pos : 0<factor
  floor : ∀ b, Bottom b → b≤charge b
  fixed : ∀ c, Fixed c → charge c=c
  cap : ∀ b, Bottom b → charge b ≤ factor*b

def base (A : Plan) (b : ℕ) := if Bottom b then A.charge b else A.factor*rank b

theorem at_bottom (A : Plan) (bot : Bottom b) : base A b=A.charge b := if_pos bot

theorem base_prices (A : Plan) : Prices (base A) where
  floor := fun _ h => (A.floor _ h).trans_eq (at_bottom A h).symm
  face := fun _ h => (at_bottom A h.1).trans (A.fixed _ h)

theorem base_cap (A : Plan) (b : ℕ) : base A b ≤ A.factor*rank b := by
  by_cases h : Bottom b
  · rw [at_bottom A h,unit_price h]
    exact A.cap _ h
  exact le_of_eq (if_neg h)

theorem base_floor (A : Plan) (b : ℕ) : b≤base A b := by
  by_cases h : Bottom b
  · exact (base_prices A).floor _ h
  rw [base,if_neg h]
  apply le_trans _ (Nat.le_mul_of_pos_left _ A.pos)
  by_cases f : Free b
  · rw [rank,if_pos f]
    apply Nat.le_mul_of_pos_left
    unfold weight
    split <;> decide
  rw [rank,if_neg f]
  norm_num [weight]
  omega

def Need (b : ℕ) := Outside b ∧ ∀ J, Residual J b

theorem sparse : PairedWalk.Sparse Need := by
  have late : WalletDeadlinePairs.Diverges (fun k => k) := fun n => ⟨n,fun _ l => l⟩
  exact (WalletUnifiedResidual.sparse _ late).subset (fun _ h => h.2 _)

theorem criterion (A : Plan) (J : ℕ → ℕ) (i : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ ∀ b, Need b → Paid (W (base A) J) P b := by
  constructor
  · intro all b h _
    exact all b (h.2 J).1 (h.2 J).2.1
  intro solve n p u
  apply agreement_of_rank_change i (W:=base A) (M:=A.factor) A.pos
    (fun c _ _ => base_cap A c) (fun c _ _ off => if_neg off) ?_ p u
  intro b _ _ _ bot low
  by_contra no
  exact no (solve b (surviving (base_prices A) i bot low no)
    (extend (base_prices A) i bot low J))

theorem open_steps_iff (A : Plan) (J : ℕ → ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ b, Need b → Paid (W (base A) J) ReachesOne b := by
  constructor
  · intro done b h _
    have ok := collatz_of_open_steps done.1 done.2
    have pos := (h.2 J).1
    exact iff_of_true (ok _ pos) (ok (9*b-1) (by omega))
  intro solve
  have all := (criterion A J OneFamilyChainEndToEnd.reachesOne_shortcut_invariant).mpr solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact all (Row314CommonRank.parent h) (by unfold Row314CommonRank.parent;omega)
    (by unfold Row314CommonRank.parent;omega)

#print axioms safe
#print axioms cheap
#print axioms scale
#print axioms native_fee
#print axioms bottom
#print axioms prices
#print axioms extend
#print axioms budget
#print axioms scaled_buyer
#print axioms ticket_buyer
#print axioms native_buyer
#print axioms literal_buyer
#print axioms surviving
#print axioms unit_price
#print axioms at_bottom
#print axioms base_prices
#print axioms base_cap
#print axioms base_floor
#print axioms sparse
#print axioms criterion
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayWallet

/-!
On each selected E caller there is a finite paying path. The parameter S
may be all callers or just the sparse support of the unified residual.
-/
namespace CollatzConjecture.Row314RelaySelect
open Row314RelayHart (H Prices Fixed)
open Row314RelayWallet (W base Plan Need)
open TriplingNineStackedThree (Bottom)
open WalletBottomFork (Paid Outside)
open WalletUnifiedResidual (V Residual)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

variable {b c : ℕ} {S : ℕ → Prop} {wide : Bool} {P : ℕ → Prop}

def Chosen (wide : Bool) (S : ℕ → Prop) (b : ℕ) :=
  b%576=82 ∧ (H b ∨ wide=true) ∧ S b

def amount (c : ℕ) := if H c then 512*c+12 else 2^34*c+1

noncomputable def bill (wide : Bool) (S : ℕ → Prop) (c : ℕ) : ℕ := by
  classical
  exact if Chosen wide S c then amount c else c

noncomputable def plan (wide : Bool) (S : ℕ → Prop) : Plan where
  factor := if wide then 2^34+1 else 513
  charge := bill wide S
  pos := by split <;> decide
  floor := by
    intro x _
    unfold bill amount
    split_ifs <;> omega
  fixed := by
    intro x h
    exact if_neg (fun a : Chosen wide S x => h.2.1 a.1)
  cap := by
    intro x _
    by_cases hit : Chosen wide S x
    · have e := hit.1
      rw [bill,if_pos hit,amount]
      rcases hit.2.1 with h|w
      · rw [if_pos h]
        split <;> omega
      · rw [if_pos w]
        split <;> omega
    rw [bill,if_neg hit]
    split <;> omega

noncomputable def rank (wide : Bool) (S : ℕ → Prop) (J : ℕ → ℕ) :=
  W (base (plan wide S)) J

theorem prices (wide : Bool) (S : ℕ → Prop) (J : ℕ → ℕ) : Prices (rank wide S J) :=
  Row314RelayWallet.prices (Row314RelayWallet.base_prices (plan wide S)) J

theorem bottom (J : ℕ → ℕ) (h : Bottom b) : rank wide S J b=bill wide S b :=
  (Row314RelayWallet.bottom (base (plan wide S)) J h).trans (Row314RelayWallet.at_bottom (plan wide S) h)

theorem chosen (J : ℕ → ℕ) (a : Chosen wide S b) :
    rank wide S J b=amount b := by
  have r := a.1
  rw [bottom J (.inr (.inr (by omega))),bill,if_pos a]

theorem same (J : ℕ → ℕ) (h : Bottom b) (a : ¬ Chosen wide S b) :
    rank wide S J b=b := by
  rw [bottom J h,bill,if_neg a]

theorem debit (J : ℕ → ℕ) (h : Bottom b) (a : ¬Chosen wide S b)
    (k : Bottom c) :
    (V J c<V J b ∧ ¬rank wide S J c<rank wide S J b) ↔
      (Chosen wide S c ∧ c<b ∧ b≤amount c) := by
  rw [WalletBottomFork.face J c k,WalletBottomFork.face J b h,same J h a]
  by_cases t : Chosen wide S c
  · rw [chosen J t]
    simp only [t,true_and,not_lt]
  rw [same J k t]
  simp only [t,false_and]
  tauto

theorem paid (J : ℕ → ℕ) (i : ∀ n, P n ↔ P (shortcutStep n))
    (a : Chosen wide S b) : Paid (rank wide S J) P b := by
  have r := chosen J a
  unfold amount at r
  by_cases h : H b
  · rw [if_pos h] at r
    exact Row314RelayHart.step (prices wide S J) i h (by omega)
  rw [if_neg h] at r
  exact Row314RelayHart.allE (prices wide S J) i a.1 (by omega)

theorem criterion (wide : Bool) (S : ℕ → Prop) (J : ℕ → ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ b, Need b → ¬Chosen wide S b → Paid (rank wide S J) ReachesOne b := by
  rw [Row314RelayWallet.open_steps_iff (plan wide S) J]
  refine ⟨fun done x n _ => done x n,?_⟩
  intro solve x n
  by_cases h : Chosen wide S x
  · exact paid J reachesOne_shortcut_invariant h
  exact solve x n h

theorem hart_iff (J : ℕ → ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ b, Residual J b → Outside b → ¬H b →
        Paid (rank false (fun _ => True) J) ReachesOne b := by
  constructor
  · intro done x h _ _ _
    have ok := collatz_of_open_steps done.1 done.2
    have p := h.1
    exact iff_of_true (ok _ p) (ok (9*x-1) (by omega))
  intro solve
  apply (criterion false (fun _ => True) J).mpr
  intro x n k
  exact solve _ (n.2 J) n.1 (fun h => k ⟨(Row314RelayHart.misses h).1,.inl h,trivial⟩)

/-- Delay only a sparse subset of E, yet remove the entire E obligation. -/
theorem allE_iff (J : ℕ → ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ b, Need b → b%576≠82 → Paid (rank true Need J) ReachesOne b := by
  rw [criterion true Need J]
  exact ⟨fun done x n e => done x n (fun h => e h.1),
    fun solve x n k => solve x n (fun e => k ⟨e,.inr rfl,n⟩)⟩

theorem sparse (wide : Bool) : PairedWalk.Sparse (Chosen wide Need) :=
  Row314RelayWallet.sparse.subset (fun _ h => h.2.2)

#print axioms prices
#print axioms bottom
#print axioms chosen
#print axioms same
#print axioms debit
#print axioms paid
#print axioms criterion
#print axioms hart_iff
#print axioms allE_iff
#print axioms sparse
end CollatzConjecture.Row314RelaySelect
