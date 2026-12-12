import Collatz.Community.Ledger.CrossedKept2533
import Collatz.Community.Ledger.Edge2629
import Collatz.Community.Ledger.MiddlePartners2633
import Collatz.Community.Ledger.Row314MiddleCell29Partner
import Collatz.Community.Ledger.Row314MiddleCrossedFrontier

/-! The three whole crossed cells 26, 29 and 33 at the original Middle rank.
The only Kept residue in each cell is non-Floor and has a strictly cheaper
Shield partner. The high-price rule covers every other parameter. -/

namespace CollatzConjecture.Floor2629
open Original54Crossed (B)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors lowDonors_subset)
open ThreeHeightSixGateCertificates (Form)
open RebookedCrossedCuts (separated excludes)

set_option maxHeartbeats 0
set_option maxRecDepth 30000

/-- Two original callers and both possible sources of their 4775 images. -/
private inductive Ray : ℕ → Prop where
  | first (q : ℕ) : Ray (3787610604850 + 4947802324992*q)
  | second (q : ℕ) : Ray (4672295750962 + 19791209299968*q)
  | image26 (k : ℕ) : Ray (393256048852018 + 633318697598976*k)
  | image29 (k : ℕ) : Ray (585100096240690 + 2533274790395904*k)

private def test (f : Form) := decide (
  separated 3787610604850 4947802324992 f.constant f.slope ∧
  separated 4672295750962 19791209299968 f.constant f.slope ∧
  separated 393256048852018 633318697598976 f.constant f.slope ∧
  separated 585100096240690 2533274790395904 f.constant f.slope)

private theorem miss {f : Form} (ok : test f = true) {b : ℕ} (mem : Ray b) :
    b % f.slope ≠ f.constant % f.slope := by
  obtain ⟨x,y,z,w⟩ := of_decide_eq_true ok
  cases mem with
  | first q => exact excludes x q
  | second q => exact excludes y q
  | image26 k => exact excludes z k
  | image29 k => exact excludes w k

private theorem cheapTest {gs} (known : Row314JointCheap.Known gs) :
    gs.all (fun g => test g.form) = true := by
  cases known <;> decide +kernel

private theorem interiorTest {rs} (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => test r.gate.form) = true := by
  cases path <;> decide +kernel

private theorem offLow {b : ℕ} (mem : Ray b) : ¬ LowDonors b := by
  intro low
  rcases lowDonors_subset low with ⟨gs,known,g,hg,hit⟩ | ⟨rs,path,r,hr,hit⟩
  · exact miss (List.all_eq_true.mp (cheapTest known) g hg) mem hit
  · exact miss (List.all_eq_true.mp (interiorTest path) r hr) mem hit

theorem floor26 (q : ℕ) : ¬ Floor LowDonors (B 26 q) := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact offLow (.first q) low
  · change 3787610604850 + 4947802324992*q = 82+288*(127+288*t) at eq
    omega
  · change 3787610604850 + 4947802324992*q = 82+288*(1007+1728*t) at eq
    have image : 82+288*(4775+8192*t) = 393256048852018 + 633318697598976*(q/27) := by
      omega
    change LowDonors (82+288*(4775+8192*t)) at low
    rw [image] at low
    exact offLow (.image26 (q/27)) low

theorem floor29 (q : ℕ) : ¬ Floor LowDonors (B 29 q) := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact offLow (.second q) low
  · change 4672295750962 + 19791209299968*q = 82+288*(127+288*t) at eq
    omega
  · change 4672295750962 + 19791209299968*q = 82+288*(1007+1728*t) at eq
    have image : 82+288*(4775+8192*t) = 585100096240690 + 2533274790395904*(q/27) := by
      omega
    change LowDonors (82+288*(4775+8192*t)) at low
    rw [image] at low
    exact offLow (.image29 (q/27)) low

end CollatzConjecture.Floor2629

namespace CollatzConjecture.Image2629
open Original54Crossed (B)
open Row314FootRank (Foot CompanionBook)
open ThreeHeightSixGateCertificates (Form)
open RebookedCrossedCuts (separated excludes)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open private residue from Collatz.Community.Ledger.CrossedKept2533

private def checkGate (g : Form) := decide (
  (separated 393256048852018 633318697598976 g.constant g.slope ∧
   separated 585100096240690 2533274790395904 g.constant g.slope) ∨
    (g.constant=45981473842 ∧ g.slope=29386561536))

private theorem table {gs} (h : CompanionBook gs) :
    gs.all (fun g => checkGate g.form) = true := by
  cases h <;> decide +kernel

theorem image26 (q : ℕ) (off : q%43046721 ≠ 11772124) :
    ¬Row314StratifiedPrice.Image Foot (B 26 q) := by
  rintro ⟨t,eq,h⟩
  apply off
  change 3787610604850+4947802324992*q = 82+288*(1007+1728*t) at eq
  change Foot (82+288*(4775+8192*t)) at h
  have congr : (3787610604850+4947802324992*q)%497664 = 290098%497664 := by
    rw [eq,show 82+288*(1007+1728*t)=290098+497664*t by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have qr : q%27=16 := residue congr (by decide +kernel)
  let u := q/27
  have qeq : q=16+27*u := by dsimp [u]; omega
  have teq : 82+288*(4775+8192*t)=393256048852018+633318697598976*u := by
    rw [qeq] at eq
    omega
  rw [teq] at h
  obtain ⟨gs,book,g,mem,hit⟩ := h
  have facts := of_decide_eq_true (List.all_eq_true.mp (table book) g mem)
  rcases facts with sep | ⟨hc,hs⟩
  · exact False.elim (excludes sep.1 u hit)
  · rw [hc,hs] at hit
    have ur : u%1594323=436004 := residue hit (by decide +kernel)
    have rep : q=11772124+43046721*(u/1594323) := by omega
    rw [rep,Nat.add_mul_mod_self_left]

theorem image29 (q : ℕ) (off : q%43046721 ≠ 34821528) :
    ¬Row314StratifiedPrice.Image Foot (B 29 q) := by
  rintro ⟨t,eq,h⟩
  apply off
  change 4672295750962+19791209299968*q = 82+288*(1007+1728*t) at eq
  change Foot (82+288*(4775+8192*t)) at h
  have congr : (4672295750962+19791209299968*q)%497664 = 290098%497664 := by
    rw [eq,show 82+288*(1007+1728*t)=290098+497664*t by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have qr : q%27=6 := residue congr (by decide +kernel)
  let u := q/27
  have qeq : q=6+27*u := by dsimp [u]; omega
  have teq : 82+288*(4775+8192*t)=585100096240690+2533274790395904*u := by
    rw [qeq] at eq
    omega
  rw [teq] at h
  obtain ⟨gs,book,g,mem,hit⟩ := h
  have facts := of_decide_eq_true (List.all_eq_true.mp (table book) g mem)
  rcases facts with sep | ⟨hc,hs⟩
  · exact False.elim (excludes sep.2 u hit)
  · rw [hc,hs] at hit
    have ur : u%1594323=1289686 := residue hit (by decide +kernel)
    have rep : q=34821528+43046721*(u/1594323) := by omega
    rw [rep,Nat.add_mul_mod_self_left]

theorem image26_hit (q : ℕ) (hit : q%43046721 = 11772124) :
    Row314StratifiedPrice.Image Foot (B 26 q) := by
  let v := q/43046721
  have shape : q=11772124+43046721*v := by dsimp [v]; omega
  refine ⟨117039099241465+427972821516288*v,?_,?_⟩
  · change 3787610604850+4947802324992*q =
      82+288*(1007+1728*(117039099241465+427972821516288*v))
    rw [shape]
    ring
  · refine ⟨_,CompanionBook.of19683_11115,⟨⟨45981473842,29386561536⟩,11,true⟩,?_,?_⟩
    · simp [Row314FootRank.b19683_11115]
    · change (82+288*(4775+8192*(117039099241465+427972821516288*v)))%29386561536 =
        45981473842%29386561536
      rw [show 82+288*(4775+8192*(117039099241465+427972821516288*v)) =
              45981473842+29386561536*(9396467780+34359738368*v) by ring]
      exact Nat.add_mul_mod_self_left _ _ _

theorem image29_hit (q : ℕ) (hit : q%43046721 = 34821528) :
    Row314StratifiedPrice.Image Foot (B 29 q) := by
  let v := q/43046721
  have shape : q=34821528+43046721*v := by dsimp [v]; omega
  refine ⟨1384790046025012+1711891286065152*v,?_,?_⟩
  · change 4672295750962+19791209299968*q =
      82+288*(1007+1728*(1384790046025012+1711891286065152*v))
    rw [shape]
    ring
  · refine ⟨_,CompanionBook.of19683_11115,⟨⟨45981473842,29386561536⟩,11,true⟩,?_,?_⟩
    · simp [Row314FootRank.b19683_11115]
    · change (82+288*(4775+8192*(1384790046025012+1711891286065152*v)))%29386561536 =
        45981473842%29386561536
      rw [show 82+288*(4775+8192*(1384790046025012+1711891286065152*v)) =
              45981473842+29386561536*(111177675972+137438953472*v) by ring]
      exact Nat.add_mul_mod_self_left _ _ _

end CollatzConjecture.Image2629

namespace CollatzConjecture.CrossedKept2629

open Original54Crossed (B)
open Row314MiddleFootprints (Kept Allowed SixDonor)
open Row314StratifiedPrice (Floor Image)
open Row314LocalizedFootprints (LowDonors)
open Row314FootRank (Foot)
open ThreeHeightSixGateCertificates (Form value)
open RebookedCrossedCuts (separated excludes)
open Row314TwoFamilyIndependentFootprints (protected_five_iff)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)

open private legacy_image image_kept isFive from Collatz.Community.Ledger.CrossedKept2533

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private inductive Caller : ℕ → Prop where
  | first (q : ℕ) : Caller (3787610604850 + 4947802324992*q)
  | second (q : ℕ) : Caller (4672295750962 + 19791209299968*q)

private def misses (f : Form) := decide (
  separated 3787610604850 4947802324992 f.constant f.slope ∧
  separated 4672295750962 19791209299968 f.constant f.slope)

private theorem test {rs} (reg : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => misses r.gate.form) = true := by
  cases reg <;> decide +kernel

private theorem avoids {a h q c s t : ℕ} (eq : a+h*q = c+s*t)
    (ok : separated a h c s) : False := by
  apply excludes ok q
  rw [eq, Nat.add_mul_mod_self_left]

private theorem noFive {b : ℕ} (mem : Caller b) : ¬Row314MiddleOwnOne.FiveDonor b := by
  rintro ⟨_,rs,used,r,hr,t,eq⟩
  obtain ⟨a,c⟩ := of_decide_eq_true (List.all_eq_true.mp (test used) r hr)
  unfold value at eq
  cases mem with
  | first _ => exact avoids eq a
  | second _ => exact avoids eq c

private theorem noDirect {b : ℕ} (mem : Caller b) : ¬Row314RaisedFiveLower.MiddleImages b := by
  intro image
  cases mem with
  | first q =>
    generalize eq : 3787610604850 + 4947802324992*q = y at image
    cases image <;> exact avoids eq (by decide +kernel)
  | second q =>
    generalize eq : 4672295750962 + 19791209299968*q = y at image
    cases image <;> exact avoids eq (by decide +kernel)

private theorem kept_image {v : Fin 36} {q : ℕ} (mem : Caller (B v q))
    (five : B v q % 2304 = 2098) (nf : ¬Floor LowDonors (B v q))
    (ns : ¬SixDonor (B v q)) (kept : Kept (B v q)) :
    Image Foot (B v q) := by
  have mid := ((protected_five_iff _).mp kept.1).resolve_left nf
  by_contra absent
  apply kept.2
  refine ⟨five,Row314MiddleCrossed2533.not_raised v q five,mid,nf,?_⟩
  rintro (a | a | a | a)
  · exact ns a
  · exact noFive mem a
  · exact noDirect mem a
  · exact absent (legacy_image nf a)

theorem not_kept26 (q : ℕ) (off : q%43046721 ≠ 11772124) : ¬Kept (B 26 q) :=
  fun kept => Image2629.image26 q off (kept_image (.first q) (isFive (v:=26) (by decide) q)
    (Floor2629.floor26 q) (Edge2629.noSix26 q) kept)

theorem kept26_iff (q : ℕ) : Kept (B 26 q) ↔ q%43046721 = 11772124 := by
  constructor
  · intro kept
    by_contra off
    exact not_kept26 q off kept
  · exact fun hit => image_kept (Image2629.image26_hit q hit)

theorem not_kept29 (q : ℕ) (off : q%43046721 ≠ 34821528) : ¬Kept (B 29 q) :=
  fun kept => Image2629.image29 q off (kept_image (.second q) (isFive (v:=29) (by decide) q)
    (Floor2629.floor29 q) (Edge2629.noSix29 q) kept)

theorem kept29_iff (q : ℕ) : Kept (B 29 q) ↔ q%43046721 = 34821528 := by
  constructor
  · intro kept
    by_contra off
    exact not_kept29 q off kept
  · exact fun hit => image_kept (Image2629.image29_hit q hit)

/-- Pay any crossed companion-five caller outside Kept at the unchanged rank. -/
theorem paid_of_not_kept {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (hv : 13 ≤ v.val) (free : ¬Kept (B v q))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (B v q)) :
    Q P (B v q) := by
  have res := isFive hv q
  generalize B v q = b at res free below ⊢
  have live : Live b := by
    have e : b = 2098+2304*(b/2304) := by omega
    rw [e]
    exact Original54CrossedRank.h2live _
  obtain ⟨h, rfl, cls⟩ : ∃ h : ℕ, b = 82+288*h ∧ h%8=7 :=
    ⟨b/288,by omega,by omega⟩
  exact Row314MiddleRaise.comp_five (E:=Allowed) (L:=L) (h:=h) inv cls free live below

end CollatzConjecture.CrossedKept2629

namespace CollatzConjecture.MiddleCrossedThree
open Original54Crossed (B)
open Original54CrossedRank (Swapped)
open Row314MiddleFootprints (Kept weight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open ThreeLowPairRank (Q)
open MiddlePartners2633
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048

def Cell (v : Fin 36) : Prop := v=26 ∨ v=29 ∨ v=33
def Covered (b : ℕ) : Prop := ∃ v q, Cell v ∧ b=B v q

private theorem index {q r : ℕ} (hit : q%43046721=r) :
    ∃ k, q=r+43046721*k :=
  ⟨q/43046721,by rw [← hit, Nat.mod_add_div]⟩

/-- All three exceptional progressions are funded at their original callers. -/
theorem swapped_of_kept (L : ℕ) {b : ℕ} (mem : Covered b) (kept : Kept b) :
    Swapped (weight L) b := by
  obtain ⟨v,q,which,rfl⟩ := mem
  rcases which with rfl | rfl | rfl
  · obtain ⟨k,rfl⟩ := index ((CrossedKept2629.kept26_iff q).mp kept)
    rw [← Cell26.b_eq]
    exact Cell26.swapped L k (by rw [Cell26.b_eq]; exact Floor2629.floor26 _)
  · obtain ⟨k,rfl⟩ := index ((CrossedKept2629.kept29_iff q).mp kept)
    rw [← Row314MiddleCell29Partner.b_eq]
    exact Row314MiddleCell29Partner.swapped L k (by
      rw [Row314MiddleCell29Partner.b_eq]
      exact Floor2629.floor29 _)
  · obtain ⟨k,rfl⟩ := index ((CrossedKept2533.kept33_iff q).mp kept)
    rw [← Cell33.b_eq]
    exact Cell33.swapped L k (by rw [Cell33.b_eq]; exact KeptFloor.floor33 _)

/-- No Kept, Floor, liveness or residue premise is needed for any of the three cells. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (which : Cell v)
    (below : TriplingAgreementBelowWith (weight L) P (B v q)) :
    Q P (B v q) := by
  by_cases kept : Kept (B v q)
  · by_cases mid : v=29
    · subst v
      obtain ⟨k,rfl⟩ := index ((CrossedKept2629.kept29_iff q).mp kept)
      rw [← Row314MiddleCell29Partner.b_eq] at below ⊢
      exact Row314MiddleCell29Partner.paid inv L k (by
        rw [Row314MiddleCell29Partner.b_eq]
        exact Floor2629.floor29 _) below
    exact Original54CrossedRank.buy inv (swapped_of_kept L ⟨v,q,which,rfl⟩ kept) below
  · have high : 13 ≤ v.val := by rcases which with rfl | rfl | rfl <;> decide
    exact CrossedKept2629.paid_of_not_kept inv L v q high kept below

def Rest (b : ℕ) : Prop := Kept b ∧ ¬Covered b

/-- The guarded height-one branch and all previous cuts are unchanged. -/
abbrev Remaining (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallback (weight L) Shield Rest Row314CompSixCuts.Six Checked P

abbrev Frontier (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallbackNotSwapped (weight L) Shield Rest Row314CompSixCuts.Six Checked P

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h mask
    apply old h
    rcases mask with one | ⟨five,kept,_⟩
    · exact .inl one
    exact .inr ⟨five,kept⟩
  · intro rest h mask sp six old checked below
    by_cases hit : Covered (Row314TariffBottom.parent h)
    · obtain ⟨v,q,which,eq⟩ := hit
      rw [eq] at below ⊢
      exact paid inv L v q which below
    refine rest h ?_ sp six old checked below
    rcases mask with one | ⟨five,kept⟩
    · exact .inl one
    exact .inr ⟨five,kept,hit⟩

/-- Even in the previously reduced frontier, no guarded Kept case in these
three cells can satisfy the non-swap condition. -/
theorem frontier_iff (L : ℕ) (P : ℕ → Prop) :
    Row314MiddleCrossedFrontier.Remaining L P ↔ Frontier L P := by
  constructor
  · intro old h mask
    apply old h
    rcases mask with one | ⟨five,kept,_⟩
    · exact .inl one
    exact .inr ⟨five,kept⟩
  · intro rest h mask sp six old checked noSwap below
    refine rest h ?_ sp six old checked noSwap below
    rcases mask with one | ⟨five,kept⟩
    · exact .inl one
    exact .inr ⟨five,kept,fun hit => noSwap (swapped_of_kept L hit kept)⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff invariant L)

theorem open_steps_iff_frontier {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Frontier L ReachesOne :=
  (Row314MiddleCrossedFrontier.open_steps_iff_not_swapped big).trans (frontier_iff L ReachesOne)

end CollatzConjecture.MiddleCrossedThree
