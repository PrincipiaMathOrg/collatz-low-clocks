import Collatz.Community.Ledger.MiddleCrossedThree
import Collatz.Community.Ledger.Row314MiddleFull27
import Collatz.Community.Ledger.Edge27

/-! Exact classification and removal of the fourth whole crossed cell.
The first two transfers leave just three classes modulo 3^20. All three are
covered by one existing 39/72 certificate, at the same Middle weight. -/

namespace CollatzConjecture.Floor27
open Original54Crossed (B)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors lowDonors_subset)
open ThreeHeightSixGateCertificates (Form)
open RebookedCrossedCuts (separated excludes)

set_option maxHeartbeats 0
set_option maxRecDepth 30000

/-- The original caller and the possible source of its 4775 image. -/
private inductive Ray : ℕ → Prop where
  | caller (q : ℕ) : Ray (5110131764530 + 9895604649984*q)
  | image (k : ℕ) : Ray (71138305965106 + 1266637395197952*k)

private def test (f : Form) := decide (
  separated 5110131764530 9895604649984 f.constant f.slope ∧
  separated 71138305965106 1266637395197952 f.constant f.slope)

private theorem miss {f : Form} (ok : test f = true) {b : ℕ} (mem : Ray b) :
    b % f.slope ≠ f.constant % f.slope := by
  obtain ⟨x,z⟩ := of_decide_eq_true ok
  cases mem with
  | caller q => exact excludes x q
  | image k => exact excludes z k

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

theorem floor27 (q : ℕ) : ¬ Floor LowDonors (B 27 q) := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact offLow (.caller q) low
  · change 5110131764530 + 9895604649984*q = 82+288*(127+288*t) at eq
    omega
  · change 5110131764530 + 9895604649984*q = 82+288*(1007+1728*t) at eq
    have image : 82+288*(4775+8192*t) = 71138305965106 + 1266637395197952*(q/27) := by
      omega
    change LowDonors (82+288*(4775+8192*t)) at low
    rw [image] at low
    exact offLow (.image (q/27)) low

end CollatzConjecture.Floor27

namespace CollatzConjecture.Image27
open Original54Crossed (B)
open Row314FootRank (Foot CompanionBook)
open ThreeHeightSixGateCertificates (Form)
open RebookedCrossedCuts (separated excludes)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open private residue from Collatz.Community.Ledger.CrossedKept2533

private def checkGate (g : Form) := decide (
  separated 71138305965106 1266637395197952 g.constant g.slope ∨
    (g.constant=45981473842 ∧ g.slope=29386561536))

private theorem table {gs} (h : CompanionBook gs) :
    gs.all (fun g => checkGate g.form) = true := by
  cases h <;> decide +kernel

theorem image27 (q : ℕ) (off : q%43046721 ≠ 21652921) :
    ¬Row314StratifiedPrice.Image Foot (B 27 q) := by
  rintro ⟨t,eq,h⟩
  apply off
  change 5110131764530+9895604649984*q = 82+288*(1007+1728*t) at eq
  change Foot (82+288*(4775+8192*t)) at h
  have congr : (5110131764530+9895604649984*q)%497664 = 290098%497664 := by
    rw [eq,show 82+288*(1007+1728*t)=290098+497664*t by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have qr : q%27=1 := residue congr (by decide +kernel)
  let u := q/27
  have qeq : q=1+27*u := by dsimp [u]; omega
  have teq : 82+288*(4775+8192*t)=71138305965106+1266637395197952*u := by
    rw [qeq] at eq
    omega
  rw [teq] at h
  obtain ⟨gs,book,g,mem,hit⟩ := h
  have facts := of_decide_eq_true (List.all_eq_true.mp (table book) g mem)
  rcases facts with sep | ⟨hc,hs⟩
  · exact False.elim (excludes sep u hit)
  · rw [hc,hs] at hit
    have ur : u%1594323=801960 := residue hit (by decide +kernel)
    have rep : q=21652921+43046721*(u/1594323) := by omega
    rw [rep,Nat.add_mul_mod_self_left]

theorem image27_hit (q : ℕ) (hit : q%43046721 = 21652921) :
    Row314StratifiedPrice.Image Foot (B 27 q) := by
  let v := q/43046721
  have shape : q=21652921+43046721*v := by dsimp [v]; omega
  refine ⟨430549026739864+855945643032576*v,?_,?_⟩
  · change 5110131764530+9895604649984*q =
      82+288*(1007+1728*(430549026739864+855945643032576*v))
    rw [shape]
    ring
  · refine ⟨_,CompanionBook.of19683_11115,⟨⟨45981473842,29386561536⟩,11,true⟩,?_,?_⟩
    · simp [Row314FootRank.b19683_11115]
    · change (82+288*(4775+8192*(430549026739864+855945643032576*v)))%29386561536 =
        45981473842%29386561536
      rw [show 82+288*(4775+8192*(430549026739864+855945643032576*v)) =
              45981473842+29386561536*(34566568644+68719476736*v) by ring]
      exact Nat.add_mul_mod_self_left _ _ _

end CollatzConjecture.Image27

namespace CollatzConjecture.MiddleCrossed27
open Original54Crossed (B)
open Row314MiddleFootprints (Kept weight)
open Row314TwoFamilyIndependentFootprints (Shield Checked CheapSix protected_five_iff)
open Row314FootRank (Foot CompanionBook)
open Row314StratifiedPrice (Image)
open ThreeHeightSixGateCertificates (Form Gate value)
open RebookedCrossedCuts (separated)
open private legacy_image image_kept isFive avoids from Collatz.Community.Ledger.CrossedKept2533

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The two requested crossed progressions. -/
def FirstTwo (q : ℕ) := q%43046721 = 21652921 ∨ q%129140163 = 70574576

/-- The three candidate classes left by the two transfers alone. -/
def Tail (q : ℕ) :=
  q%3486784401 = 987841742 ∨ q%3486784401 = 213000764 ∨ q%3486784401 = 2150103209

private theorem index {q m r : ℕ} (hit : q%m=r) : ∃ k, q=r+m*k :=
  ⟨q/m,by rw [← hit, Nat.mod_add_div]⟩

private theorem ticket_test {rs} (reg : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => decide (separated 5110131764530 9895604649984
      r.gate.form.constant r.gate.form.slope)) = true := by
  cases reg <;> decide +kernel

private theorem noFive (q : ℕ) : ¬Row314MiddleOwnOne.FiveDonor (B 27 q) := by
  rintro ⟨_,rs,used,r,hr,t,eq⟩
  change 5110131764530+9895604649984*q = r.gate.form.constant+r.gate.form.slope*t at eq
  exact avoids eq (of_decide_eq_true (List.all_eq_true.mp (ticket_test used) r hr))

private theorem noDirect (q : ℕ) : ¬Row314RaisedFiveLower.MiddleImages (B 27 q) := by
  intro image
  change Row314RaisedFiveLower.MiddleImages (5110131764530+9895604649984*q) at image
  generalize eq : 5110131764530+9895604649984*q = y at image
  cases image <;> exact avoids eq (by decide +kernel)

/-- Excluding the four direct donors leaves just the image at index 4775. -/
theorem kept_cases (q : ℕ) (kept : Kept (B 27 q)) : FirstTwo q ∨ Tail q := by
  by_contra miss
  have off0 : q%43046721 ≠ 21652921 := fun h => miss (.inl (.inl h))
  have noSix := Edge27.noSix q (fun h => miss (.inl (.inr h)))
    (fun h => miss (.inr (.inl h))) (fun h => miss (.inr (.inr (.inl h))))
    (fun h => miss (.inr (.inr (.inr h))))
  have nf := Floor27.floor27 q
  have mid := ((protected_five_iff _).mp kept.1).resolve_left nf
  have five := isFive (v:=27) (by decide) q
  apply kept.2
  refine ⟨five,Row314MiddleCrossed2533.not_raised 27 q five,mid,nf,?_⟩
  rintro (a | a | a | a)
  · exact noSix a
  · exact noFive q a
  · exact noDirect q a
  · exact Image27.image27 q off0 (legacy_image nf a)

/-- A single ticket funds all four direct edge sources. The target gate is
also a companion footprint, so it is kept and cannot be promoted. -/
private theorem direct {b : ℕ} {f : Form} {gs : List Gate} {g : Gate}
    (book : Row314CarrySix.Book f gs) (comp : CompanionBook gs) (mem : g ∈ gs)
    (t u : ℕ) (target : b = value g.form t)
    (source : value f t = 1977778+1327104*u) : Kept b := by
  have ft : Foot b := by
    refine ⟨gs,comp,g,mem,?_⟩
    rw [target]
    exact Nat.add_mul_mod_self_left _ _ _
  have cheap : CheapSix (value f t) := by
    let r := Row314IndependentOwnOne.replace243_119[0]'(by decide)
    have hr : r ∈ Row314IndependentOwnOne.replace243_119 := List.getElem_mem _
    exact .inl ⟨by omega,_,.breplace243_119,r,hr,u,source⟩
  have edge : Row314CarrySix.Edge (value f t) b := ⟨f,gs,book,g,mem,t,rfl,target⟩
  exact ⟨(protected_five_iff b).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨value f t,.inl cheap,edge⟩)⟩

theorem kept_iff (q : ℕ) : Kept (B 27 q) ↔ FirstTwo q ∨ Tail q := by
  refine ⟨kept_cases q,?_⟩
  rintro ((a | a) | a | a | a)
  · exact image_kept (Image27.image27_hit q a)
  · obtain ⟨k,rfl⟩ := index a
    refine direct (f:=⟨19561906,10077696⟩) .b2187_2058 .of2187_2058
      (g:=Row314FootRank.b2187_2058[5]'(by decide)) (List.getElem_mem _)
      (586795560+1073741824*k) (4455978797+8153726976*k) ?_ ?_
    · change 5110131764530+9895604649984*(70574576+129140163*k) =
        2310221974834+1190155742208*(586795560+1073741824*k)
      ring
    · unfold value
      ring
  · obtain ⟨k,rfl⟩ := index a
    refine direct (f:=⟨572259250,272097792⟩) .b59049_6090 .of59049_6090
      (g:=Row314FootRank.b59049_6090[14]'(by decide)) (List.getElem_mem _)
      (304202057+1073741824*k) (62370928429+220150628352*k) ?_ ?_
    · change 5110131764530+9895604649984*(987841742+3486784401*k) =
        67582672906546+32134205039616*(304202057+1073741824*k)
      ring
    · unfold value
      ring
  · obtain ⟨k,rfl⟩ := index a
    refine direct (f:=⟨783890866,272097792⟩) .b59049_52017 .of59049_52017
      (g:=Row314FootRank.b59049_52017[14]'(by decide)) (List.getElem_mem _)
      (65592762+1073741824*k) (13448566573+220150628352*k) ?_ ?_
    · change 5110131764530+9895604649984*(213000764+3486784401*k) =
        92575943492914+32134205039616*(65592762+1073741824*k)
      ring
    · unfold value
      ring
  · obtain ⟨k,rfl⟩ := index a
    refine direct (f:=⟨662958514,272097792⟩) .b59049_25773 .of59049_25773
      (g:=Row314FootRank.b59049_25773[14]'(by decide)) (List.getElem_mem _)
      (662115998+1073741824*k) (135754471213+220150628352*k) ?_ ?_
    · change 5110131764530+9895604649984*(2150103209+3486784401*k) =
        78294074586418+32134205039616*(662115998+1073741824*k)
      ring
    · unfold value
      ring

open Row314MiddleFull27
open ThreeLowPairRank (Q)
open Original54CrossedRank (Swapped)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

/-- Exact residual in the Kept predicate after just the two specified cuts. -/
theorem after_two_exact (q : ℕ) : Kept (B 27 q) ∧ ¬FirstTwo q ↔ Tail q := by
  rw [kept_iff]
  constructor
  · exact fun h => h.1.resolve_left h.2
  · intro h
    refine ⟨.inr h,?_⟩
    have common : q%129140163=83860601 := by
      rw [← Nat.mod_mod_of_dvd q (show 129140163 ∣ 3486784401 by decide)]
      rcases h with a|a|a <;> rw [a]
    have small : q%43046721=40813880 := by
      rw [← Nat.mod_mod_of_dvd q (show 43046721 ∣ 129140163 by decide),common]
    unfold FirstTwo
    omega

/-- The second ledger certificate is stated on a larger progression. -/
theorem second_index (k : ℕ) :
    70574576+129140163*k = 3613010+4782969*(14+27*k) := by ring

theorem second_helper (k : ℕ) :
    Cell27Form1.d (14+27*k) = 361223000216131109229610642+660980191874298501270601728*k := by
  unfold Cell27Form1.d
  ring

theorem first_two_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (hit : FirstTwo q)
    (below : TriplingAgreementBelowWith (weight L) P (B 27 q)) : Q P (B 27 q) := by
  rcases hit with a | a
  · obtain ⟨k,rfl⟩ := index a
    exact Cell27Form0.full27form0 inv L k (Floor27.floor27 _) below
  · obtain ⟨k,rfl⟩ := index a
    rw [second_index] at below ⊢
    exact Cell27Form1.full27form1 inv L (14+27*k) (Floor27.floor27 _) below

/-- Using only the first two transfers and the pre-existing non-Kept rule. -/
theorem paid_except_tail {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (off : ¬Tail q)
    (below : TriplingAgreementBelowWith (weight L) P (B 27 q)) : Q P (B 27 q) := by
  by_cases kept : Kept (B 27 q)
  · exact first_two_paid inv L q ((kept_cases q kept).resolve_right off) below
  exact CrossedKept2629.paid_of_not_kept inv L 27 q (by decide) kept below

/-- All three remaining residues factor through the same contact pair. -/
theorem tail_index {q : ℕ} (hit : Tail q) : ∃ t, q = 12116066+14348907*t := by
  rcases hit with h | h | h
  · obtain ⟨k,rfl⟩ := index h
    exact ⟨68+243*k,by ring⟩
  · obtain ⟨k,rfl⟩ := index h
    exact ⟨14+243*k,by ring⟩
  · obtain ⟨k,rfl⟩ := index h
    exact ⟨149+243*k,by ring⟩

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (B 27 q)) : Q P (B 27 q) := by
  by_cases tail : Tail q
  · obtain ⟨t,rfl⟩ := tail_index tail
    exact Cell27Form2.full27form2 inv L t (Floor27.floor27 _) below
  exact paid_except_tail inv L q tail below

/-- All four complete cells, with no case-specific hypotheses to supply. -/
theorem four_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (which : v=26 ∨ v=27 ∨ v=29 ∨ v=33)
    (below : TriplingAgreementBelowWith (weight L) P (B v q)) : Q P (B v q) := by
  rcases which with h | rfl | h
  · exact MiddleCrossedThree.paid inv L v q (Or.inl h) below
  · exact paid inv L q below
  · exact MiddleCrossedThree.paid inv L v q (Or.inr h) below

theorem swapped_of_kept (L q : ℕ) (kept : Kept (B 27 q)) :
    Swapped (weight L) (B 27 q) := by
  rcases kept_cases q kept with (a|a)|h
  · obtain ⟨k,rfl⟩ := index a
    rw [← Cell27Form0.b_eq]
    exact Cell27Form0.swapped L k (by rw [Cell27Form0.b_eq]; exact Floor27.floor27 _)
  · obtain ⟨k,rfl⟩ := index a
    rw [second_index,← Cell27Form1.b_eq]
    exact Cell27Form1.swapped L _ (by rw [Cell27Form1.b_eq]; exact Floor27.floor27 _)
  · obtain ⟨k,rfl⟩ := tail_index h
    rw [← Cell27Form2.b_eq]
    exact Cell27Form2.swapped L k (by rw [Cell27Form2.b_eq]; exact Floor27.floor27 _)

/-- Add one cut to the existing joint reduction for cells 26, 29 and 33. -/
def Rest (cut : ℕ → Prop) (b : ℕ) := MiddleCrossedThree.Rest b ∧ ¬cut b
def OffTail (b : ℕ) := ∃ q, b=B 27 q ∧ ¬Tail q
def Whole (b : ℕ) := ∃ q, b=B 27 q

abbrev WithCut (cut : ℕ → Prop) (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallback (weight L) Shield (Rest cut)
    Row314CompSixCuts.Six Checked P

abbrev AfterTwo := WithCut OffTail
abbrev Remaining := WithCut Whole
abbrev Frontier (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallbackNotSwapped (weight L) Shield (Rest Whole)
    Row314CompSixCuts.Six Checked P

theorem cut_iff {P cut : ℕ → Prop} (L : ℕ)
    (remove : ∀ b, cut b → TriplingAgreementBelowWith (weight L) P b → Q P b) :
    MiddleCrossedThree.Remaining L P ↔ WithCut cut L P := by
  constructor
  · intro old h mask
    apply old h
    rcases mask with one | ⟨five,rest,_⟩
    · exact .inl one
    exact .inr ⟨five,rest⟩
  · intro reduced h mask sp six old checked below
    by_cases hit : cut (82+288*h)
    · exact remove _ hit below
    refine reduced h ?_ sp six old checked below
    rcases mask with one | ⟨five,rest⟩
    · exact .inl one
    exact .inr ⟨five,rest,hit⟩

/-- After just forms 0 and 1, any remaining cell-27 caller must lie in Tail. -/
theorem after_two_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossedThree.Remaining L P ↔ AfterTwo L P := by
  apply cut_iff (cut:=OffTail)
  rintro _ ⟨q,rfl,off⟩
  exact paid_except_tail inv L q off

/-- With form 2 also included, no parameter of cell 27 remains. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossedThree.Remaining L P ↔ Remaining L P := by
  apply cut_iff (cut:=Whole)
  rintro _ ⟨q,rfl⟩
  exact paid inv L q

theorem frontier_iff (L : ℕ) (P : ℕ → Prop) :
    MiddleCrossedThree.Frontier L P ↔ Frontier L P := by
  constructor
  · intro old h mask
    apply old h
    rcases mask with one | ⟨five,rest,_⟩
    · exact .inl one
    exact .inr ⟨five,rest⟩
  · intro reduced h mask sp six old checked noSwap below
    refine reduced h ?_ sp six old checked noSwap below
    rcases mask with one | ⟨five,rest⟩
    · exact .inl one
    refine .inr ⟨five,rest,?_⟩
    rintro ⟨q,eq⟩
    have kept := rest.1
    rw [eq] at kept noSwap
    exact noSwap (swapped_of_kept L q kept)

theorem open_steps_iff_after_two {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AfterTwo L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_remaining big).trans (after_two_iff invariant L)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_remaining big).trans (remaining_iff invariant L)

theorem open_steps_iff_frontier {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Frontier L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_frontier big).trans (frontier_iff L ReachesOne)

end CollatzConjecture.MiddleCrossed27
