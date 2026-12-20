import Collatz.Community.Ledger.Ray29Roots

/-! Eight paid helpers for ten rational branches on ray 29. -/
namespace CollatzConjecture.Ray29ShortEight
open NativeUpperPathAPI Ray29SecondPool
open ThreeHeightSixGateCertificates (Gate)
open Row314FootRank (Foot CompanionBook)
open Row314FootCallerCheap (Paired)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors)
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 2048
set_option Elab.async false
abbrev F := ThreeHeightSixGateCertificates.Form
abbrev val := ThreeHeightSixGateCertificates.value

theorem com {bs : List Gate} (book : CompanionBook bs) (j : ℕ)
    (w : j < bs.length) (f : F) (p q : ℕ)
    (a : val f p % bs[j].form.slope = bs[j].form.constant % bs[j].form.slope)
    (b : f.slope*q % bs[j].form.slope = 0) (z : ℕ) : Foot (val f (p+q*z)) := by
  refine ⟨bs,book,bs[j],List.getElem_mem _,?_⟩
  rw [show val f (p+q*z)=val f p+f.slope*q*z by
    simp only [val,ThreeHeightSixGateCertificates.value]
    ring]
  rw [Nat.add_mod,Nat.mul_mod,b,a];simp

theorem called {f : F} {gs bs : List Gate} (tag : Paired f gs) (i : ℕ)
    (hi : i < gs.length) (book : CompanionBook bs) (j : ℕ)
    (w : j < bs.length) (p q a s : ℕ)
    (ha : a = val gs[i].form p) (hs : s = gs[i].form.slope*q)
    (x : val f p % bs[j].form.slope = bs[j].form.constant % bs[j].form.slope)
    (y : f.slope*q % bs[j].form.slope = 0) (z : ℕ) : Floor LowDonors (a+s*z) := by
  refine .inl (.inl ⟨f,gs,tag,gs[i],List.getElem_mem _,p+q*z,com book j w f p q x y z,?_⟩)
  rw [ha,hs]
  simp only [val,ThreeHeightSixGateCertificates.value]
  ring

def other (a s e : ℕ) (tag : ∀ z, Floor LowDonors (a+s*z)) : Entry :=
  ⟨⟨a,s,e⟩,decide (ordinary a s), fun ok => admitFloor (of_decide_eq_true ok) tag⟩

def book : List Entry := [
I .b41472_12772Path 0 3354377331455136928306 1992248359960631574528 66,
other 52412145803797450546 31128880624384868352 60 (called .of729_212 0 (by decide) .of243_189 24 (by decide) 2776895406711 1649267441664 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
other 5373063884667414873394 3191196652759205019648 54 (called .of729_76 0 (by decide) .of81_64 0 (by decide) 1138700672714956 676302730297344 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
other 4245383810106670152754 2521439330575174336512 60 (called .of729_220 0 (by decide) .of81_64 0 (by decide) 449857055887292 267181325549568 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
other 209648583215989359922 124515522497539473408 62 (called .of729_76 0 (by decide) .of243_157 1 (by decide) 44430326507565 26388279066624 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
I .b41472_10468Path 0 838594332857199905074 498062089990157893632 64,
I .b41472_12772Path 0 3354377331435809575474 1992248359960631574528 66,
I .b41472_12772Path 0 230326820634661426 136796838681378816 49]
def menu := (book.map Entry.form).toArray
theorem book_ok : book.all Entry.test = true := by decide +kernel
theorem size_ok : book.length = 8 := by decide +kernel

-- Port 0, target -1. The branch passes through this residue.
def codes0 : List ℕ := [1, 8, 10, 2]
theorem hit0 : ((1426592066453 : ℤ)+847288609443*24417195989380634262158-(-1)) % 2^75 = 0 := by decide +kernel
theorem paid0 : check menu 24417195989380634262158 75 (upper start) start codes0 = true := by decide +kernel

-- Port 0, target 0. The branch passes through this residue.
def codes1 : List ℕ := [1, 4, 2]
theorem hit1 : ((1426592066453 : ℤ)+847288609443*467440526421020625089926041-(0)) % 2^90 = 0 := by decide +kernel
theorem paid1 : check menu 467440526421020625089926041 90 (upper start) start codes1 = true := by decide +kernel

-- Port 0, target -5. The branch passes through this residue.
def codes2 : List ℕ := [1, 2]
theorem hit2 : ((1426592066453 : ℤ)+847288609443*63522225481892288098-(-5)) % 2^68 = 0 := by decide +kernel
theorem paid2 : check menu 63522225481892288098 68 (upper start) start codes2 = true := by decide +kernel

-- Port 0, target -17. The branch passes through this residue.
def codes3 : List ℕ := [1, 12, 2]
theorem hit3 : ((1426592066453 : ℤ)+847288609443*14713977528071662046-(-17)) % 2^65 = 0 := by decide +kernel
theorem paid3 : check menu 14713977528071662046 65 (upper start) start codes3 = true := by decide +kernel

-- Port 0, target 1. The branch passes through this residue.
def codes4 : List ℕ := [15]
theorem hit4 : ((1426592066453 : ℤ)+847288609443*16966697176903042329764-(1)) % 2^75 = 0 := by decide +kernel
theorem paid4 : check menu 16966697176903042329764 75 (upper start) start codes4 = true := by decide +kernel

-- Port 1, target -1. The branch passes through this residue.
def codes5 : List ℕ := [1, 2]
theorem hit5 : ((1956916415 : ℤ)+1162261467*74904264395143609792-(-1)) % 2^67 = 0 := by decide +kernel
theorem paid5 : check menu 74904264395143609792 67 (upper start) start codes5 = true := by decide +kernel

-- Port 1, target 0. The branch passes through this residue.
def codes6 : List ℕ := [1, 7, 2]
theorem hit6 : ((1956916415 : ℤ)+1162261467*5891731327605608501628606661496339-(0)) % 2^113 = 0 := by decide +kernel
theorem paid6 : check menu 5891731327605608501628606661496339 113 (upper start) start codes6 = true := by decide +kernel

-- Port 1, target -5. The branch passes through this residue.
def codes7 : List ℕ := [10, 2]
theorem hit7 : ((1956916415 : ℤ)+1162261467*182207819026495242393198653879498566200864231472244-(-5)) % 2^167 = 0 := by decide +kernel
theorem paid7 : check menu 182207819026495242393198653879498566200864231472244 167 (upper start) start codes7 = true := by decide +kernel

-- Port 1, target -17. The branch passes through this residue.
def codes8 : List ℕ := [12, 7, 2]
theorem hit8 : ((1956916415 : ℤ)+1162261467*8603284236078656651646512072989587338197136-(-17)) % 2^147 = 0 := by decide +kernel
theorem paid8 : check menu 8603284236078656651646512072989587338197136 147 (upper start) start codes8 = true := by decide +kernel

-- Port 1, target 1. The branch passes through this residue.
def codes9 : List ℕ := [14, 5, 2]
theorem hit9 : ((1956916415 : ℤ)+1162261467*302902507399269765220276149107510766445895270-(1)) % 2^148 = 0 := by decide +kernel
theorem paid9 : check menu 302902507399269765220276149107510766445895270 148 (upper start) start codes9 = true := by decide +kernel

def Hit (t : ℕ) : Prop := t%2^75=24417195989380634262158 ∨
  t%2^90=467440526421020625089926041 ∨
  t%2^68=63522225481892288098 ∨
  t%2^65=14713977528071662046 ∨
  t%2^75=16966697176903042329764 ∨
  t%2^67=74904264395143609792 ∨
  t%2^113=5891731327605608501628606661496339 ∨
  t%2^167=182207819026495242393198653879498566200864231472244 ∨
  t%2^147=8603284236078656651646512072989587338197136 ∨
  t%2^148=302902507399269765220276149107510766445895270
theorem settle {t : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fund : ∀ c, Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧
      c<2^30*buyer t → Q P c) (hit : Hit t) : Q P (buyer t) := by
  have paid : Wallet menu P t := walletAux book book_ok t fund
  rcases hit with h|h|h|h|h|h|h|h|h|h
  · have a:=chain inv paid0 (t/2^75)
    have eq : 24417195989380634262158+2^75*(t/2^75)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid1 (t/2^90)
    have eq : 467440526421020625089926041+2^90*(t/2^90)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid2 (t/2^68)
    have eq : 63522225481892288098+2^68*(t/2^68)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid3 (t/2^65)
    have eq : 14713977528071662046+2^65*(t/2^65)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid4 (t/2^75)
    have eq : 16966697176903042329764+2^75*(t/2^75)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid5 (t/2^67)
    have eq : 74904264395143609792+2^67*(t/2^67)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid6 (t/2^113)
    have eq : 5891731327605608501628606661496339+2^113*(t/2^113)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid7 (t/2^167)
    have eq : 182207819026495242393198653879498566200864231472244+2^167*(t/2^167)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid8 (t/2^147)
    have eq : 8603284236078656651646512072989587338197136+2^147*(t/2^147)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y
  · have a:=chain inv paid9 (t/2^148)
    have eq : 302902507399269765220276149107510766445895270+2^148*(t/2^148)=t := by rw [← h]; exact Nat.mod_add_div _ _
    rw [eq] at a
    have y:=a paid
    rw [upper_value (by decide : 0 < start.a)] at y
    exact y

#print axioms book_ok
#print axioms size_ok
#print axioms settle
end
end CollatzConjecture.Ray29ShortEight

namespace CollatzConjecture.Ray29ShortTransfer
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open Row314Ray29Transfer (B)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open Ray29ShortEight (Hit)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem old_payment {P : ℕ → Prop} {t : ℕ} (inv : Inv P) (hit : Hit t)
    (low : Below old P (B t)) : Q P (B t) := by
  have fund : ∀ c, Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors c ∧
      c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧
      c<2^30*Ray29SecondPool.buyer t → NativeUpperPathAPI.Q P c := by
    intro c hc
    obtain ⟨fl,res,nr,lt⟩:=hc
    exact Row314PositiveFloor.cheap (P:=P) (M:=Row314CriticalOriginal.old (B t))
      (x:=B t) (c:=c) low ⟨res,nr,fl⟩ lt (Row314UnitContacts.price29 t).ge
  exact Ray29ShortEight.settle inv fund hit

theorem rank_payment {P : ℕ → Prop} {t : ℕ} (inv : Inv P) (hit : Hit t) :
    Below rank P (B t) → Q P (B t) :=
  (Row314CriticalHead.step inv _).mp (old_payment inv hit)

/-- Strip the ten full congruence classes from the prior comparison obligation. -/
def Remaining (P : ℕ → Prop) :=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t, parent h=B t → ¬Row314Ray29Starts.Covered t ∧
      ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧
      ¬Ray29RootTransfer.Hit t ∧ ¬Hit t) →
    Below rank P (parent h) → Q P (parent h)

theorem reduce {P : ℕ → Prop} (inv : Inv P) :
    Ray29RootTransfer.Remaining P ↔ Remaining P := by
  constructor
  · intro prev h g no
    exact prev h g (fun t e =>
      ⟨(no t e).1,(no t e).2.1,(no t e).2.2.1,(no t e).2.2.2.1⟩)
  intro rest h g before
  by_cases ex : ∃ t, parent h=B t ∧ Hit t
  · obtain ⟨v,e,a⟩ := ex
    rw [e]
    exact rank_payment inv a
  exact rest h g (fun t e =>
    ⟨(before t e).1,(before t e).2.1,(before t e).2.2.1,(before t e).2.2.2,
      fun a => ex ⟨t,e,a⟩⟩)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Ray29RootTransfer.open_steps_iff.trans (reduce reachesOne_shortcut_invariant)

#print axioms old_payment
#print axioms rank_payment
#print axioms open_steps_iff
end CollatzConjecture.Ray29ShortTransfer
