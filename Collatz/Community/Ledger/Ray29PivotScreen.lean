import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Ray29SecondStock

/-! A finite equality test on a rational branch of the binary affine search.
The second coordinate is the slope after rescaling the variable on each child.
Both ports must use the same number of additional splits. -/
namespace CollatzConjecture.RaySynchronousPivot
abbrev Port := ℤ × ℤ
def f (b x : ℤ) := if x%2=0 then x/2 else (3*x+b)/2
def step (b : ℤ) (x : Port) : Port :=
  (f b x.1, if x.1%2=0 then x.2 else 3*x.2)
def ev (b u : ℤ) (x : Port) : Port := (b*x.1+u*x.2,x.2)
def atBit (d : ℕ) (x : Port) (r : ℤ) := (step 1)^[d] (ev 1 r x)
def probe (d : ℕ) (x : Port) (b p : ℤ) := (step b)^[d] (ev b p x)

theorem inject {b : ℤ} (hb : b%2=1) (u : ℤ) : Function.Injective (ev b u) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  simp only [ev,Prod.mk.injEq] at h
  obtain ⟨e,rfl⟩ := h
  have e' : x = y := mul_left_cancel₀ (by omega : b ≠ 0) (add_right_cancel e)
  rw [e']

theorem commute {b : ℤ} (hb : b%2=1) (u : ℤ) (x : Port) :
    step b (ev b (2*u) x) = ev b u (step 1 x) := by
  rcases x with ⟨a,s⟩
  have h : (b*a+2*u*s)%2=a%2 := by
    rw [show b*a+2*u*s=b*a+2*(u*s) by ring,Int.add_emod,Int.mul_emod b a,hb]
    simp
  simp only [step,ev,f,h,Prod.mk.injEq]
  split
  · rename_i e
    have ha : a=2*(a/2) := by omega
    have q : b*a+2*u*s=2*(b*(a/2)+u*s) := by
      linear_combination b*ha
    exact ⟨by omega,trivial⟩
  · rename_i e
    have ha : 3*a+1=2*((3*a+1)/2) := by omega
    have q : 3*(b*a+2*u*s)+b=2*(b*((3*a+1)/2)+u*(3*s)) := by
      linear_combination b*ha
    exact ⟨by omega,trivial⟩

theorem commute_n {b : ℤ} (hb : b%2=1) (u : ℤ) (x : Port) (d : ℕ) :
    (step b)^[d] (ev b (2^d*u) x) = ev b u ((step 1)^[d] x) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply,commute hb,ih,
        Function.iterate_succ_apply]

theorem transport {b p r u : ℤ} {d : ℕ} (hb : b%2=1) (hr : p=b*r+2^d*u) (x : Port) :
    probe d x b p = ev b u (atBit d x r) := by
  unfold probe atBit
  rw [← commute_n hb]
  congr 1
  simp only [ev,hr,Prod.mk.injEq]
  exact ⟨by ring,trivial⟩

theorem contact {b p r u : ℤ} {d : ℕ} (hb : b%2=1) (hr : p=b*r+2^d*u) (x y : Port) :
    atBit d x r = atBit d y r ↔ probe d x b p = probe d y b p := by
  rw [transport hb hr,transport hb hr]
  exact (inject hb u).eq_iff.symm

def returns (b : ℤ) (k : ℕ) (x : Port) : Prop := (f b)^[k+1] x.1=x.1

theorem next {b : ℤ} {k : ℕ} {x : Port} (h : returns b k x) :
    returns b k (step b x) := by
  change (f b)^[k+1] (f b x.1) = f b x.1
  exact (Function.iterate_succ_apply (f b) (k+1) x.1).symm.trans
    ((Function.iterate_succ_apply' (f b) (k+1) x.1).trans (congrArg (f b) h))

theorem back {b : ℤ} {k : ℕ} {x y : Port} (hx : returns b k x)
    (hy : returns b k y) (h : step b x = step b y) : x=y := by
  have a : f b x.1 = f b y.1 := congrArg Prod.fst h
  have e : x.1=y.1 := by
    unfold returns at hx hy
    rw [Function.iterate_succ_apply] at hx hy
    rw [← hx,a,hy]
  have c := congrArg Prod.snd h
  simp only [step,e] at c
  exact Prod.ext e (by split at c <;> omega)

theorem persist {b : ℤ} {k : ℕ} {x y : Port}
    (hx : returns b k x) (hy : returns b k y) (d : ℕ)
    (h : (step b)^[d] x = (step b)^[d] y) : x=y := by
  induction d generalizing x y with
  | zero => exact h
  | succ d ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at h
    exact back hx hy (ih (next hx) (next hy) h)

/-- Once both numerators are on a common period, the partition at that
horizon already detects all eventual synchronous equalities. -/
theorem stable {b p : ℤ} {k n : ℕ} {x y : Port}
    (hx : returns b k (probe n x b p)) (hy : returns b k (probe n y b p)) :
    (∃ d, probe d x b p = probe d y b p) ↔ probe n x b p = probe n y b p := by
  refine ⟨?_,fun h => ⟨n,h⟩⟩
  rintro ⟨d,h⟩
  apply persist hx hy d
  have e := congrArg ((step b)^[n]) h
  unfold probe at *
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm]
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  exact e

#print axioms contact
#print axioms stable
end CollatzConjecture.RaySynchronousPivot

/-! Eight paid helpers for ten rational branches on ray 29. -/
namespace CollatzConjecture.Ray29Eight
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
I .b124416_106674Path 4 1118125777145270837554 664082786653543858176 66,
other 838594332864501681970 498062089990157893632 64 (called .of729_357 0 (by decide) .of81_73 0 (by decide) 7405054417932 4398046511104 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
other 52412145803797450546 31128880624384868352 60 (called .of729_212 0 (by decide) .of243_189 24 (by decide) 2776895406711 1649267441664 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
other 5373063884667414873394 3191196652759205019648 54 (called .of729_76 0 (by decide) .of81_64 0 (by decide) 1138700672714956 676302730297344 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
other 4245383810106670152754 2521439330575174336512 60 (called .of729_220 0 (by decide) .of81_64 0 (by decide) 449857055887292 267181325549568 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
I .b41472_12772Path 0 230326820634661426 136796838681378816 49,
I .b41472_12772Path 0 3354377331435809575474 1992248359960631574528 66]
def menu := (book.map Entry.form).toArray
theorem book_ok : book.all Entry.test = true := by decide +kernel
theorem size_ok : book.length = 8 := by decide +kernel

-- Port 0, target -1. The branch passes through this residue.
def codes0 : List ℕ := [4, 3, 6]
theorem hit0 : ((1426592066453 : ℤ)+847288609443*24417195989380634262158-(-1)) % 2^75 = 0 := by decide +kernel
theorem paid0 : check menu 24417195989380634262158 75 (upper start) start codes0 = true := by decide +kernel

-- Port 0, target 0. The branch passes through this residue.
def codes1 : List ℕ := [1, 8, 6]
theorem hit1 : ((1426592066453 : ℤ)+847288609443*467440526421020625089926041-(0)) % 2^90 = 0 := by decide +kernel
theorem paid1 : check menu 467440526421020625089926041 90 (upper start) start codes1 = true := by decide +kernel

-- Port 0, target -5. The branch passes through this residue.
def codes2 : List ℕ := [1, 6]
theorem hit2 : ((1426592066453 : ℤ)+847288609443*63522225481892288098-(-5)) % 2^68 = 0 := by decide +kernel
theorem paid2 : check menu 63522225481892288098 68 (upper start) start codes2 = true := by decide +kernel

-- Port 0, target -17. The branch passes through this residue.
def codes3 : List ℕ := [1, 14, 6]
theorem hit3 : ((1426592066453 : ℤ)+847288609443*14713977528071662046-(-17)) % 2^65 = 0 := by decide +kernel
theorem paid3 : check menu 14713977528071662046 65 (upper start) start codes3 = true := by decide +kernel

-- Port 0, target 1. The branch passes through this residue.
def codes4 : List ℕ := [13]
theorem hit4 : ((1426592066453 : ℤ)+847288609443*16966697176903042329764-(1)) % 2^75 = 0 := by decide +kernel
theorem paid4 : check menu 16966697176903042329764 75 (upper start) start codes4 = true := by decide +kernel

-- Port 1, target -1. The branch passes through this residue.
def codes5 : List ℕ := [1, 6]
theorem hit5 : ((1956916415 : ℤ)+1162261467*74904264395143609792-(-1)) % 2^67 = 0 := by decide +kernel
theorem paid5 : check menu 74904264395143609792 67 (upper start) start codes5 = true := by decide +kernel

-- Port 1, target 0. The branch passes through this residue.
def codes6 : List ℕ := [1, 11, 6]
theorem hit6 : ((1956916415 : ℤ)+1162261467*5891731327605608501628606661496339-(0)) % 2^113 = 0 := by decide +kernel
theorem paid6 : check menu 5891731327605608501628606661496339 113 (upper start) start codes6 = true := by decide +kernel

-- Port 1, target -5. The branch passes through this residue.
def codes7 : List ℕ := [3, 6]
theorem hit7 : ((1956916415 : ℤ)+1162261467*120843782997065840169289418442935824668994654979570804-(-5)) % 2^177 = 0 := by decide +kernel
theorem paid7 : check menu 120843782997065840169289418442935824668994654979570804 177 (upper start) start codes7 = true := by decide +kernel

-- Port 1, target -17. The branch passes through this residue.
def codes8 : List ℕ := [14, 11, 6]
theorem hit8 : ((1956916415 : ℤ)+1162261467*8603284236078656651646512072989587338197136-(-17)) % 2^147 = 0 := by decide +kernel
theorem paid8 : check menu 8603284236078656651646512072989587338197136 147 (upper start) start codes8 = true := by decide +kernel

-- Port 1, target 1. The branch passes through this residue.
def codes9 : List ℕ := [12, 9, 6]
theorem hit9 : ((1956916415 : ℤ)+1162261467*302902507399269765220276149107510766445895270-(1)) % 2^148 = 0 := by decide +kernel
theorem paid9 : check menu 302902507399269765220276149107510766445895270 148 (upper start) start codes9 = true := by decide +kernel

def Hit (t : ℕ) : Prop := t%2^75=24417195989380634262158 ∨
  t%2^90=467440526421020625089926041 ∨
  t%2^68=63522225481892288098 ∨
  t%2^65=14713977528071662046 ∨
  t%2^75=16966697176903042329764 ∨
  t%2^67=74904264395143609792 ∨
  t%2^113=5891731327605608501628606661496339 ∨
  t%2^177=120843782997065840169289418442935824668994654979570804 ∨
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
  · have a:=chain inv paid7 (t/2^177)
    have eq : 120843782997065840169289418442935824668994654979570804+2^177*(t/2^177)=t := by rw [← h]; exact Nat.mod_add_div _ _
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
end CollatzConjecture.Ray29Eight

/-! Purchase these ten classes at the existing rank. -/
namespace CollatzConjecture.Ray29EightTransfer
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open Row314Ray29Transfer (B)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

abbrev Hit := Ray29Eight.Hit

theorem old_payment {P : ℕ → Prop} {t : ℕ} (inv : Inv P) (hit : Hit t)
    (low : Below old P (B t)) : Q P (B t) := by
  have fund : ∀ c, Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors c ∧
      c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧
      c<2^30*Ray29SecondPool.buyer t → NativeUpperPathAPI.Q P c := by
    intro c hc
    obtain ⟨fl,res,nr,lt⟩:=hc
    exact Row314PositiveFloor.cheap (P:=P) (M:=Row314CriticalOriginal.old (B t))
      (x:=B t) (c:=c) low ⟨res,nr,fl⟩ lt (Row314UnitContacts.price29 t).ge
  exact Ray29Eight.settle inv fund hit

theorem rank_payment {P : ℕ → Prop} {t : ℕ} (inv : Inv P) (hit : Hit t) :
    Below rank P (B t) → Q P (B t) :=
  (Row314CriticalHead.step inv _).mp (old_payment inv hit)

#print axioms old_payment
#print axioms rank_payment
end CollatzConjecture.Ray29EightTransfer
