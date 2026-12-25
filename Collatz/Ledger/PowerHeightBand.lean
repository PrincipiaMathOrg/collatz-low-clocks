import Collatz.Ledger.PowerHeightFloor
import Collatz.Ledger.PowerHeightBank
import Collatz.Ledger.PowerHeightClock
import Collatz.Ledger.Row314TowerZero

/-!
# Keep just the first 32 levels of the tower

Both independently timed entrances into the paid interval and
positive contacts are tested at the same buyer. An auxiliary address
is either a smaller central seed or an actual call in the 57-leaf
transfer of PowerHeightClock.
-/
namespace CollatzConjecture.PowerHeightBand
open Function
open PowerHeightBank (Bank Core Skip)
open PowerOneHeight (After)
open PowerPairTransfer (Inv orbit atEnd)
open PowerHeightClock (Bill)
open PowerThirtySecondRank (Demand rank)
open Row314CommonRank (Below)
open Row314PositiveFloor (line)
open Row314TowerZero (zero_line)
set_option maxRecDepth 97000
set_option maxHeartbeats 132000000
set_option exponentiation.threshold 12000

def Edge (P : ℕ → Prop) (x : ℕ) := P x ↔ P (1+27*x)
abbrev col (t : ℕ) := 262+729*t
abbrev index (t : ℕ) := 2+8*t
def High (t : ℕ) := 4^32 ∣ col t

variable {P : ℕ → Prop} {x w t j n B : ℕ}

theorem normalize (inv : Inv P) (t : ℕ) :
    After P (index t) ↔ Edge P (col t) := by
  have l:=orbit inv (f:=⟨2,8⟩) (k:=3) (by decide) PowerOneHeight.second.left t
  have r:=orbit inv (f:=⟨2,8⟩) (k:=3) (by decide) PowerOneHeight.second.right t
  rw [show atEnd PowerOneHeight.second.left ⟨2,8⟩ 3=⟨262,729⟩ by decide +kernel] at l
  rw [show atEnd PowerOneHeight.second.right ⟨2,8⟩ 3=⟨7075,19683⟩ by decide +kernel] at r
  change _ ↔ (P (262+729*t) ↔ P (1+27*(262+729*t)))
  rw [show 1+27*(262+729*t)=7075+19683*t by omega]
  exact iff_congr l r

theorem laps (inv : Inv P) (h w : ℕ) :
    Edge P (4^h*w) ↔ (P w ↔ P (1+3^h*(27*w))) := by
  have a:=zero_line inv (2*h) w
  rw [pow_mul,show (2:ℕ)^2=4 by decide] at a
  have b:=line inv (2*h) (1+4^h*(27*w))
  rw [PowerCycleLifts.laps (Or.inl rfl),Nat.mul_left_comm (4^h) 27] at b
  exact iff_congr a b

theorem large (inv : Inv P) (h : High t)
    (ok : ∀ j, Bill t j → After P (index j)) : After P (index t) := by
  obtain ⟨n,e⟩:=PowerHeightClock.covers h
  rw [e] at ok ⊢
  have a:=PowerHeightClock.source n
  rw [normalize inv,show col (2*PowerHeightClock.limit n)=4^32*PowerHeightClock.root n from a,
    laps inv]
  rw [show 3^32*(27*PowerHeightClock.root n)=3^35*PowerHeightClock.root n by ring]
  exact PowerHeightClock.run inv ok

def Hit (B x : ℕ) :=
  ∃ i y, shortcutStep^[i] x=y ∧ 0 < y ∧ 2^4700*y ≤ B

def Close (B t : ℕ) := Hit B (col t) ∧ Hit B (1+27*col t)

theorem paid (inv : Inv P) (a : Demand B) (low : Below rank P B) (h : Close B t) :
    After P (index t) := by
  obtain ⟨⟨i,x,e,p,b⟩,⟨j,y,f,r,c⟩⟩:=h
  have l:=line inv i (col t)
  have q:=line inv j (1+27*col t)
  rw [e] at l
  rw [f] at q
  have room : 2^4700*max x y ≤ B := by
    rcases le_total x y with xy|yx
    · rwa [max_eq_right xy]
    rwa [max_eq_left yx]
  have agree:=PowerHeightFloor.compare inv a low room p (le_max_left ..) r (le_max_right ..)
  exact (normalize inv t).mpr (l.trans (agree.trans q.symm))

inductive Need (S : ℕ → Prop) : ℕ → Prop where
  | start {t : ℕ} : S (index t) → Need S t
  | central {t j : ℕ} : Need S t → Skip (index t) →
      Core (index j) → j < t → Need S j
  | periodic {t j : ℕ} : Need S t → Bill t j → Need S j

variable {S : ℕ → Prop} {k : ℕ}

theorem source (h : Need S t) :
    ∃ q, S q ∧ (q=index t ∨ index t < q ∧ 0 < t ∧ t%2=0) := by
  induction h with
  | start first => exact ⟨_,first,.inl rfl⟩
  | @central t j _ _ c lt ih =>
    obtain ⟨q,p,e⟩:=ih
    obtain ⟨u,a,_,f⟩:=c
    refine ⟨q,p,.inr ?_⟩
    unfold index PowerHeightAnchor.M at *
    omega
  | @periodic t j _ p ih =>
    obtain ⟨q,a,e⟩:=ih
    obtain ⟨jp,lt,even⟩:=PowerHeightClock.earlier p
    refine ⟨q,a,.inr ⟨?_,jp,even⟩⟩
    unfold index at *
    omega

theorem bounds (base : ∀ q, S q → 2 < q ∧ q < k) (h : Need S t) :
    0 < t ∧ index t < k := by
  obtain ⟨q,p,e⟩:=source h
  have a:=base q p
  unfold index at *
  omega

theorem even (base : ∀ q, S q → q%16=2) (h : Need S t) : t%2=0 := by
  obtain ⟨q,p,e⟩:=source h
  have a:=base q p
  unfold index at *
  omega

def Live (B : ℕ) (S : ℕ → Prop) (t : ℕ) :=
  Need S t ∧ ¬Close B t ∧ ¬Skip (index t) ∧ ¬High t

def Remaining (B : ℕ) (S : ℕ → Prop) (P : ℕ → Prop) :=
  ∀ t, Live B S t → (∀ j, Need S j → j < t → After P (index j)) → After P (index t)

theorem bank (a : Need S t) (b : Skip (index t))
    (l : ∀ j, Need S j → j < t → After P (index j)) : Bank P (index t) := by
  intro n c lt
  obtain ⟨j,e⟩ : ∃ j,n=index j := by
    obtain ⟨u,_,_,eq⟩:=c
    exact ⟨2^23*u,by unfold index PowerHeightAnchor.M at *;omega⟩
  rw [e] at c lt ⊢
  have p : j < t := by unfold index at lt;omega
  exact l _ (.central a b c p) p

theorem all (inv : Inv P) (a : Demand B) (low : Below rank P B)
    (ok : Remaining B S P) (t : ℕ) (need : Need S t) : After P (index t) := by
  induction t using Nat.strong_induction_on with
  | _ n ih =>
    have prior : ∀ j, Need S j → j < n → After P (index j) :=
      fun j h p => ih j p h
    by_cases c : Close B n
    · exact paid inv a low c
    by_cases s : Skip (index n)
    · exact PowerHeightBank.settle inv (bank need s prior) s
    by_cases h : High n
    · exact large inv h (fun j b => prior j (.periodic need b) (PowerHeightClock.earlier b).2.1)
    exact ok n ⟨need,c,s,h⟩ prior

theorem solve (inv : Inv P) (a : Demand B) (low : Below rank P B)
    (shape : ∀ q, S q → q%8=2) (ok : Remaining B S P) :
    ∀ q, S q → After P q := by
  intro q s
  have r:=shape _ s
  obtain ⟨j,e⟩ : ∃ j,q=index j := ⟨q/8,by unfold index;omega⟩
  rw [e] at s ⊢
  exact all inv a low ok j (.start s)

theorem low_height (h : Live B S t) (e : col t=4^k*w) : k < 32 := by
  by_contra! le
  apply h.2.2.2
  unfold High
  rw [e]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ le) _

#print axioms normalize
#print axioms laps
#print axioms large
#print axioms paid
#print axioms source
#print axioms bounds
#print axioms even
#print axioms bank
#print axioms all
#print axioms solve
#print axioms low_height
end CollatzConjecture.PowerHeightBand
