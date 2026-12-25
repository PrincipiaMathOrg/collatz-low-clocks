import Collatz.Community.Ledger.Row314DirectRelays

namespace CollatzConjecture.Row314RelayTail
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below parent)
open Row314CycleBlock (Match labels)
open Row314DirectRelays (edge cross)
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)

set_option maxRecDepth 80000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {m b t x y : ℕ}

inductive Shape
  | up | mid | down

def right : Shape → ℕ → ℕ
  | .up, n => 3*n+2
  | .mid, n => 3*n-1
  | .down, n => 3*n-4

def Agree (P : ℕ → Prop) (a : Shape) (n : ℕ) : Prop :=
  P n ↔ P (right a n)

/-- Finite derivations have no bound on the number of transitions.
Each constructor changes both endpoints using ordinary shortcut steps. -/
inductive Pass : Shape → ℕ → Prop where
  | close (k : ℕ) : Pass .up (2+4*k)
  | odd (k : ℕ) : Pass .up (2+3*k) → Pass .up (1+2*k)
  | eight (k : ℕ) : Pass .mid (2+3*k) → Pass .up (8+16*k)
  | midLoop (k : ℕ) : Pass .mid (1+3*k) → Pass .mid (1+4*k)
  | midTurn (k : ℕ) : Pass .up (2+3*k) → Pass .mid (3+4*k)
  | evenPair (k : ℕ) : Pass .down (2+3*k) → Pass .down (2+4*k)
  | quarter (k : ℕ) : Pass .mid (1+1*k) → Pass .down (4+4*k)
  | thirteen (k : ℕ) : Pass .down (8+9*k) → Pass .down (13+16*k)
  | nineteen (k : ℕ) : Pass .up (5+9*k) → Pass .down (19+32*k)
  | eleven (k : ℕ) : Pass .down (10+27*k) → Pass .down (11+32*k)
  | twentythree (k : ℕ) : Pass .down (20+27*k) → Pass .down (23+32*k)
  | seven (k : ℕ) : Pass .up (2+81*k) → Pass .down (7+256*k)

private theorem meet (i : Inv P) (f g : Form) (j k : ℕ) (ok : Match f g j 0)
    (a : x=value f k) (b : y=value g k) : P x ↔ P y := by
  rw [a,b]
  exact labels i ok k

theorem sound {a : Shape} (i : Inv P) (p : Pass a m) : Agree P a m := by
  induction p with
  | close k =>
    unfold Agree
    have a : P (2+4*k) ↔ P (2+3*k) :=
      meet i ⟨2,4⟩ ⟨2,3⟩ 2 k (by decide +kernel) rfl rfl
    have b : P (right .up (2+4*k)) ↔ P (2+3*k) :=
      meet i ⟨8,12⟩ ⟨2,3⟩ 2 k (by decide +kernel)
        (by simp only [right,value];omega) rfl
    exact a.trans b.symm
  | odd k _ ih =>
    unfold Agree at ih ⊢
    have l : P (1+2*k) ↔ P (2+3*k) :=
      meet i ⟨1,2⟩ ⟨2,3⟩ 1 k (by decide +kernel) rfl rfl
    have h : P (right .up (1+2*k)) ↔ P (right .up (2+3*k)) :=
      meet i ⟨5,6⟩ ⟨8,9⟩ 1 k (by decide +kernel)
        (by simp only [right,value];omega) (by simp only [right,value];omega)
    exact l.trans (ih.trans h.symm)
  | eight k _ ih =>
    unfold Agree at ih ⊢
    have l : P (8+16*k) ↔ P (2+3*k) :=
      meet i ⟨8,16⟩ ⟨2,3⟩ 4 k (by decide +kernel) rfl rfl
    have h : P (right .up (8+16*k)) ↔ P (right .mid (2+3*k)) :=
      meet i ⟨26,48⟩ ⟨5,9⟩ 4 k (by decide +kernel)
        (by simp only [right,value];omega) (by simp only [right,value];omega)
    exact l.trans (ih.trans h.symm)
  | midLoop k _ ih =>
    unfold Agree at ih ⊢
    have l : P (1+4*k) ↔ P (1+3*k) :=
      meet i ⟨1,4⟩ ⟨1,3⟩ 2 k (by decide +kernel) rfl rfl
    have h : P (right .mid (1+4*k)) ↔ P (right .mid (1+3*k)) :=
      meet i ⟨2,12⟩ ⟨2,9⟩ 2 k (by decide +kernel)
        (by simp only [right,value];omega) (by simp only [right,value];omega)
    exact l.trans (ih.trans h.symm)
  | midTurn k _ ih =>
    unfold Agree at ih ⊢
    have l : P (3+4*k) ↔ P (right .up (2+3*k)) :=
      meet i ⟨3,4⟩ ⟨8,9⟩ 2 k (by decide +kernel) rfl (by simp only [right,value];omega)
    have h : P (right .mid (3+4*k)) ↔ P (2+3*k) :=
      meet i ⟨8,12⟩ ⟨2,3⟩ 2 k (by decide +kernel)
        (by simp only [right,value];omega) rfl
    exact l.trans (ih.symm.trans h.symm)
  | evenPair k _ ih =>
    unfold Agree at ih ⊢
    have l : P (2+4*k) ↔ P (2+3*k) :=
      meet i ⟨2,4⟩ ⟨2,3⟩ 2 k (by decide +kernel) rfl rfl
    have h : P (right .down (2+4*k)) ↔ P (right .down (2+3*k)) :=
      meet i ⟨2,12⟩ ⟨2,9⟩ 2 k (by decide +kernel)
        (by simp only [right,value];omega) (by simp only [right,value];omega)
    exact l.trans (ih.trans h.symm)
  | quarter k _ ih =>
    unfold Agree at ih ⊢
    have l : P (4+4*k) ↔ P (1+1*k) :=
      meet i ⟨4,4⟩ ⟨1,1⟩ 2 k (by decide +kernel) rfl rfl
    have h : P (right .down (4+4*k)) ↔ P (right .mid (1+1*k)) :=
      meet i ⟨8,12⟩ ⟨2,3⟩ 2 k (by decide +kernel)
        (by simp only [right,value];omega) (by simp only [right,value];omega)
    exact l.trans (ih.trans h.symm)
  | thirteen k _ ih =>
    unfold Agree at ih ⊢
    have l : P (13+16*k) ↔ P (8+9*k) :=
      meet i ⟨13,16⟩ ⟨8,9⟩ 4 k (by decide +kernel) rfl rfl
    have h : P (right .down (13+16*k)) ↔ P (right .down (8+9*k)) :=
      meet i ⟨35,48⟩ ⟨20,27⟩ 4 k (by decide +kernel)
        (by simp only [right,value];omega) (by simp only [right,value];omega)
    exact l.trans (ih.trans h.symm)
  | nineteen k _ ih =>
    unfold Agree at ih ⊢
    have l : P (19+32*k) ↔ P (right .up (5+9*k)) :=
      meet i ⟨19,32⟩ ⟨17,27⟩ 5 k (by decide +kernel) rfl (by simp only [right,value];omega)
    have h : P (right .down (19+32*k)) ↔ P (5+9*k) :=
      meet i ⟨53,96⟩ ⟨5,9⟩ 5 k (by decide +kernel)
        (by simp only [right,value];omega) rfl
    exact l.trans (ih.symm.trans h.symm)
  | eleven k _ ih =>
    unfold Agree at ih ⊢
    have l : P (11+32*k) ↔ P (10+27*k) :=
      meet i ⟨11,32⟩ ⟨10,27⟩ 5 k (by decide +kernel) rfl rfl
    have h : P (right .down (11+32*k)) ↔ P (right .down (10+27*k)) :=
      meet i ⟨29,96⟩ ⟨26,81⟩ 5 k (by decide +kernel)
        (by simp only [right,value];omega) (by simp only [right,value];omega)
    exact l.trans (ih.trans h.symm)
  | twentythree k _ ih =>
    unfold Agree at ih ⊢
    have l : P (23+32*k) ↔ P (20+27*k) :=
      meet i ⟨23,32⟩ ⟨20,27⟩ 5 k (by decide +kernel) rfl rfl
    have h : P (right .down (23+32*k)) ↔ P (right .down (20+27*k)) :=
      meet i ⟨65,96⟩ ⟨56,81⟩ 5 k (by decide +kernel)
        (by simp only [right,value];omega) (by simp only [right,value];omega)
    exact l.trans (ih.trans h.symm)
  | seven k _ ih =>
    unfold Agree at ih ⊢
    have l : P (7+256*k) ↔ P (right .up (2+81*k)) :=
      meet i ⟨7,256⟩ ⟨8,243⟩ 8 k (by decide +kernel) rfl (by simp only [right,value];omega)
    have h : P (right .down (7+256*k)) ↔ P (2+81*k) :=
      meet i ⟨17,768⟩ ⟨2,81⟩ 8 k (by decide +kernel)
        (by simp only [right,value];omega) rfl
    exact l.trans (ih.symm.trans h.symm)

theorem up_mod (p : Pass .up m) : m%16≠0 := by
  cases p <;> omega

/-- Strip an arbitrary initial odd run on both endpoints. -/
theorem run (j q : ℕ) (e : m+1=2^j*q) (p : Pass .up (3^j*q-1)) :
    Pass .up m := by
  induction j generalizing m q with
  | zero =>
    rw [pow_zero,one_mul] at e p
    rwa [show q-1=m by omega] at p
  | succ j ih =>
    rw [pow_succ',Nat.mul_assoc] at e
    obtain ⟨k,h⟩ : ∃ k, m=1+2*k := ⟨m/2,by omega⟩
    rw [h]
    apply Pass.odd
    apply ih (q:=3*q)
    · rw [show 2^j*(3*q)=3*(2^j*q) by ring]
      omega
    rw [show 3^j*(3*q)=3^(j+1)*q by ring]
    exact p

theorem odd_run (j q : ℕ) (e : m+1=2^j*q) (p : (3^j*q)%4=3) :
    Pass .up m := by
  apply run j q e
  rw [show 3^j*q-1=2+4*((3^j*q)/4) by omega]
  exact .close _

/-- A second unbounded descent with displacement measured from 2. -/
theorem lower_run (j q : ℕ) (p : Pass .down (2+3^j*q)) :
    Pass .down (2+4^j*q) := by
  induction j generalizing q with
  | zero => simpa only [pow_zero,one_mul] using p
  | succ j ih =>
    rw [pow_succ',Nat.mul_assoc]
    apply Pass.evenPair
    rw [show 3*(4^j*q)=4^j*(3*q) by ring]
    apply ih
    rw [show 3^j*(3*q)=3^(j+1)*q by ring]
    exact p

theorem one_more (i : Inv P) (t : ℕ) :
    Agree P .mid (2+2*t) ↔ Q P (1+t) := by
  have lo : P (2+2*t) ↔ P (1+t) :=
    meet i ⟨2,2⟩ ⟨1,1⟩ 1 t (by decide +kernel) rfl (by simp only [value];omega)
  have hi : P (right .mid (2+2*t)) ↔ P (9*(1+t)-1) :=
    meet i ⟨5,6⟩ ⟨8,9⟩ 1 t (by decide +kernel)
      (by simp only [right,value];omega) (by simp only [value];omega)
  exact iff_congr lo hi

theorem eightfold (i : Inv P) (t : ℕ) :
    Agree P .down (8+8*t) ↔ Q P (1+t) := by
  have lo : P (8+8*t) ↔ P (1+t) :=
    meet i ⟨8,8⟩ ⟨1,1⟩ 3 t (by decide +kernel) rfl (by simp only [value];omega)
  have hi : P (right .down (8+8*t)) ↔ P (9*(1+t)-1) :=
    meet i ⟨20,24⟩ ⟨8,9⟩ 3 t (by decide +kernel)
      (by simp only [right,value];omega) (by simp only [value];omega)
  exact iff_congr lo hi


/-- Both gates are direct images at the same parameter. Only the caller
needs a price equation. A discount on either helper preserves the proof. -/
inductive Chart : ℕ → Shape → ℕ → Prop where
  | r37 (t : ℕ) :
      Chart (8896099005586+5283615080448*t) .down (652305473+387420489*t)
  | r38 (t : ℕ) (cash : old (11101833147538+9393093476352*t)=L*(11101833147538+9393093476352*t)) :
      Chart (11101833147538+9393093476352*t) .up (152632628+129140163*t)
  | r39 (t : ℕ) (cash : old (14232864306322+9393093476352*t)=L*(14232864306322+9393093476352*t)) :
      Chart (14232864306322+9393093476352*t) .up (195679349+129140163*t)
  | r43 (t : ℕ) (cash : old (1517127820522642+760840571584512*t)=L*(1517127820522642+760840571584512*t)) :
      Chart (1517127820522642+760840571584512*t) .up (20858105429+10460353203*t)

theorem reduce {a : Shape} (i : Inv P) (z : Chart b a m) (l : Below old P b) :
    Q P b ↔ Agree P a m := by
  cases z with
  | r37 t =>
    have cash := Row314PromotionFamilies.original (.d29_17 t)
    have hi := edge ⟨5004055690642,2972033482752⟩ t (.ray29 t) (by decide +kernel) cash
      (by simp only [value];omega) P i l
    have lo := edge ⟨1112012375698,660451885056⟩ t (.ray17 t) (by decide +kernel) cash
      (by simp only [value];omega) P i l
    have a := labels i (show Match ⟨8896099005586,5283615080448⟩ ⟨5004055690642,2972033482752⟩ 28 24 by decide +kernel) t
    have b' := labels i
      (show Match (upper ⟨8896099005586,5283615080448⟩) (upper ⟨1112012375698,660451885056⟩) 28 25 by decide +kernel) t
    rw [upper_value ⟨8896099005586,5283615080448⟩ t (by decide +kernel)] at b'
    have gx := labels i
      (show Match (upper ⟨5004055690642,2972033482752⟩) ⟨1956916415,1162261467⟩ 24 0 by decide +kernel) t
    have gy := labels i (show Match ⟨1112012375698,660451885056⟩ ⟨652305473,387420489⟩ 25 0 by decide +kernel) t
    have eq := iff_congr (a.trans (hi.trans gx)) (b'.trans (lo.symm.trans gy))
    have e : right .down (652305473+387420489*t)=value ⟨1956916415,1162261467⟩ t := by
      simp only [right,value]
      omega
    unfold Agree
    rw [e]
    exact eq.trans iff_comm
  | r38 t cash =>
    have hi := edge ⟨6244781145490,5283615080448⟩ t (.ray31 t) (by decide +kernel) cash
      (by simp only [value];omega) P i l
    have lo := edge ⟨1387729143442,1174136684544⟩ t (.ray18 t) (by decide +kernel) cash
      (by simp only [value];omega) P i l
    have a := labels i (show Match ⟨11101833147538,9393093476352⟩ ⟨6244781145490,5283615080448⟩ 32 28 by decide +kernel) t
    have b' := labels i
      (show Match (upper ⟨11101833147538,9393093476352⟩) (upper ⟨1387729143442,1174136684544⟩) 32 29 by decide +kernel) t
    rw [upper_value ⟨11101833147538,9393093476352⟩ t (by decide +kernel)] at b'
    have gx := labels i
      (show Match (upper ⟨6244781145490,5283615080448⟩) ⟨152632628,129140163⟩ 28 0 by decide +kernel) t
    have gy := labels i (show Match ⟨1387729143442,1174136684544⟩ ⟨457897886,387420489⟩ 29 0 by decide +kernel) t
    have eq := iff_congr (a.trans (hi.trans gx)) (b'.trans (lo.symm.trans gy))
    have e : right .up (152632628+129140163*t)=value ⟨457897886,387420489⟩ t := by
      simp only [right,value]
      omega
    unfold Agree
    rw [e]
    exact eq
  | r39 t cash =>
    have hi := edge ⟨8005986172306,5283615080448⟩ t (.ray35 t) (by decide +kernel) cash
      (by simp only [value];omega) P i l
    have lo := edge ⟨1779108038290,1174136684544⟩ t (.ray23 t) (by decide +kernel) cash
      (by simp only [value];omega) P i l
    have a := labels i (show Match ⟨14232864306322,9393093476352⟩ ⟨8005986172306,5283615080448⟩ 32 28 by decide +kernel) t
    have b' := labels i
      (show Match (upper ⟨14232864306322,9393093476352⟩) (upper ⟨1779108038290,1174136684544⟩) 32 29 by decide +kernel) t
    rw [upper_value ⟨14232864306322,9393093476352⟩ t (by decide +kernel)] at b'
    have gx := labels i
      (show Match (upper ⟨8005986172306,5283615080448⟩) ⟨195679349,129140163⟩ 28 0 by decide +kernel) t
    have gy := labels i (show Match ⟨1779108038290,1174136684544⟩ ⟨587038049,387420489⟩ 29 0 by decide +kernel) t
    have eq := iff_congr (a.trans (hi.trans gx)) (b'.trans (lo.symm.trans gy))
    have e : right .up (195679349+129140163*t)=value ⟨587038049,387420489⟩ t := by
      simp only [right,value]
      omega
    unfold Agree
    rw [e]
    exact eq
  | r43 t cash =>
    have hi := edge ⟨853384399043986,427972821516288⟩ t (.ray42 t) (by decide +kernel) cash
      (by simp only [value];omega) P i l
    have lo := edge ⟨189640977565330,95105071448064⟩ t (.ray41 t) (by decide +kernel) cash
      (by simp only [value];omega) P i l
    have a := labels i (show Match ⟨1517127820522642,760840571584512⟩ ⟨853384399043986,427972821516288⟩ 32 28 by decide +kernel) t
    have b' := labels i
      (show Match (upper ⟨1517127820522642,760840571584512⟩) (upper ⟨189640977565330,95105071448064⟩) 32 29 by decide +kernel) t
    rw [upper_value ⟨1517127820522642,760840571584512⟩ t (by decide +kernel)] at b'
    have gx := labels i
      (show Match (upper ⟨853384399043986,427972821516288⟩) ⟨20858105429,10460353203⟩ 28 0 by decide +kernel) t
    have gy := labels i (show Match ⟨189640977565330,95105071448064⟩ ⟨62574316289,31381059609⟩ 29 0 by decide +kernel) t
    have eq := iff_congr (a.trans (hi.trans gx)) (b'.trans (lo.symm.trans gy))
    have e : right .up (20858105429+10460353203*t)=value ⟨62574316289,31381059609⟩ t := by
      simp only [right,value]
      omega
    unfold Agree
    rw [e]
    exact eq

def Closed (b : ℕ) := ∃ a m, Chart b a m ∧ Pass a m

theorem paid (i : Inv P) (z : Closed b) (l : Below old P b) : Q P b := by
  obtain ⟨_,_,w,p⟩ := z
  exact (reduce i w l).mpr (sound i p)

theorem original (i : Inv P) (z : Closed b) :
    Below Row314ResidualBuyerRank.rank P b → Q P b :=
  (Row314CriticalHead.step i b).mp (paid i z)

theorem excluded (z : Closed b) : ¬Active old b := by
  rintro ⟨_,P,i,l,bad⟩
  exact bad (paid i z l)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h, Row314CriticalHead.Head h → ¬Closed (parent h) → ¬Active old (parent h) := by
  rw [Row314CriticalHead.head_iff]
  refine ⟨fun h j v _ => h j v,?_⟩
  intro h j v a
  exact h j v (fun z => excluded z a) a

#print axioms sound
#print axioms up_mod
#print axioms run
#print axioms odd_run
#print axioms lower_run
#print axioms one_more
#print axioms eightfold
#print axioms reduce
#print axioms paid
#print axioms original
#print axioms excluded
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayTail
