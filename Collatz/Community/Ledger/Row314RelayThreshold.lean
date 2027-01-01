import Collatz.Community.Ledger.Row314RelayPrice
import Collatz.Community.Ledger.Row314RelayTail
import Collatz.Community.Ledger.Row314RelayExchange
import Collatz.Community.Ledger.Row314DirectRank
import Collatz.Community.Ledger.Row314FirstCut
import Collatz.Community.Ledger.Row314WideRank

namespace CollatzConjecture.Row314RelayThreshold
open Row314CriticalTransfer (Active Inv Valid Distinct)
open Row314CriticalOriginal (old original_distinct L)
open Row314CommonSparse (cost)
open Row314CommonRank (Below)
open Row314RelayMinimum (Best Minimal Test rank)
open Row314RelayPrice (Escape Band)
open Row314RelayCatalog (Left39)
open Row314RelayWindow (Clearance Side38)
open Row314RelayPermit
open Row314RecursiveTerminalRays (Ray)
open Row314CycleBlock (Match labels)
open Row314FloorTable (sub subst_value)
open ThreeHeightSixGateCertificates (Form value upper)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 70000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {W : ℕ → ℕ} {b c x k d : ℕ}

def Prior (W : ℕ → ℕ) (b : ℕ) :=
  ∀ P, Below W P b → Below old P b

theorem ordinary (b : ℕ) : Prior old b := fun _ h => h

theorem sparse (r : b%144≠10) : Prior cost b :=
  fun _ h => Row314CommonSparse.earlier (Row314CommonSparse.protected_at r) h

private theorem cross (i : Inv P) (p : Form) (t : ℕ) (u v : Form) (a d : ℕ)
    (m : Match (sub u p) v a d) :
    P (value u (value p t)) ↔ P (value v t) := by
  have e := labels i m t
  rw [subst_value] at e
  exact e

abbrev g18 : Form := ⟨9047558737810,22265110462464⟩
theorem gate18 : Permit g18 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.leaf (i:=2130) (f:=⟨79667023762,309237645312⟩) (by decide +kernel)))

abbrev next0 : Form := ⟨64174182858739,72301961339136⟩
theorem slot0 (t : ℕ) :
    Valid (value next0 t) ∧ 613014*value next0 t<value focus (value ⟨29084,32768⟩ t) := by
  change Valid (64174182858739+72301961339136*t) ∧ 613014*(64174182858739+72301961339136*t)<
    549639192458386+1352605460594688*(29084+32768*t)
  unfold Valid
  omega

theorem walk0 (t : ℕ) (i : Inv P) (pay : Access P (value ⟨29084,32768⟩ t))
    (q : Q P (value next0 t)) : Q P (value focus (value ⟨29084,32768⟩ t)) := by
  unfold Q at q
  rw [←upper_value next0 _ (by decide +kernel)] at q
  unfold Q
  rw [←upper_value focus _ (by decide +kernel)]
  exact (move i ⟨29084,32768⟩ t focus g25 51 47 (by decide +kernel)).trans (
    (pay gate25).trans (
    (move i ⟨29084,32768⟩ t (upper g25) (upper g6) 47 35 (by decide +kernel)).trans (
    (pay gate6).symm.trans (
    (cross i ⟨29084,32768⟩ t g6 next0 35 8 (by decide +kernel)).trans (
    q.trans (
    (cross i ⟨29084,32768⟩ t g3 (upper next0) 36 8 (by decide +kernel)).symm.trans (
    (pay gate3).trans (
    (move i ⟨29084,32768⟩ t (upper g3) g22 36 48 (by decide +kernel)).trans (
    (pay gate22).trans (
    (move i ⟨29084,32768⟩ t (upper g22) (upper focus) 48 51 (by decide +kernel))))))))))))

abbrev next1 : Form := ⟨892133544475414,1853020188851841⟩
theorem slot1 (t : ℕ) :
    Valid (value next1 t) ∧ 1530808*value next1 t<value focus (value ⟨1009670,2097152⟩ t) := by
  change Valid (892133544475414+1853020188851841*t) ∧ 1530808*(892133544475414+1853020188851841*t)<
    549639192458386+1352605460594688*(1009670+2097152*t)
  unfold Valid
  omega

theorem walk1 (t : ℕ) (i : Inv P) (pay : Access P (value ⟨1009670,2097152⟩ t))
    (q : Q P (value next1 t)) : Q P (value focus (value ⟨1009670,2097152⟩ t)) := by
  unfold Q at q
  rw [←upper_value next1 _ (by decide +kernel)] at q
  unfold Q
  rw [←upper_value focus _ (by decide +kernel)]
  exact (move i ⟨1009670,2097152⟩ t focus g25 57 53 (by decide +kernel)).trans (
    (pay gate25).trans (
    (move i ⟨1009670,2097152⟩ t (upper g25) (upper g6) 53 41 (by decide +kernel)).trans (
    (pay gate6).symm.trans (
    (move i ⟨1009670,2097152⟩ t g6 g18 41 59 (by decide +kernel)).trans (
    (pay gate18).trans (
    (cross i ⟨1009670,2097152⟩ t (upper g18) (upper next1) 59 0 (by decide +kernel)).trans (
    q.symm.trans (
    (cross i ⟨1009670,2097152⟩ t g16 next1 56 0 (by decide +kernel)).symm.trans (
    (pay gate16).trans (
    (move i ⟨1009670,2097152⟩ t (upper g16) g3 56 42 (by decide +kernel)).trans (
    (pay gate3).trans (
    (move i ⟨1009670,2097152⟩ t (upper g3) g22 42 54 (by decide +kernel)).trans (
    (pay gate22).trans (
    (move i ⟨1009670,2097152⟩ t (upper g22) (upper focus) 54 57 (by decide +kernel))))))))))))))))

abbrev next2 : Form := ⟨1168961733524071,4627325525704704⟩
theorem slot2 (t : ℕ) :
    Valid (value next2 t) ∧ 2452059*value next2 t<value focus (value ⟨2119142,8388608⟩ t) := by
  change Valid (1168961733524071+4627325525704704*t) ∧ 2452059*(1168961733524071+4627325525704704*t)<
    549639192458386+1352605460594688*(2119142+8388608*t)
  unfold Valid
  omega

theorem walk2 (t : ℕ) (i : Inv P) (pay : Access P (value ⟨2119142,8388608⟩ t))
    (q : Q P (value next2 t)) : Q P (value focus (value ⟨2119142,8388608⟩ t)) := by
  unfold Q at q
  rw [←upper_value next2 _ (by decide +kernel)] at q
  unfold Q
  rw [←upper_value focus _ (by decide +kernel)]
  exact (move i ⟨2119142,8388608⟩ t focus g25 59 55 (by decide +kernel)).trans (
    (pay gate25).trans (
    (move i ⟨2119142,8388608⟩ t (upper g25) (upper g6) 55 43 (by decide +kernel)).trans (
    (pay gate6).symm.trans (
    (move i ⟨2119142,8388608⟩ t g6 (upper g10) 43 53 (by decide +kernel)).trans (
    (pay gate10).symm.trans (
    (cross i ⟨2119142,8388608⟩ t g10 next2 53 14 (by decide +kernel)).trans (
    q.trans (
    (cross i ⟨2119142,8388608⟩ t g22 (upper next2) 56 14 (by decide +kernel)).symm.trans (
    (pay gate22).trans (
    (move i ⟨2119142,8388608⟩ t (upper g22) (upper focus) 56 59 (by decide +kernel))))))))))))


/-- Bounds for the *single* smallest valid replacement, not separate
bounds for the two orbit endpoints. -/
def Rates (k b x : ℕ) :=
  613014*x<b ∧
  (k%2097152=1009670 → 1530808*x<b) ∧
  (k%8388608=2119142 → 2452059*x<b)

theorem cut39 (p : Prior W (value focus k)) (e : Best W (value focus k) x)
    (a : Clearance k) (r : Left39 k) : Rates k (value focus k) x := by
  rcases r with r|r|r
  · obtain ⟨t,rfl⟩ : ∃ t, k=value ⟨29084,32768⟩ t :=
      ⟨k/32768,by change k=29084+32768*(k/32768);omega⟩
    have m := e.2.2.2 _ (slot0 t).1 (fun _ i l => walk0 t i (a _ (p _ l)))
    have u := (slot0 t).2
    unfold Rates
    simp only [value] at u m ⊢
    omega
  · obtain ⟨t,rfl⟩ : ∃ t, k=value ⟨1009670,2097152⟩ t :=
      ⟨k/2097152,by change k=1009670+2097152*(k/2097152);omega⟩
    have m := e.2.2.2 _ (slot1 t).1 (fun _ i l => walk1 t i (a _ (p _ l)))
    have u := (slot1 t).2
    unfold Rates
    simp only [value] at u m ⊢
    omega
  obtain ⟨t,rfl⟩ : ∃ t, k=value ⟨2119142,8388608⟩ t :=
    ⟨k/8388608,by change k=2119142+8388608*(k/8388608);omega⟩
  have m := e.2.2.2 _ (slot2 t).1 (fun _ i l => walk2 t i (a _ (p _ l)))
  have u := (slot2 t).2
  unfold Rates
  simp only [value] at u m ⊢
  omega

theorem scheduled (p : Prior W b) (e : Best W b x) (a : Escape b) :
    Side38 b ∨ ∃ k, b=value focus k ∧ Left39 k ∧ Rates k b x := by
  rcases Row314RelayWindow.affordable a with h|⟨_,k,rfl,r,v⟩
  · exact .inl h.1
  exact .inr ⟨k,rfl,r,cut39 p e v r⟩

theorem clamp (e : Best W b x) (line : Band b) : 31*x<b := by
  obtain ⟨t,eq⟩ : ∃ t, b=value Row314RelayDirect.axis t := by
    rcases line with ⟨j,ej⟩|⟨j,ej⟩
    · exact ⟨287+243*j,by change b=7932621970+38654705664*(287+243*j);omega⟩
    exact ⟨368+243*j,by change b=7932621970+38654705664*(368+243*j);omega⟩
  subst b
  exact Row314RelayDirect.limit t e

theorem sparse_window (e : Best cost b x) (line : Band b) :
    31*x<b ∧ (Side38 b ∨ ∃ k, b=value focus k ∧ Left39 k ∧ Rates k b x) := by
  have p := sparse (b:=b) (by rcases line with ⟨j,eq⟩|⟨j,eq⟩ <;> omega)
  exact ⟨clamp e line,scheduled p e (Row314RelayPrice.actual e.1 line)⟩

open Row314RelayTail (Chart Agree Shape reduce)

theorem small37 (t : ℕ) (i : Inv P) (q : Q P (7330159702+4353564672*t)) :
    Agree P .down (652305473+387420489*t) := by
  have l := labels i
    (show Match ⟨7330159702,4353564672⟩ ⟨652305473,387420489⟩ 13 0 by decide +kernel) t
  have u := labels i
    (show Match (upper ⟨7330159702,4353564672⟩) ⟨1956916415,1162261467⟩ 13 0 by decide +kernel) t
  rw [upper_value ⟨7330159702,4353564672⟩ t (by decide +kernel)] at u
  have r : Row314RelayTail.right .down (652305473+387420489*t)=1956916415+1162261467*t := by
    simp only [Row314RelayTail.right]
    omega
  unfold Agree
  rw [r]
  exact l.symm.trans (q.trans u)

theorem original37 (t : ℕ) (e : Best old (8896099005586+5283615080448*t) x) :
    1213*x < 8896099005586+5283615080448*t := by
  have h := e.2.2.2 (7330159702+4353564672*t) (by unfold Valid;omega)
    (fun _ i l q => (reduce i (.r37 t) l).mpr (small37 t i q))
  omega

theorem small (j : ℕ) (i : Inv P) (q : Q P (160798159+45349632*j)) :
    Agree P .up (152632628+43046721*j) := by
  have l := labels i
    (show Match ⟨160798159,45349632⟩ ⟨457897886,129140163⟩ 8 0 by decide +kernel) j
  have u := labels i
    (show Match (upper ⟨160798159,45349632⟩) ⟨152632628,43046721⟩ 8 0 by decide +kernel) j
  rw [upper_value ⟨160798159,45349632⟩ j (by decide +kernel)] at u
  have r : Row314RelayTail.right .up (152632628+43046721*j)=457897886+129140163*j := by
    simp only [Row314RelayTail.right]
    omega
  unfold Agree
  rw [r]
  exact (l.symm.trans (q.trans u)).symm

theorem uniform (j : ℕ) (p : Prior W b) (e : Best W b x)
    (z : Chart b .up (152632628+43046721*j)) :
    x≤160798159+45349632*j := by
  apply e.2.2.2 _ (by unfold Valid;omega)
  exact fun _ i l q => (reduce i z (p _ l)).mpr (small j i q)

theorem full38 (t : ℕ) (p : Prior W (11101833147538+9393093476352*t))
    (e : Best W (11101833147538+9393093476352*t) x)
    (cash : old (11101833147538+9393093476352*t)=L*(11101833147538+9393093476352*t)) :
    69042*x < 11101833147538+9393093476352*t := by
  have u := uniform (3*t) p e
    (by rw [show 152632628+43046721*(3*t)=152632628+129140163*t by omega]
        exact .r38 t cash)
  omega

theorem full39 (t : ℕ) (p : Prior W (14232864306322+9393093476352*t))
    (e : Best W (14232864306322+9393093476352*t) x)
    (cash : old (14232864306322+9393093476352*t)=L*(14232864306322+9393093476352*t)) :
    69042*x < 14232864306322+9393093476352*t := by
  have u := uniform (1+3*t) p e
    (by rw [show 152632628+43046721*(1+3*t)=195679349+129140163*t by omega]
        exact .r39 t cash)
  omega

theorem full43 (t : ℕ) (e : Best old (1517127820522642+760840571584512*t) x) :
    69042*x < 1517127820522642+760840571584512*t := by
  have u := uniform (481+243*t) (ordinary _) e
    (by rw [show 152632628+43046721*(481+243*t)=20858105429+10460353203*t by omega]
        exact .r43 t (Row314RelayPrice.price43 t))
  omega

theorem original_window (e : Best old b x) (line : Band b) :
    31*x<b ∧ ((old b=L*b ∧ 69042*x<b) ∨
      (old b=b ∧ (Side38 b ∨ ∃ k, b=value focus k ∧ Left39 k ∧ Rates k b x))) := by
  refine ⟨clamp e line,?_⟩
  obtain ⟨_,P,i,l,no⟩ := e.1
  rcases Row314RelayPrice.split_price i l no line with f|hit
  · have cash := (Row314DirectRelays.data f).2.2.1
    refine .inl ⟨cash,?_⟩
    rcases line with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact full38 t (ordinary _) e cash
    exact full39 t (ordinary _) e cash
  exact .inr ⟨hit.1,scheduled (ordinary _) e hit⟩

theorem precise39 (e : Best old (14232864306322+9393093476352*k) x) :
    69042*x < 14232864306322+9393093476352*k ∧
    (old (14232864306322+9393093476352*k)=14232864306322+9393093476352*k →
       613014*x < 14232864306322+9393093476352*k) := by
  rcases (original_window e (.inr ⟨k,rfl⟩)).2 with ⟨q,u⟩|⟨_,⟨_,h⟩|⟨j,_,_,t⟩⟩
  · exact ⟨u,fun l => (Row314CriticalOriginal.cannot_mix
      (x:=14232864306322+9393093476352*k) (by omega) (l.symm.trans q)).elim⟩
  · omega
  have v := t.1
  exact ⟨by omega,fun _ => v⟩

theorem precise39_sparse (e : Best cost (14232864306322+9393093476352*k) x) :
    613014*x < 14232864306322+9393093476352*k := by
  rcases (sparse_window e (.inr ⟨k,rfl⟩)).2 with ⟨_,h⟩|⟨j,_,_,t⟩
  · omega
  exact t.1

def Need (x : ℕ) := Row314RelayDirect.Source old x ∧
  ∃ b, Best old b x ∧ Row314CommonSparse.Guarded b ∧
    (Band b → 31*x<b) ∧ (Band b → ¬Side38 b → 69042*x<b) ∧
    (Band b → ¬Side38 b → old b=b → 613014*x<b) ∧
    (∀ t, b=8896099005586+5283615080448*t → 1213*x<b)

theorem need (a : Active (rank old) x) : Need x := by
  obtain ⟨b,e,_⟩ := Row314RelayMinimum.unique original_distinct a
  refine ⟨Row314RelayDirect.source original_distinct a,b,e,
    Row314CommonSparse.guarded e.1,clamp e,?_,?_,?_⟩
  · intro w off
    rcases (original_window e w).2 with ⟨_,h⟩|⟨_,opt|⟨_,_,_,u⟩⟩
    · exact h
    · exact (off opt).elim
    have h := u.1
    omega
  · intro w off low
    rcases (original_window e w).2 with ⟨q,_⟩|⟨_,opt|⟨_,_,_,u⟩⟩
    · exact (Row314CriticalOriginal.cannot_mix (Row314CriticalOriginal.two_original e.1).1
        (low.symm.trans q)).elim
    · exact (off opt).elim
    exact u.1
  rintro t rfl
  exact original37 t e

def SparseNeed (x : ℕ) := Row314RelayDirect.Source cost x ∧
  ∃ b, Best cost b x ∧ Row314RelayPrice.Remaining b ∧ Row314RelayValuation.Untested b ∧
    (Band b → 31*x<b ∧ (Side38 b ∨ ∃ k, b=value focus k ∧ Left39 k ∧ Rates k b x))

theorem sparse_need (a : Active (rank cost) x) : SparseNeed x := by
  obtain ⟨b,e,_⟩ := Row314RelayMinimum.unique Row314CommonSparse.distinct a
  refine ⟨Row314RelayDirect.source Row314CommonSparse.distinct a,b,e,
    Row314RelayPrice.remaining e.1,?_,sparse_window e⟩
  rintro k rfl d
  obtain ⟨_,P,i,l,no⟩ := e.1
  exact no (Row314RelayValuation.paid d P i l)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining (rank old) Need :=
  Row314FirstMeet.criterion (fun _ a => need a)

theorem sparse_open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining (rank cost) SparseNeed :=
  Row314FirstMeet.criterion (fun _ a => sparse_need a)

#print axioms slot0
#print axioms slot1
#print axioms slot2
#print axioms walk0
#print axioms walk1
#print axioms walk2
#print axioms cut39
#print axioms scheduled
#print axioms clamp
#print axioms sparse_window
#print axioms original37
#print axioms full38
#print axioms full39
#print axioms full43
#print axioms original_window
#print axioms precise39
#print axioms precise39_sparse
#print axioms need
#print axioms sparse_need
#print axioms open_steps_iff
#print axioms sparse_open_steps_iff
end CollatzConjecture.Row314RelayThreshold

namespace CollatzConjecture.Row314RelayAtlas
open Row314CriticalTransfer (Valid Active Inv Distinct)
open Row314CommonRank (Below)
open Row314RelayMinimum (Best rank)
open Row314RelayDirect (Lower exclusion)
open Row314CycleBlock (Match labels)
open Row314RepriceLower (DirectImages)
open ThreeHeightSixGateCertificates (Form value upper)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 110000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 8192

variable {W : ℕ → ℕ} {b x g : ℕ}

def Step (b g : ℕ) : Prop :=
  1≤g ∧ ∃ c, Valid c ∧ g*c<b ∧ ∀ P, Row314CriticalTransfer.Inv P → (Q P b ↔ Q P c)

theorem lower (s : Step b g) : Lower b := by
  obtain ⟨p,c,v,lt,h⟩ := s
  exact ⟨c,v,(Nat.le_mul_of_pos_left c p).trans_lt lt,h⟩

theorem smaller (s : Step b g) (best : Best W b x) : g*x < b := by
  obtain ⟨_,c,v,lt,h⟩ := s
  have t := best.2.2.2 _ v (fun _ i _ => (h _ i).mpr)
  exact (Nat.mul_le_mul_left g t).trans_lt lt

theorem block (f y : Form) (g i j t : ℕ)
    (p : 0<f.constant ∧ 0<y.constant ∧ y.constant%9=1 ∧ y.slope%9=0 ∧ 1≤g ∧
      g*y.constant < f.constant ∧ g*y.slope ≤ f.slope)
    (ok : (Match f y i j ∧ Match (upper f) (upper y) i j) ∨
          (Match f (upper y) i j ∧ Match (upper f) y i j)) : Step (value f t) g := by
  obtain ⟨fx,yx,c,r,u,lt,le⟩ := p
  refine ⟨u,value y t,⟨?_,?_⟩,?_,?_⟩
  · unfold value
    omega
  · rw [value,Nat.add_mod,Nat.mul_mod y.slope,r,zero_mul,Nat.zero_mod,add_zero,
      Nat.mod_mod,c]
  · rw [value,value,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le)
  intro P h
  rcases ok with ⟨a,z⟩|⟨a,z⟩
  · have x := labels h a t
    have w := labels h z t
    rw [upper_value f t fx,upper_value y t yx] at w
    exact iff_congr x w
  have x := labels h a t
  have w := labels h z t
  rw [upper_value y t yx] at x
  rw [upper_value f t fx] at w
  exact (iff_congr x w).trans iff_comm

theorem batch4 (t : ℕ) : Step (value ⟨255150226,4831838208⟩ t) 42 := by
  exact block ⟨255150226,4831838208⟩ ⟨5980078,113246208⟩ 42 29 22 t (by decide +kernel)
    (.inr (by decide +kernel))

theorem batch8 (t : ℕ) : Step (value ⟨17622580690,77309411328⟩ t) 101 := by
  exact block ⟨17622580690,77309411328⟩ ⟨174246706,764411904⟩ 101 33 20 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch9 (t : ℕ) : Step (value ⟨59435141266,77309411328⟩ t) 239 := by
  exact block ⟨59435141266,77309411328⟩ ⟨247926052,322486272⟩ 239 33 14 t (by decide +kernel)
    (.inr (by decide +kernel))

theorem batch10 (t : ℕ) : Step (value ⟨76846745746,77309411328⟩ t) 1515 := by
  exact block ⟨76846745746,77309411328⟩ ⟨50713012,51018336⟩ 1515 33 5 t (by decide +kernel)
    (.inr (by decide +kernel))

theorem batch11 (t : ℕ) : Step (value ⟨7109557714,154618822656⟩ t) 14 := by
  exact block ⟨7109557714,154618822656⟩ ⟨499890772,10871635968⟩ 14 34 27 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch12 (t : ℕ) : Step (value ⟨9992785042,10871635968⟩ t) 4 := by
  exact block ⟨9992785042,10871635968⟩ ⟨2220618916,2415919104⟩ 4 27 28 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch19 (t : ℕ) : Step (value ⟨60391499410,154618822656⟩ t) 910 := by
  exact block ⟨60391499410,154618822656⟩ ⟨66348082,169869312⟩ 910 34 21 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch20 (t : ℕ) : Step (value ⟨79775475346,154618822656⟩ t) 910 := by
  exact block ⟨79775475346,154618822656⟩ ⟨87643954,169869312⟩ 910 34 21 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch24 (t : ℕ) : Step (value ⟨78535824274,154618822656⟩ t) 3 := by
  exact block ⟨78535824274,154618822656⟩ ⟨22088200546,43486543872⟩ 3 34 29 t (by decide +kernel)
    (.inr (by decide +kernel))

theorem batch29 (t : ℕ) : Step (value ⟨1744190866,12230590464⟩ t) 5 := by
  exact block ⟨1744190866,12230590464⟩ ⟨344531512,2415919104⟩ 5 24 28 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch30 (t : ℕ) : Step (value ⟨91112231314,173946175488⟩ t) 36 := by
  exact block ⟨91112231314,173946175488⟩ ⟨2530895311,4831838208⟩ 36 31 29 t (by decide +kernel)
    (.inr (by decide +kernel))

theorem batch31 (t : ℕ) : Step (value ⟨178408275346,195689447424⟩ t) 10 := by
  exact block ⟨178408275346,195689447424⟩ ⟨17620570396,19327352832⟩ 10 28 31 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch37 (t : ℕ) : Step (value ⟨684864658,2415919104⟩ t) 11 := by
  exact block ⟨684864658,2415919104⟩ ⟨60945598,214990848⟩ 11 28 15 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch38 (t : ℕ) : Step (value ⟨7932621970,38654705664⟩ t) 31 := by
  exact block ⟨7932621970,38654705664⟩ ⟨251276527,1224440064⟩ 31 32 8 t (by decide +kernel)
    (.inl (by decide +kernel))

theorem batch40 (t : ℕ) : Step (value ⟨4130631442,9663676416⟩ t) 1515 := by
  exact block ⟨4130631442,9663676416⟩ ⟨2725903,6377292⟩ 1515 30 2 t (by decide +kernel)
    (.inl (by decide +kernel))

inductive Other : ℕ → Prop where
  | ray0 (t : ℕ) : Other (169400530+143327232*t)
  | ray1 (t : ℕ) : Other (217176274+143327232*t)
  | ray2 (t : ℕ) : Other (301156498+254803968*t)
  | ray3 (t : ℕ) : Other (386091154+254803968*t)
  | ray5 (t : ℕ) : Other (5144340754+2579890176*t)
  | ray6 (t : ℕ) : Other (23149533394+11609505792*t)
  | ray7 (t : ℕ) : Other (41154726034+20639121408*t)
  | ray13 (t : ℕ) : Other (200822465746+173946175488*t)
  | ray14 (t : ℕ) : Other (280554874066+173946175488*t)
  | ray15 (t : ℕ) : Other (357017716882+309237645312*t)
  | ray16 (t : ℕ) : Other (498764220562+309237645312*t)
  | ray17 (t : ℕ) : Other (1112012375698+660451885056*t)
  | ray18 (t : ℕ) : Other (1387729143442+1174136684544*t)
  | ray23 (t : ℕ) : Other (1779108038290+1174136684544*t)
  | ray41 (t : ℕ) : Other (189640977565330+95105071448064*t)

theorem split (p : DirectImages b) : (∃ g, Step b g) ∨ Other b := by
  cases p with
  | ray0 t => exact .inr (.ray0 t)
  | ray1 t => exact .inr (.ray1 t)
  | ray2 t => exact .inr (.ray2 t)
  | ray3 t => exact .inr (.ray3 t)
  | ray4 t =>
    left
    refine ⟨42,?_⟩
    have e : 5086988434+4831838208*t=value ⟨255150226,4831838208⟩ (1+1*t) := by
      change 5086988434+4831838208*t=255150226+4831838208*(1+1*t)
      omega
    rw [e]
    exact batch4 _
  | ray5 t => exact .inr (.ray5 t)
  | ray6 t => exact .inr (.ray6 t)
  | ray7 t => exact .inr (.ray7 t)
  | ray8 t =>
    left
    refine ⟨101,?_⟩
    have e : 94931992018+77309411328*t=value ⟨17622580690,77309411328⟩ (1+1*t) := by
      change 94931992018+77309411328*t=17622580690+77309411328*(1+1*t)
      omega
    rw [e]
    exact batch8 _
  | ray9 t =>
    left
    refine ⟨239,?_⟩
    have e : 136744552594+77309411328*t=value ⟨59435141266,77309411328⟩ (1+1*t) := by
      change 136744552594+77309411328*t=59435141266+77309411328*(1+1*t)
      omega
    rw [e]
    exact batch9 _
  | ray10 t =>
    left
    refine ⟨1515,?_⟩
    have e : 154156157074+77309411328*t=value ⟨76846745746,77309411328⟩ (1+1*t) := by
      change 154156157074+77309411328*t=76846745746+77309411328*(1+1*t)
      omega
    rw [e]
    exact batch10 _
  | ray11 t =>
    left
    refine ⟨14,?_⟩
    have e : 161728380370+154618822656*t=value ⟨7109557714,154618822656⟩ (1+1*t) := by
      change 161728380370+154618822656*t=7109557714+154618822656*(1+1*t)
      omega
    rw [e]
    exact batch11 _
  | ray12 t =>
    left
    refine ⟨4,?_⟩
    have e : 173067324562+97844723712*t=value ⟨9992785042,10871635968⟩ (15+9*t) := by
      change 173067324562+97844723712*t=9992785042+10871635968*(15+9*t)
      omega
    rw [e]
    exact batch12 _
  | ray13 t => exact .inr (.ray13 t)
  | ray14 t => exact .inr (.ray14 t)
  | ray15 t => exact .inr (.ray15 t)
  | ray16 t => exact .inr (.ray16 t)
  | ray17 t => exact .inr (.ray17 t)
  | ray18 t => exact .inr (.ray18 t)
  | ray19 t =>
    left
    refine ⟨910,?_⟩
    have e : 1451960903314+1391569403904*t=value ⟨60391499410,154618822656⟩ (9+9*t) := by
      change 1451960903314+1391569403904*t=60391499410+154618822656*(9+9*t)
      omega
    rw [e]
    exact batch19 _
  | ray20 t =>
    left
    refine ⟨910,?_⟩
    have e : 1471344879250+1391569403904*t=value ⟨79775475346,154618822656⟩ (9+9*t) := by
      change 1471344879250+1391569403904*t=79775475346+154618822656*(9+9*t)
      omega
    rw [e]
    exact batch20 _
  | ray21 t =>
    left
    refine ⟨910,?_⟩
    have e : 1625963701906+1391569403904*t=value ⟨79775475346,154618822656⟩ (10+9*t) := by
      change 1625963701906+1391569403904*t=79775475346+154618822656*(10+9*t)
      omega
    rw [e]
    exact batch20 _
  | ray22 t =>
    left
    refine ⟨910,?_⟩
    have e : 1761198548626+1391569403904*t=value ⟨60391499410,154618822656⟩ (11+9*t) := by
      change 1761198548626+1391569403904*t=60391499410+154618822656*(11+9*t)
      omega
    rw [e]
    exact batch19 _
  | ray23 t => exact .inr (.ray23 t)
  | ray24 t =>
    left
    refine ⟨3,?_⟩
    have e : 1779342873490+1391569403904*t=value ⟨78535824274,154618822656⟩ (11+9*t) := by
      change 1779342873490+1391569403904*t=78535824274+154618822656*(11+9*t)
      omega
    rw [e]
    exact batch24 _
  | ray25 t =>
    left
    refine ⟨910,?_⟩
    have e : 2089820169874+1391569403904*t=value ⟨79775475346,154618822656⟩ (13+9*t) := by
      change 2089820169874+1391569403904*t=79775475346+154618822656*(13+9*t)
      omega
    rw [e]
    exact batch20 _
  | ray26 t =>
    left
    refine ⟨910,?_⟩
    have e : 2225055016594+1391569403904*t=value ⟨60391499410,154618822656⟩ (14+9*t) := by
      change 2225055016594+1391569403904*t=60391499410+154618822656*(14+9*t)
      omega
    rw [e]
    exact batch19 _
  | ray27 t =>
    left
    refine ⟨910,?_⟩
    have e : 2379673839250+1391569403904*t=value ⟨60391499410,154618822656⟩ (15+9*t) := by
      change 2379673839250+1391569403904*t=60391499410+154618822656*(15+9*t)
      omega
    rw [e]
    exact batch19 _
  | ray28 t =>
    left
    refine ⟨910,?_⟩
    have e : 2399057815186+1391569403904*t=value ⟨79775475346,154618822656⟩ (15+9*t) := by
      change 2399057815186+1391569403904*t=79775475346+154618822656*(15+9*t)
      omega
    rw [e]
    exact batch20 _
  | ray29 t =>
    left
    refine ⟨5,?_⟩
    have e : 5004055690642+2972033482752*t=value ⟨1744190866,12230590464⟩ (409+243*t) := by
      change 5004055690642+2972033482752*t=1744190866+12230590464*(409+243*t)
      omega
    rw [e]
    exact batch29 _
  | ray30 t =>
    left
    refine ⟨36,?_⟩
    have e : 6005282197906+4696546738176*t=value ⟨91112231314,173946175488⟩ (34+27*t) := by
      change 6005282197906+4696546738176*t=91112231314+173946175488*(34+27*t)
      omega
    rw [e]
    exact batch30 _
  | ray31 t =>
    left
    refine ⟨10,?_⟩
    have e : 6244781145490+5283615080448*t=value ⟨178408275346,195689447424⟩ (31+27*t) := by
      change 6244781145490+5283615080448*t=178408275346+195689447424*(31+27*t)
      omega
    rw [e]
    exact batch31 _
  | ray32 t =>
    left
    refine ⟨910,?_⟩
    have e : 6728384849554+4174708211712*t=value ⟨79775475346,154618822656⟩ (43+27*t) := by
      change 6728384849554+4174708211712*t=79775475346+154618822656*(43+27*t)
      omega
    rw [e]
    exact batch20 _
  | ray33 t =>
    left
    refine ⟨910,?_⟩
    have e : 7346860140178+4174708211712*t=value ⟨79775475346,154618822656⟩ (47+27*t) := by
      change 7346860140178+4174708211712*t=79775475346+154618822656*(47+27*t)
      omega
    rw [e]
    exact batch20 _
  | ray34 t =>
    left
    refine ⟨910,?_⟩
    have e : 7482094986898+4174708211712*t=value ⟨60391499410,154618822656⟩ (48+27*t) := by
      change 7482094986898+4174708211712*t=60391499410+154618822656*(48+27*t)
      omega
    rw [e]
    exact batch19 _
  | ray35 t =>
    left
    refine ⟨10,?_⟩
    have e : 8005986172306+5283615080448*t=value ⟨178408275346,195689447424⟩ (40+27*t) := by
      change 8005986172306+5283615080448*t=178408275346+195689447424*(40+27*t)
      omega
    rw [e]
    exact batch31 _
  | ray36 t =>
    left
    refine ⟨910,?_⟩
    have e : 8100570277522+4174708211712*t=value ⟨60391499410,154618822656⟩ (52+27*t) := by
      change 8100570277522+4174708211712*t=60391499410+154618822656*(52+27*t)
      omega
    rw [e]
    exact batch19 _
  | ray37 t =>
    left
    refine ⟨11,?_⟩
    have e : 8896099005586+5283615080448*t=value ⟨684864658,2415919104⟩ (3682+2187*t) := by
      change 8896099005586+5283615080448*t=684864658+2415919104*(3682+2187*t)
      omega
    rw [e]
    exact batch37 _
  | ray38 t =>
    left
    refine ⟨31,?_⟩
    have e : 11101833147538+9393093476352*t=value ⟨7932621970,38654705664⟩ (287+243*t) := by
      change 11101833147538+9393093476352*t=7932621970+38654705664*(287+243*t)
      omega
    rw [e]
    exact batch38 _
  | ray39 t =>
    left
    refine ⟨31,?_⟩
    have e : 14232864306322+9393093476352*t=value ⟨7932621970,38654705664⟩ (368+243*t) := by
      change 14232864306322+9393093476352*t=7932621970+38654705664*(368+243*t)
      omega
    rw [e]
    exact batch38 _
  | ray40 t =>
    left
    refine ⟨1515,?_⟩
    have e : 27023769890578+21134460321792*t=value ⟨4130631442,9663676416⟩ (2796+2187*t) := by
      change 27023769890578+21134460321792*t=4130631442+9663676416*(2796+2187*t)
      omega
    rw [e]
    exact batch40 _
  | ray41 t => exact .inr (.ray41 t)
  | ray42 t =>
    left
    refine ⟨10,?_⟩
    have e : 853384399043986+427972821516288*t=value ⟨178408275346,195689447424⟩ (4360+2187*t) := by
      change 853384399043986+427972821516288*t=178408275346+195689447424*(4360+2187*t)
      omega
    rw [e]
    exact batch31 _
  | ray43 t =>
    left
    refine ⟨31,?_⟩
    have e : 1517127820522642+760840571584512*t=value ⟨7932621970,38654705664⟩ (39248+19683*t) := by
      change 1517127820522642+760840571584512*t=7932621970+38654705664*(39248+19683*t)
      omega
    rw [e]
    exact batch38 _

#print axioms batch4
#print axioms batch8
#print axioms batch9
#print axioms batch10
#print axioms batch11
#print axioms batch12
#print axioms batch19
#print axioms batch20
#print axioms batch24
#print axioms batch29
#print axioms batch30
#print axioms batch31
#print axioms batch37
#print axioms batch38
#print axioms batch40

theorem still (v : Distinct W) (a : Active (rank W) x) (p : DirectImages x) :
    Other x := by
  rcases split p with ⟨g,s⟩|u
  · exact (exclusion v (lower s) a).elim
  exact u

def Need (W : ℕ → ℕ) (x : ℕ) :=
  Row314RelayDirect.Source W x ∧ (DirectImages x → Other x) ∧
    ∀ b, Best W b x → ∀ g, Step b g → g*x<b

theorem needed (s : Distinct W) (a : Active (rank W) x) : Need W x :=
  ⟨Row314RelayDirect.source s a,still s a,fun _ e _ h => smaller h e⟩

theorem open_steps_iff (s : Distinct W) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314FirstMeet.Remaining (rank W) (Need W) :=
  Row314FirstMeet.criterion (fun _ a => needed s a)

#print axioms lower
#print axioms smaller
#print axioms block
#print axioms split
#print axioms still
#print axioms needed
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayAtlas

namespace CollatzConjecture.Row314RelayNatural
open Row314CriticalTransfer (Valid Distinct Active Link Inv exists_link)
open Row314CommonRank (Below)
open Row314FirstMeet (Earlier Initial)
open Row314RelayMinimum (Best rank)
open Row314DirectPaths (path Ready safe fifth)
open Row314RepriceLower (DirectImages)
open Row314CriticalOriginal (old original_distinct)
open Row314CommonSparse (cost)
open Row314RelayPrice (Band)
open Row314CycleBlock (Match labels)
open Row314OrbitSource (Orbit)
open ThreeHeightSixGateCertificates (Form value upper)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 8192

abbrev physical (x : ℕ) := x

variable {W : ℕ → ℕ} {x b d y t : ℕ} {P : ℕ → Prop}

theorem distinct : Distinct physical := by
  intro _ _ _ _ eq
  exact eq

/-- Every active comparison lies above the least physical nonmeeting,
even if its own rank bears no relation to physical size. -/
theorem first_le (a : Initial physical x) (q : Active W y) : x≤y := by
  obtain ⟨v,P,i,l,no⟩ := q
  exact le_of_not_gt (fun h => no ((a.2.1 y v h).labels i))

theorem at_link (a : Initial physical x) (m : Link physical x W b) : Best W b x := by
  refine ⟨m.flip.active,a.1,?_,?_⟩
  · exact fun _ i l => (m.agreement i (a.2.1.below i) l).mp
  intro c v h
  obtain ⟨P,i,_,l,no⟩ := m.separated
  by_contra! lt
  exact no ((m.agreement i (a.2.1.below i) l).mpr (h P i l ((a.2.1 c v lt).labels i)))

theorem match_iff (s : Distinct W) (a : Initial physical x) :
    Link physical x W b ↔ Best W b x := by
  refine ⟨at_link a,fun e => ?_⟩
  obtain ⟨z,t,_⟩ := exists_link a.active s
  have eq := Row314RelayMinimum.Best.identifies s (at_link a t) e
  subst z
  exact t

theorem paired (s : Distinct W) (a : Initial physical x) :
    ∃! b, Best W b x := by
  obtain ⟨b,e,_⟩ := exists_link a.active s
  exact ⟨b,at_link a e,fun _ h => Row314RelayMinimum.Best.identifies s h (at_link a e)⟩

theorem every (s : Distinct W) (a : Initial physical x) : Active (rank W) x := by
  obtain ⟨b,e,_⟩ := paired s a
  exact (Row314RelayMinimum.active_iff s).mpr ⟨b,e⟩

theorem minimum_iff (s : Distinct W) :
    Initial physical x ↔ Active (rank W) x ∧ ∀ y, Active (rank W) y → x≤y := by
  refine ⟨fun a => ⟨every s a,fun _ u => first_le a u⟩,?_⟩
  rintro ⟨a,l⟩
  obtain ⟨v,P,i,_,no⟩ := a
  have bad : ¬Orbit x (9*x-1) := fun h => no (h.labels i)
  have ex : ∃ d, Valid d ∧ ¬Orbit d (9*d-1) := ⟨x,v,bad⟩
  classical
  obtain ⟨u,g⟩ := Nat.find_spec ex
  have j : Initial physical (Nat.find ex) := by
    refine ⟨u,?_,g⟩
    intro y w h
    exact Classical.byContradiction (fun n => Nat.find_min ex h ⟨w,n⟩)
  have eq := (l _ (every s j)).antisymm (Nat.find_min' ex ⟨v,bad⟩)
  exact eq.symm ▸ j

theorem ready (r : Ready false x) (i : Inv P) (l : Below physical P x) : Q P x := by
  apply path i r
  intro d o lt
  rw [Row314DirectPaths.exact_bill] at lt
  obtain ⟨⟨p,u⟩,_⟩ := safe o
  exact l d p u (by unfold physical;omega)

abbrev f : Form := ⟨2972018043154,5642219814912⟩
abbrev a1 : Form := ⟨1954677183742,3710851743744⟩
abbrev a2 : Form := ⟨40722441328,77309411328⟩
abbrev a3 : Form := ⟨2606236244992,4947802324992⟩

theorem triad (t : ℕ) (i : Inv P) (l : Below physical P (value f t)) :
    Q P (value f t) := by
  have buy (a : Form)
      (ok : 0<a.constant ∧ a.constant%9=1 ∧ a.slope%9=0 ∧
          a.constant<f.constant ∧ a.slope≤f.slope) :
      P (value a t) ↔ P (value (upper a) t) := by
    obtain ⟨p,r,s,lt,le⟩ := ok
    have v : Valid (value a t) := by
      unfold Valid value
      refine ⟨by omega,?_⟩
      rw [Nat.add_mod,Nat.mul_mod a.slope,s,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,r]
    have small : value a t<value f t := Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right _ le)
    rw [upper_value a t p]
    exact l _ v.1 v.2 small
  have l1 := labels i (show Match f a1 17 37 by decide +kernel) t
  have l2 := labels i (show Match (upper a1) (upper a2) 37 33 by decide +kernel) t
  have l3 := labels i (show Match a2 a3 33 39 by decide +kernel) t
  have l4 := labels i (show Match (upper a3) (upper f) 39 17 by decide +kernel) t
  rw [upper_value f t (by decide +kernel)] at l4
  exact l1.trans ((buy a1 (by decide +kernel)).trans (l2.trans
    ((buy a2 (by decide +kernel)).symm.trans (l3.trans
    ((buy a3 (by decide +kernel)).trans l4)))))

theorem fifth_test (q : Active physical x) (a : DirectImages x) :
    ∃ t, x=value fifth t ∧ t%2187≠1150 := by
  obtain ⟨_,P,i,l,no⟩ := q
  have found : ∃ t, x=value fifth t := by
    by_contra neg
    exact no (ready ⟨a,.inr (fun t e => neg ⟨t,e⟩)⟩ i l)
  obtain ⟨t,rfl⟩ := found
  refine ⟨t,rfl,?_⟩
  intro row
  have e : value fifth t=value f (t/2187) := by
    change 5144340754+2579890176*t=2972018043154+5642219814912*(t/2187)
    omega
  rw [e] at no l
  exact no (triad _ i l)

theorem original (a : Initial physical x) :
    ∃! b, Link physical x old b ∧ Best old b x ∧ Row314CommonSparse.Guarded b ∧
      (Band b → 31*x<b) := by
  obtain ⟨b,e,u⟩ := exists_link a.active original_distinct
  have h := at_link a e
  exact ⟨b,⟨e,h,Row314CommonSparse.guarded h.1,
    Row314RelayThreshold.clamp h⟩,fun _ k => u _ k.1⟩

theorem sparse (a : Initial physical x) :
    ∃! b, Link physical x cost b ∧ Best cost b x ∧ Row314RelayPrice.Remaining b ∧
      (Band b → 31*x<b) := by
  obtain ⟨b,e,u⟩ := exists_link a.active Row314CommonSparse.distinct
  have h := at_link a e
  exact ⟨b,⟨e,h,Row314RelayPrice.remaining h.1,
    Row314RelayThreshold.clamp h⟩,fun _ k => u _ k.1⟩

def Need (x : ℕ) := (DirectImages x → ∃ t, x=value fifth t ∧ t%2187≠1150) ∧
  Row314RelayThreshold.Need x ∧ Row314RelayThreshold.SparseNeed x ∧
  ∀ V, Distinct V → (∃! b, Best V b x) ∧ Row314RelayAtlas.Need V x

theorem need (a : Initial physical x) : Need x :=
  ⟨fifth_test a.active,Row314RelayThreshold.need (every original_distinct a),
    Row314RelayThreshold.sparse_need (every Row314CommonSparse.distinct a),
    fun _ s => ⟨paired s a,Row314RelayAtlas.needed s (every s a)⟩⟩

/-- For this criterion one may choose a different rank at each x.
The earlier comparisons at the paired budget and every smaller physical
address can be used together. No combining of unrelated lower sets. -/
def Remaining : Prop :=
  ∀ x, Valid x → Earlier physical x → Need x →
    ∃ W, Distinct W ∧ ∀ b, Best W b x → ∀ P, Row314CriticalTransfer.Inv P →
      Below W P b → Below physical P x → Q P b

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · intro done x v l n
    refine ⟨physical,distinct,?_⟩
    intro b e P i _ _
    have p := e.1.1.1
    have ok := collatz_of_open_steps done.1 done.2
    exact (Row314FirstCut.label i (ok b p)).trans
      (Row314FirstCut.label i (ok (9*b-1) (by omega))).symm
  intro solve
  by_contra bad
  obtain ⟨x,a⟩ := Row314FirstMeet.existence physical bad
  obtain ⟨W,s,k⟩ := solve x a.1 a.2.1 (need a)
  obtain ⟨b,e,_⟩ := paired s a
  obtain ⟨_,P,i,l,no⟩ := e.1
  exact no (k b e P i l (a.2.1.below i))

#print axioms distinct
#print axioms first_le
#print axioms at_link
#print axioms match_iff
#print axioms paired
#print axioms every
#print axioms minimum_iff
#print axioms ready
#print axioms triad
#print axioms fifth_test
#print axioms original
#print axioms sparse
#print axioms need
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayNatural

namespace CollatzConjecture.Row314RelayBasin
open Row314CriticalTransfer (Valid Inv Active Distinct Link)
open Row314CommonRank (Below)
open Row314FirstMeet (Initial Earlier)
open Row314RelayNatural (physical)
open Row314RelayMinimum (Best)
open Row314DirectPaths (fifth exceptional)
open Row314RepriceLower (DirectImages)
open Row314OrbitSource (Orbit self invariant)
open Row314OrbitRank (Origin)
open Row314UnitSingle (Root Early)
open Row314CycleBlock (Match labels)
open Row314FourIntervalCore (Gate sub sub_value clock_label)
open Row314PhysicalCore (check leg)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open private mod_val upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 135000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 8192

variable {W : ℕ → ℕ} {P : ℕ → Prop} {x b y z n t u : ℕ}

theorem interval (i : Inv P) (h : Below physical P b)
    (p : 0<z) (a : z%3≠0) (l : 22*z≤b) : P z ↔ P 1 := by
  by_contra no
  obtain ⟨d,o,lt,bad⟩ := Row314WideRank.request i p a no
  obtain ⟨⟨pos,v⟩,_⟩ := Row314WideRank.eligible o
  exact bad (h _ pos v (lt.trans_le l))

theorem inside (a : Earlier physical b) (p : 0<z) (u : z%3≠0)
    (l : 22*z≤b) : ReachesOne z :=
  (interval reachesOne_shortcut_invariant (a.below reachesOne_shortcut_invariant) p u l).mpr ⟨0,rfl⟩

theorem boundary (a : Earlier physical b) (f : Root n) : b<22*n := by
  by_contra! le
  have r := inside a (by have := f.1; omega) f.2.1 le
  exact f.2.2 1 (by decide) (by decide) f.1
    ((Row314FirstCut.label (invariant n) r).mp (self _))

abbrev buy : Form := ⟨677444050,339738624⟩
abbrev pocket : Form := ⟨9537314,4782969⟩
abbrev unit : Form := ⟨18540538159,9298091736⟩
abbrev other : Form := ⟨3429560503,1719926784⟩

theorem base (i : Inv P) (l : Below physical P (value fifth t)) :
    P (value fifth t) ↔ P 1 := by
  have first := labels i (show Match fifth (upper buy) 17 22 by decide +kernel) t
  rw [upper_value buy t (by decide +kernel)] at first
  have paid : Q P (value buy t) := by
    apply l
    · change 0<677444050+339738624*t
      omega
    · change (677444050+339738624*t)%9=1
      omega
    change 677444050+339738624*t<5144340754+2579890176*t
    omega
  have last := labels i (show Match buy pocket 22 0 by decide +kernel) t
  have there : P (value pocket t) ↔ P 1 := by
    apply interval i l
    · change 0<9537314+4782969*t
      omega
    · change (9537314+4782969*t)%3≠0
      omega
    change 22*(9537314+4782969*t)≤5144340754+2579890176*t
    omega
  exact first.trans (paid.symm.trans (last.trans there))

theorem high (i : Inv P) (t : ℕ) :
    P (9*value fifth t-1) ↔ P (value unit t) := by
  have hit := labels i (show Match (upper fifth) unit 17 3 by decide +kernel) t
  rwa [upper_value fifth t (by decide +kernel)] at hit

theorem rule (i : Inv P) (l : Below physical P (value fifth t)) :
    Q P (value fifth t) ↔ (P (value unit t) ↔ P 1) :=
  (iff_congr (base i l) (high i t)).trans iff_comm

theorem exact_gate (i : Inv P) (l : Below physical P (value fifth t)) :
    Q P (value fifth t) ↔ Q P (value exceptional t) := by
  have h := labels i (show Match fifth other 17 18 by decide +kernel) t
  have k := labels i (show Match (upper other) exceptional 18 12 by decide +kernel) t
  have j := labels i (show Match (upper fifth) (upper exceptional) 17 12 by decide +kernel) t
  rw [upper_value other t (by decide +kernel)] at k
  rw [upper_value fifth t (by decide +kernel),upper_value exceptional t (by decide +kernel)] at j
  have paid : Q P (value other t) := by
    apply l
    · change 0<3429560503+1719926784*t
      omega
    · change (3429560503+1719926784*t)%9=1
      omega
    change 3429560503+1719926784*t<5144340754+2579890176*t
    omega
  exact iff_congr (h.trans (paid.trans k)) j

/-- At the least physical failure, the entire price of one old
comparison must be reached before this one unit can be assigned to 1. -/
theorem price (a : Initial physical (value fifth t)) (s : Distinct W)
    (e : Best W b (value fifth t)) (k : ℕ) :
    (∀ P, Row314CriticalTransfer.Inv P → Row314FirstCut.Funds W k P →
      (P (value unit t) ↔ P 1)) ↔ W b≤k := by
  have m := (Row314RelayNatural.match_iff s a).mpr e
  constructor
  · intro solve
    obtain ⟨P,i,_,l,bad⟩ := m.separated
    by_contra! lt
    exact bad ((rule i (a.2.1.below i)).mpr
      (solve P i (fun _ h le => l _ h.1 h.2 (le.trans_lt lt))))
  intro le P i pay
  have small : Below W P b := fun d p u h => pay d ⟨p,u⟩ (h.le.trans le)
  exact (rule i (a.2.1.below i)).mp
    ((m.agreement i (a.2.1.below i) small).mpr (pay _ e.1.1 le))

theorem exact_unit (a : Earlier physical (value fifth t)) :
    Orbit (value fifth t) (9*value fifth t-1) ↔ ReachesOne (value unit t) := by
  constructor
  · intro y
    exact ((rule reachesOne_shortcut_invariant
      (a.below reachesOne_shortcut_invariant)).mp
        (y.labels reachesOne_shortcut_invariant)).mpr ⟨0,rfl⟩
  intro h
  have i := invariant (value fifth t)
  exact ((rule i (a.below i)).mpr (Row314FirstCut.label i h)).mp (self _)

theorem actual (a : Initial physical (value fifth t)) (q : Origin physical (value fifth t) n) :
    Root n ∧ Orbit n (value unit t) ∧ value fifth t<22*n ∧ n≤value unit t := by
  have v := Row314FirstMeet.transfer a.2.1 q (x:=value unit t) (y:=1)
    (fun _ i l => rule i l)
  refine ⟨q.root,?_,boundary a.2.1 q.root,?_⟩
  · rcases v with h|h
    · exact h.1
    exact (q.root.2.2 1 (by decide) (by decide) q.root.1 h.1).elim
  rcases Row314FirstMeet.larger q.root v with h|h
  · exact h.1.2.2.2 _ (by change 0<18540538159+9298091736*t;omega)
      (by change (18540538159+9298091736*t)%3≠0;omega) (self _)
  exact (q.root.2.2 1 (by decide) (by decide) q.root.1 h.1.2.2.1).elim

structure Leaf where
  residue : ℕ
  period : ℕ
  clock : ℕ
  finish : Form
  stop : ℕ
  gates : List Gate

def Leaf.start (e : Leaf) : Form := sub fifth e.residue e.period

def paid (f : Form) (g : Gate) : Bool :=
  let c := g.atIndex
  decide (0<c.constant ∧ c.constant%9=1 ∧ c.slope%9=0 ∧
    c.constant<f.constant ∧ c.slope≤f.slope)

def audit (e : Leaf) : Bool :=
  let f := e.start
  let z := e.finish
  (decide (0<f.constant ∧ 2^e.clock ∣ (upper f).slope ∧
    0<z.constant ∧ z.constant%3≠0 ∧ z.slope%3=0 ∧ 2^e.stop ∣ z.slope ∧
    22*z.constant≤f.constant ∧ 22*z.slope≤f.slope) &&
    e.gates.all (paid f)) &&
    check (endpoint z e.stop) (endpoint (upper f) e.clock) e.gates

theorem path {f a d : Form} {gs : List Gate} (i : Inv P)
    (l : Below physical P (value f t)) (ok : gs.all (paid f)=true)
    (hit : check d a gs=true) : P (value a t) ↔ P (value d t) := by
  induction gs generalizing a with
  | nil =>
    have eq : a=d := of_decide_eq_true hit
    rw [eq]
  | cons g gs ih =>
    obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨p,u,rfl⟩ := of_decide_eq_true h
    rw [List.all_cons] at ok
    have terms : paid f g=true ∧ gs.all (paid f)=true := Bool.and_eq_true_iff.mp ok
    have offer := terms.1
    unfold paid at offer
    obtain ⟨_,v,z,lt,le⟩ := of_decide_eq_true offer
    have buy : Q P (value g.atIndex t) :=
      l _ (by unfold value;omega) (mod_val g.atIndex t 9 1 v z)
        (Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le))
    exact (leg i p u buy).trans (ih terms.2 r)

theorem good {e : Leaf} (a : audit e=true) (i : Inv P)
    (l : Below physical P (value e.start t)) : Q P (value e.start t) := by
  obtain ⟨k,j⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨s,h⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨p,w,pos,m,div,d,lt,le⟩ := of_decide_eq_true s
  have one : P (value e.start t) ↔ P 1 := by
    unfold Leaf.start at l ⊢
    rw [sub_value] at l ⊢
    exact base i l
  have two := clock_label i (upper e.start) e.clock t w
  rw [upper_value e.start t p] at two
  have endpt : P (value e.finish t) ↔ P 1 := by
    apply interval i l
    · unfold value
      omega
    · unfold value
      rw [Nat.add_mod,Nat.mul_mod e.finish.slope,div,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
      exact m
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add lt (Nat.mul_le_mul_right t le)
  exact one.trans (two.trans ((path i l h j).trans
    ((clock_label i e.finish e.stop t d).symm.trans endpt))).symm

def book : List Leaf := [
  ⟨1,32,22,⟨36248219,387420489⟩,0,[⟨⟨2936105497,31381059609⟩,0,true⟩,⟨⟨2609871553,27894275208⟩,3,true⟩,⟨⟨1304935777,13947137604⟩,2,true⟩,⟨⟨2574743644,27518828544⟩,22,true⟩]⟩,
  ⟨20,64,23,⟨44379856,129140163⟩,0,[⟨⟨10784304820,31381059609⟩,0,true⟩,⟨⟨14379073093,41841412812⟩,2,false⟩,⟨⟨28758146185,83682825624⟩,3,false⟩,⟨⟨43137219277,125524238436⟩,2,false⟩,⟨⟨22416649588,65229815808⟩,28,true⟩]⟩,
  ⟨17,64,23,⟨114979232,387420489⟩,0,[⟨⟨33114018313,111577100832⟩,5,true⟩,⟨⟨24835513735,83682825624⟩,3,false⟩,⟨⟨27563891482,92876046336⟩,19,true⟩]⟩,
  ⟨39,64,23,⟨82718342,129140163⟩,0,[⟨⟨13400371261,20920706406⟩,1,true⟩,⟨⟨79320043216,123834728448⟩,21,true⟩]⟩,
  ⟨23,64,23,⟨1361699110,3486784401⟩,0,[⟨⟨30603673819,78364164096⟩,14,false⟩]⟩,
  ⟨16,128,24,⟨18154298,129140163⟩,0,[⟨⟨26468965783,188286357654⟩,1,true⟩,⟨⟨35291954377,251048476872⟩,3,false⟩,⟨⟨39703448674,282429536481⟩,0,false⟩,⟨⟨26112703258,185752092672⟩,20,true⟩]⟩,
  ⟨116,128,24,⟨9642649039,10460353203⟩,0,[⟨⟨115711788466,125524238436⟩,2,false⟩,⟨⟨182853196588,198359290368⟩,9,true⟩]⟩,
  ⟨114,128,24,⟨9479206021,10460353203⟩,0,[⟨⟨85312854181,94143178827⟩,0,true⟩,⟨⟨33703843627,37192366944⟩,5,true⟩,⟨⟨16851921814,18596183472⟩,4,true⟩]⟩,
  ⟨7,128,24,⟨245001509,3486784401⟩,0,[⟨⟨2940018058,41841412812⟩,2,true⟩,⟨⟨9291908926,132239526912⟩,10,true⟩,⟨⟨4129737301,58773123072⟩,12,true⟩]⟩,
  ⟨71,128,24,⟨5965181116,10460353203⟩,0,[⟨⟨23860724464,41841412812⟩,2,true⟩]⟩,
  ⟨31,128,24,⟨3366599527,13060694016⟩,13,[⟨⟨64711697761,251048476872⟩,3,true⟩,⟨⟨32355848881,125524238436⟩,2,true⟩,⟨⟨24266886661,94143178827⟩,0,false⟩,⟨⟨76695345496,297538935552⟩,8,true⟩]⟩,
  ⟨50,256,25,⟨8742859,43046721⟩,0,[⟨⟨101976706045,502096953744⟩,4,false⟩,⟨⟨80574187492,396718580736⟩,10,true⟩,⟨⟨100604137168,495338913792⟩,23,true⟩]⟩,
  ⟨218,256,25,⟨110976809,129140163⟩,0,[⟨⟨319252724506,371504185344⟩,21,true⟩]⟩,
  ⟨134,256,25,⟨13876376743,26121388032⟩,14,[⟨⟨150034088809,282429536481⟩,0,true⟩,⟨⟨39515150962,74384733888⟩,6,true⟩]⟩,
  ⟨9,256,25,⟨1121792743,26121388032⟩,14,[⟨⟨6730756462,156728328192⟩,15,true⟩]⟩,
  ⟨93,256,25,⟨143760266,387420489⟩,0,[⟨⟨104801233357,282429536481⟩,0,true⟩,⟨⟨137854196506,371504185344⟩,21,true⟩]⟩,
  ⟨11,256,25,⟨728320,14348907⟩,0,[⟨⟨19114029937,376572715308⟩,2,false⟩,⟨⟨22653665110,446308403328⟩,7,true⟩,⟨⟨9557014969,188286357654⟩,1,false⟩,⟨⟨22348755127,440301256704⟩,26,true⟩,⟨⟨19865560114,391378894848⟩,29,true⟩]⟩,
  ⟨203,256,25,⟨34470001,43046721⟩,0,[⟨⟨352574697655,440301256704⟩,26,true⟩,⟨⟨313399731250,391378894848⟩,29,true⟩]⟩,
  ⟨43,256,25,⟨4591039591,26121388032⟩,14,[⟨⟨78442215526,446308403328⟩,7,true⟩,⟨⟨27546237550,156728328192⟩,15,true⟩]⟩,
  ⟨187,256,25,⟨19284320359,26121388032⟩,14,[⟨⟨69501942928,94143178827⟩,0,true⟩,⟨⟨115705922158,156728328192⟩,15,true⟩]⟩,
  ⟨207,256,25,⟨948850357,1162261467⟩,0,[⟨⟨409903353460,502096953744⟩,4,true⟩,⟨⟨76856878774,94143178827⟩,0,false⟩,⟨⟨359454404791,440301256704⟩,26,true⟩,⟨⟨319515026482,391378894848⟩,29,true⟩]⟩,
  ⟨223,256,25,⟨3064475096,3486784401⟩,0,[⟨⟨441284413069,502096953744⟩,4,true⟩,⟨⟨550983373246,626913312768⟩,17,true⟩,⟨⟨193486616668,220150628352⟩,25,true⟩]⟩,
  ⟨191,256,25,⟨7885881122,10460353203⟩,0,[⟨⟨315079472755,417942208512⟩,18,false⟩]⟩,
  ⟨64,512,26,⟨4044847913,31381059609⟩,0,[⟨⟨48538174951,376572715308⟩,2,false⟩,⟨⟨102269734876,793437161472⟩,11,true⟩,⟨⟨80805716443,626913312768⟩,17,false⟩]⟩,
  ⟨208,512,26,⟨17161027903,41841412812⟩,2,[⟨⟨308898502264,753145430616⟩,3,true⟩]⟩,
  ⟨464,512,26,⟨1057825955,1162261467⟩,0,[⟨⟨685471217572,753145430616⟩,3,true⟩,⟨⟨801475588279,880602513408⟩,27,true⟩,⟨⟨712422745138,782757789696⟩,30,true⟩]⟩,
  ⟨240,512,26,⟨1648009684,3486784401⟩,0,[⟨⟨592614335413,1253826625536⟩,18,true⟩]⟩,
  ⟨420,512,26,⟨957944110,1162261467⟩,0,[⟨⟨931121673193,1129718145924⟩,2,true⟩,⟨⟨620747782129,753145430616⟩,3,true⟩,⟨⟨310373891065,376572715308⟩,2,true⟩,⟨⟨980934766822,1190155742208⟩,10,true⟩,⟨⟨816523661008,990677827584⟩,24,true⟩]⟩,
  ⟨356,512,26,⟨7313952824,10460353203⟩,0,[⟨⟨369851244013,528958107648⟩,12,false⟩]⟩,
  ⟨12,512,26,⟨857709047,31381059609⟩,0,[⟨⟨7719381415,282429536481⟩,0,true⟩,⟨⟨1524816082,55788550416⟩,4,true⟩]⟩,
  ⟨154,512,26,⟨354112958,1162261467⟩,0,[⟨⟨226376678170,743008370688⟩,22,true⟩]⟩,
  ⟨318,512,26,⟨19612795454,31381059609⟩,0,[⟨⟨529545477232,847288609443⟩,0,true⟩,⟨⟨92979178444,148769467776⟩,7,true⟩]⟩,
  ⟨305,512,26,⟨77432143,129140163⟩,0,[⟨⟨445506099994,743008370688⟩,22,true⟩]⟩,
  ⟨113,512,26,⟨783123713,3486784401⟩,0,[⟨⟨253732081789,1129718145924⟩,2,false⟩,⟨⟨166877960986,743008370688⟩,22,true⟩]⟩,
  ⟨73,512,26,⟨170239562,1162261467⟩,0,[⟨⟨130743981541,892616806656⟩,8,true⟩,⟨⟨98057986156,669462604992⟩,6,false⟩,⟨⟨108830432026,743008370688⟩,22,true⟩]⟩,
  ⟨277,512,26,⟨211109371,387420489⟩,0,[⟨⟨461696194054,847288609443⟩,0,true⟩,⟨⟨404872829722,743008370688⟩,22,true⟩]⟩,
  ⟨53,512,26,⟨374516164,3486784401⟩,0,[⟨⟨30335809141,282429536481⟩,0,true⟩,⟨⟨79806667546,743008370688⟩,22,true⟩]⟩,
  ⟨141,512,26,⟨8764265081,31381059609⟩,0,[⟨⟨124647325588,446308403328⟩,7,true⟩]⟩,
  ⟨397,512,26,⟨43475190907,55788550416⟩,4,[⟨⟨977088515509,1253826625536⟩,18,true⟩]⟩,
  ⟨461,512,26,⟨1051015828,1162261467⟩,0,[⟨⟨1021587384097,1129718145924⟩,2,true⟩,⟨⟨403590077668,446308403328⟩,7,true⟩,⟨⟨398157903964,440301256704⟩,26,true⟩]⟩,
  ⟨493,512,26,⟨3370971509,3486784401⟩,0,[⟨⟨364064922739,376572715308⟩,2,true⟩,⟨⟨718329486106,743008370688⟩,22,true⟩]⟩,
  ⟨221,512,26,⟨56245085,129140163⟩,0,[⟨⟨388766027215,892616806656⟩,8,true⟩,⟨⟨323606289178,743008370688⟩,22,true⟩]⟩,
  ⟨387,512,26,⟨294344243,387420489⟩,0,[⟨⟨564503534362,743008370688⟩,22,true⟩]⟩,
  ⟨323,512,26,⟨33161307751,52242776064⟩,15,[⟨⟨59757753340,94143178827⟩,0,true⟩,⟨⟨318708017812,502096953744⟩,4,false⟩,⟨⟨637416035623,1004193907488⟩,5,false⟩,⟨⟨530580924028,835884417024⟩,19,true⟩]⟩,
  ⟨195,512,26,⟨149061559,387420489⟩,0,[⟨⟨434663503597,1129718145924⟩,2,false⟩,⟨⟨285875395354,743008370688⟩,22,true⟩]⟩,
  ⟨483,512,26,⟨3302870255,3486784401⟩,0,[⟨⟨267532490170,282429536481⟩,0,true⟩,⟨⟨237806657929,251048476872⟩,3,true⟩,⟨⟨118903328965,125524238436⟩,2,true⟩,⟨⟨417077098588,440301256704⟩,26,true⟩]⟩,
  ⟨331,512,26,⟨27212773559,41841412812⟩,2,[]⟩,
  ⟨107,512,26,⟨27491221,129140163⟩,0,[⟨⟨26721466363,125524238436⟩,2,true⟩,⟨⟨210894442192,990677827584⟩,24,true⟩]⟩,
  ⟨503,512,26,⟨3439072768,3486784401⟩,0,[⟨⟨371419858585,376572715308⟩,2,false⟩,⟨⟨732841368346,743008370688⟩,22,true⟩]⟩,
  ⟨271,512,26,⟨29745977327,55788550416⟩,4,[⟨⟨535427591896,1004193907488⟩,5,true⟩]⟩,
  ⟨239,512,26,⟨19694394695,41841412812⟩,2,[⟨⟨472665472678,1004193907488⟩,5,true⟩,⟨⟨295082727643,626913312768⟩,17,false⟩]⟩,
  ⟨351,512,26,⟨28847203747,41841412812⟩,2,[⟨⟨692332889941,1004193907488⟩,5,true⟩]⟩,
  ⟨383,512,26,⟨41949722731,55788550416⟩,4,[⟨⟨471402096859,626913312768⟩,17,false⟩]⟩
]

theorem verify : book.all audit=true := by decide +kernel

def Listed (t : ℕ) : Prop := ∃ e∈book, ∃ k, t=e.residue+e.period*k

theorem purchase (h : Listed t) (i : Inv P)
    (l : Below physical P (value fifth t)) : Q P (value fifth t) := by
  obtain ⟨e,m,k,rfl⟩ := h
  rw [←sub_value] at l ⊢
  exact good (List.all_eq_true.mp verify e m) i l

def Residue (t : ℕ) := t%2187≠1150 ∧ ¬Listed t

theorem reduced (a : Active physical x) (d : DirectImages x) :
    ∃ t, x=value fifth t ∧ Residue t := by
  obtain ⟨t,rfl,o⟩ := Row314RelayNatural.fifth_test a d
  obtain ⟨_,P,i,l,bad⟩ := a
  exact ⟨t,rfl,o,fun h => bad (purchase h i l)⟩

def Remaining : Prop :=
  (∀ t, Residue t → Earlier physical (value fifth t) →
    Row314RelayNatural.Need (value fifth t) → ReachesOne (value unit t)) ∧
  ∀ x, Valid x → Earlier physical x → Row314RelayNatural.Need x →
    ¬DirectImages x →
    ∃ W, Distinct W ∧ ∀ b, Best W b x → ∀ P, Row314CriticalTransfer.Inv P →
      Below W P b → Below physical P x → Q P b

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · intro done
    refine ⟨fun t _ _ _ => collatz_of_open_steps done.1 done.2 _
      (by change 0<18540538159+9298091736*t;omega),?_⟩
    exact fun x v l need _ => Row314RelayNatural.open_steps_iff.mp done x v l need
  rintro ⟨direct,others⟩
  by_contra no
  obtain ⟨x,a⟩ := Row314FirstMeet.existence physical no
  have need := Row314RelayNatural.need a
  by_cases d : DirectImages x
  · obtain ⟨t,rfl,p⟩ := reduced a.active d
    exact a.2.2 ((exact_unit a.2.1).mpr (direct t p a.2.1 need))
  obtain ⟨W,s,g⟩ := others _ a.1 a.2.1 need d
  obtain ⟨b,e,_⟩ := Row314RelayNatural.paired s a
  obtain ⟨_,P,i,l,bad⟩ := e.1
  exact bad (g b e P i l (a.2.1.below i))

#print axioms interval
#print axioms inside
#print axioms boundary
#print axioms base
#print axioms high
#print axioms rule
#print axioms exact_gate
#print axioms price
#print axioms exact_unit
#print axioms actual
#print axioms path
#print axioms good
#print axioms verify
#print axioms purchase
#print axioms reduced
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayBasin
