import Collatz.Community.Ledger.Row314SmallCycles
import Collatz.Community.Ledger.Row314BasinMinimum
import Collatz.Community.Ledger.Row314Ray29Window

namespace CollatzConjecture.Row314CycleBridge
open Row314CriticalOriginal (old L original_buyer)
open Row314PositiveFloor (Pool Ticket cheap)
open Row314CriticalTransfer (Inv)
open Row314SmallCycles (Valid walk Dip no_dip receiptA receiptB)
open Row314OrbitRank (Origin)
open Row314BasinMinimum (Along)
open Row314UnitContacts (near29 near40 price29)
open Row314Ray29Transfer (B)
open Row314Ray40Price (buyer)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Hop)
set_option maxRecDepth 92000
set_option maxHeartbeats 47000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R b n x t m : ℕ}

/-- Enter a negative-17 phase, then use the negative-5 ticket at 9/256
of the starting scale. Both prices are checked at the original cutoff. -/
def start : Form := ⟨37778931862957161709551,37778931862957161709568⟩
def finish : Form := ⟨3799912185593855,3799912185593856⟩
def first : Form := ⟨5704427701027032306733120524850,5704427701027032306735164424192⟩
def second : Form := ⟨4813110872741558508806446647346,4813110872741558508807794982912⟩
def hops : List Hop := [⟨first,false,59,99⟩,⟨second,true,94,81⟩]

theorem verified : Valid start finish 35 34 hops := by decide +kernel

theorem tickets (t : ℕ) : Ticket (value first t) ∧ Ticket (value second t) := by
  rw [show value first t = 22282920707136844946140336690+
    22282920707136844948184236032*(255+256*t) by unfold value first;ring,
    show value second t = 534790096971284278755073329202+
    534790096971284278756421664768*(8+9*t) by unfold value second;ring]
  exact ⟨receiptB _, receiptA _⟩

theorem path (inv : Inv P) (pool : Pool P R) (fit : L*m ≤ R)
    (low : 9*(value start t+17) ≤ 64*m) : Dip P 9942053 (value start t) := by
  refine walk inv t verified (by norm_num [value,start,finish] <;> omega) ?_
  obtain ⟨a,b⟩ := tickets t
  intro gate mem
  simp only [hops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact cheap (x:=m) pool a (by norm_num [value,start,first] at low ⊢ <;> omega) fit
  exact cheap (x:=m) pool b (by norm_num [value,start,second] at low ⊢ <;> omega) fit

theorem dip (inv : Inv P) (pool : Pool P R) (fit : L*m ≤ R)
    (low : 9*(x+17) ≤ 64*m) (near : 2^75 ∣ x+17) : Dip P 9942053 x := by
  obtain ⟨w,eq⟩ := near
  have ex : x=value start (w-1) := by norm_num [start,value] at eq ⊢ <;> omega
  rw [ex] at low ⊢
  exact path inv pool fit low

theorem excluded (q : Origin old b n) (fit : L*m ≤ old b)
    (low : 9*(x+17) ≤ 64*m) (size : x ≤ 9942053*n)
    (hit : Along old b n x) : ¬2^75 ∣ x+17 := by
  obtain ⟨P,i,pool,_,f⟩ := q.obstruction
  intro dv
  exact no_dip f (hit P i pool) size (dip i pool fit low dv)

theorem on29 (q : Origin old (B t) n) (hit : Along old (B t) n x)
    (cap : x+17 ≤ 967*n) : ¬2^75 ∣ x+17 := by
  have l := Row314JointUnit.near_bound q (near29 t)
  exact excluded q (m:=B t) (price29 t).symm.le (by omega) (by omega) hit

theorem on40 (q : Origin old (buyer t) n) (hit : Along old (buyer t) n x)
    (cap : x+17 ≤ 10773*n) : ¬2^75 ∣ x+17 := by
  have l := Row314JointUnit.near_bound q (near40 t)
  exact excluded q (m:=buyer t) (original_buyer t).symm.le (by omega) (by omega) hit

theorem exit29 (cap : x+17 ≤ 967*Row314Ray29Window.y t)
    (dv : 2^75 ∣ x+17) (hit : Along old (B t) (Row314Ray29Window.x t) x) :
    Row314Ray29Window.Exit t (Row314Ray29Window.y t) := by
  have i := Row314BasinMinimum.inv old (B t) (Row314Ray29Window.x t)
  have pool : Pool (Along old (B t) (Row314Ray29Window.x t)) (old (B t)) :=
    Row314BasinMinimum.below old (B t) (Row314Ray29Window.x t)
  have l := (Row314Ray29Window.exact_size t).2.2.2.2.2.2.1
  obtain ⟨z,p,s,u,e⟩ := dip i pool (m:=B t) (price29 t).symm.le (by omega) dv
  exact ⟨z,p,u,by omega,Row314BasinMinimum.path_iff.mpr (e.mp hit)⟩

#print axioms verified
#print axioms tickets
#print axioms path
#print axioms dip
#print axioms excluded
#print axioms on29
#print axioms on40
#print axioms exit29
end CollatzConjecture.Row314CycleBridge
