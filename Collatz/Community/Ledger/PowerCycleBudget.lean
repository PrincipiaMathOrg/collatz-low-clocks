import Collatz.Community.Ledger.Row314CycleDeck
import Collatz.Community.Ledger.Row314TernarySpan
import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-!
# A budget for positive cycle displacements

The affine constants precede their registered starts by one period.
For w positive the actual requests start at the first positive coefficient.
All branches spend against the same outer price, including after an
arbitrary change in ternary exponent or number of initial doublings.
-/
namespace CollatzConjecture.PowerCycleBudget
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314PositiveFloor (Pool cheap line at_center Ticket)
open Row314CycleDeck (Permit pair)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {w B i j x y a : ℕ}



def d78 : Permit :=
  pair .of729_13 8 .of243_0 12
    ⟨1152921504606846975,1152921504606846976⟩
    ⟨660980191874298501280937266,660980191874298501270601728⟩ (by decide) (by decide) (by decide +kernel)

theorem ticket78 (wp : 0 < w) : Ticket (10335538+2^78*(3^7*w)) := by
  have h:=d78.paid (w-1)
  change Ticket (660980191874298501280937266+660980191874298501270601728*(w-1)) at h
  rw [show 10335538+2^78*(3^7*w)=660980191874298501280937266+660980191874298501270601728*(w-1) by norm_num;omega]
  exact h

def d79 : Permit :=
  pair .of729_13 8 .of243_0 12
    ⟨2305843009213693951,2305843009213693952⟩
    ⟨1321960383748597002551538994,1321960383748597002541203456⟩ (by decide) (by decide) (by decide +kernel)

theorem ticket79 (wp : 0 < w) : Ticket (10335538+2^79*(3^7*w)) := by
  have h:=d79.paid (w-1)
  change Ticket (1321960383748597002551538994+1321960383748597002541203456*(w-1)) at h
  rw [show 10335538+2^79*(3^7*w)=1321960383748597002551538994+1321960383748597002541203456*(w-1) by norm_num;omega]
  exact h

def d89 : Permit :=
  pair .of729_13 9 .of243_0 12
    ⟨1152921504606846975,1152921504606846976⟩
    ⟨150409714773173703402595502386,150409714773173703400243593216⟩ (by decide) (by decide) (by decide +kernel)

theorem ticket89 (wp : 0 < w) : Ticket (2351909170+2^89*(3^5*w)) := by
  have h:=d89.paid (w-1)
  change Ticket (150409714773173703402595502386+150409714773173703400243593216*(w-1)) at h
  rw [show 2351909170+2^89*(3^5*w)=150409714773173703402595502386+150409714773173703400243593216*(w-1) by norm_num;omega]
  exact h

def d90 : Permit :=
  pair .of729_13 9 .of243_0 12
    ⟨2305843009213693951,2305843009213693952⟩
    ⟨300819429546347406802839095602,300819429546347406800487186432⟩ (by decide) (by decide) (by decide +kernel)

theorem ticket90 (wp : 0 < w) : Ticket (2351909170+2^90*(3^5*w)) := by
  have h:=d90.paid (w-1)
  change Ticket (300819429546347406802839095602+300819429546347406800487186432*(w-1)) at h
  rw [show 2351909170+2^90*(3^5*w)=300819429546347406802839095602+300819429546347406800487186432*(w-1) by norm_num;omega]
  exact h

theorem step78 (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (room : 3^42*w≤176*B) : P (2+3^41*w) ↔ P (2+3^42*w) := by
  have small : 10335538+2^78*(3^7*w)<2^30*B := by norm_num at room ⊢;omega
  have z:=at_center inv (3^7*w) 10335538 78 2 34 2 35 (by decide +kernel)
    (cheap pool (ticket78 wp) small le_rfl)
  rw [← Nat.mul_assoc,← pow_add,← Nat.mul_assoc (3^35),← pow_add] at z
  exact z

theorem step79 (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (room : 3^42*w≤88*B) : P (1+3^41*w) ↔ P (1+3^42*w) := by
  have small : 10335538+2^79*(3^7*w)<2^30*B := by norm_num at room ⊢;omega
  have z:=at_center inv (3^7*w) 10335538 79 1 34 1 35 (by decide +kernel)
    (cheap pool (ticket79 wp) small le_rfl)
  rw [← Nat.mul_assoc,← pow_add,← Nat.mul_assoc (3^35),← pow_add] at z
  exact z

theorem step89 (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (room : 3^43*w≤ B) : P (1+3^40*w) ↔ P (2+3^42*w) := by
  have small : 2351909170+2^89*(3^5*w)<2^30*B := by norm_num at room ⊢;omega
  have z:=at_center inv (3^5*w) 2351909170 89 1 35 2 37 (by decide +kernel)
    (cheap pool (ticket89 wp) small le_rfl)
  rw [← Nat.mul_assoc,← pow_add,← Nat.mul_assoc (3^37),← pow_add] at z
  exact z

theorem step90 (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (room : 3^43*w≤ B) : P (2+3^41*w) ↔ P (1+3^42*w) := by
  have small : 2351909170+2^90*(3^5*w)<2^30*B := by norm_num at room ⊢;omega
  have z:=at_center inv (3^5*w) 2351909170 90 2 36 1 37 (by decide +kernel)
    (cheap pool (ticket90 wp) small le_rfl)
  rw [← Nat.mul_assoc,← pow_add,← Nat.mul_assoc (3^37),← pow_add] at z
  exact z

theorem vertical {q C : ℕ}
    (step : ∀ u, 0 < u → 3^42*u ≤ C →
      (P (q+3^41*u) ↔ P (q+3^42*u)))
    (wp : 0 < w) (lo : 41 ≤ j) (room : 3^j*w ≤ C) :
    P (q+3^j*w) ↔ P (q+3^41*w) := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le lo
  clear lo
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    have spare : 3^(41+d)*w ≤ C :=
      (Nat.mul_le_mul_right w
        (Nat.pow_le_pow_right (by decide : (0:ℕ) < 3) (show 41+d≤41+d.succ by omega))).trans room
    have last : 3^42*(3^d*w) ≤ C := by
      rw [← Nat.mul_assoc,← pow_add,show 42+d=41+d.succ by omega]
      exact room
    have use:=step (3^d*w) (by positivity) last
    rw [← Nat.mul_assoc,← Nat.mul_assoc (3^42),← pow_add,← pow_add,
      show 42+d=41+d.succ by omega] at use
    exact use.symm.trans (ih spare)

def root (w : ℕ) := 1+3^41*w

theorem upOne (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (lo : 41 ≤ j) (room : 3^j*w ≤ 88*B) :
    P (1+3^j*w) ↔ P (root w) :=
  vertical (q:=1) (fun _ => step79 inv pool) wp lo room

theorem upTwo (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (lo : 41 ≤ j) (room : 3^j*w ≤ 176*B) :
    P (2+3^j*w) ↔ P (2+3^41*w) :=
  vertical (q:=2) (fun _ => step78 inv pool) wp lo room

theorem two (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (turn : 3^43*w ≤ B) (lo : 41 ≤ j) (room : 3^j*w ≤ 176*B) :
    P (2+3^j*w) ↔ P (root w) := by
  have r : 3^42*w ≤ 88*B := by norm_num at turn ⊢;omega
  exact (upTwo inv pool wp lo room).trans
    ((step90 inv pool wp turn).trans (step79 inv pool wp r).symm)

theorem one (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (turn : 3^43*w ≤ B) (lo : 40 ≤ j) (room : 3^j*w ≤ 88*B) :
    P (1+3^j*w) ↔ P (root w) := by
  by_cases at40 : j=40
  · subst j
    have r : 3^42*w ≤ 176*B := by norm_num at turn ⊢;omega
    exact (step89 inv pool wp turn).trans (two inv pool wp turn (by decide) r)
  exact upOne inv pool wp (by omega) room

theorem toEven (inv : Inv P) (x : ℕ) : P (1+2*x) ↔ P (2+3*x) := by
  have h:=inv (1+2*x)
  rw [OneFamilyRetainedSource.step_odd (by omega),
    show (3*(1+2*x)+1)/2=2+3*x by omega] at h
  exact h

theorem toOdd (inv : Inv P) (x : ℕ) : P (2+2*x) ↔ P (1+x) := by
  have h:=inv (2+2*x)
  have e : Even (2+2*x) := ⟨1+x,by omega⟩
  rw [shortcutStep,ite_eq_left e,show (2+2*x)/2=1+x by omega] at h
  exact h

/-- A single trit supplies two binary digits for the two successive steps.
The two size tests are preserved on exchanging the phases. -/
theorem lift (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (turn : 3^43*w ≤ B) (a j : ℕ) :
    (80 ≤ a+2*j → 2^a*(3^j*w) ≤ 88*B →
      (P (1+2^a*(3^j*w)) ↔ P (root w))) ∧
    (81 ≤ a+2*j → 2^a*(3^j*w) ≤ 176*B →
      (P (2+2^a*(3^j*w)) ↔ P (root w))) := by
  induction a generalizing j with
  | zero =>
    simp only [pow_zero,one_mul,zero_add]
    exact ⟨fun h => one inv pool wp turn (by omega),fun h => two inv pool wp turn (by omega)⟩
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc]
    constructor
    · intro h room
      have e : 3*(2^a*(3^j*w))=2^a*(3^(j+1)*w) := by rw [pow_succ'];ring
      apply (toEven inv _).trans
      rw [e]
      exact (ih (j+1)).2 (by omega) (by omega)
    intro h room
    exact (toOdd inv _).trans ((ih j).1 (by omega) (by omega))

theorem zero (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (turn : 3^43*w ≤ B) (odd : w%2=1) (lo : 39 ≤ j)
    (room : 3*(3^j*w) ≤ 88*B) (a : ℕ) :
    P (2^a*(3^j*w)) ↔ P (root w) := by
  have h:=Row314TowerZero.zero_line inv a (3^j*w)
  have z:=Row314TernarySpan.odd_arm inv odd j
  exact h.trans (z.trans (one inv pool wp turn (by omega) (by rwa [pow_succ',Nat.mul_assoc])))

/-- The same positive cofactor is required on both arms. All prices refer
to the original buyer. Both exponents and the phase can vary independently. -/
inductive Zone (B w : ℕ) : ℕ → Prop where
  | atOne (a j : ℕ) (depth : 80 ≤ a+2*j) (room : 2^a*(3^j*w) ≤ 88*B) :
      Zone B w (1+2^a*(3^j*w))
  | atTwo (a j : ℕ) (depth : 81 ≤ a+2*j) (room : 2^a*(3^j*w) ≤ 176*B) :
      Zone B w (2+2^a*(3^j*w))
  | atZero (a j : ℕ) (odd : w%2=1) (depth : 39 ≤ j) (room : 3*(3^j*w) ≤ 88*B) :
      Zone B w (2^a*(3^j*w))

theorem join (inv : Inv P) (pool : Pool P (L*B)) (wp : 0 < w)
    (turn : 3^43*w ≤ B) (hit : Zone B w x) :
    P x ↔ P (root w) := by
  cases hit with
  | atOne a j h r => exact (lift inv pool wp turn a j).1 h r
  | atTwo a j h r => exact (lift inv pool wp turn a j).2 h r
  | atZero a j o h r => exact zero inv pool wp turn o h r a

open Row314FundedBasin (Path)
open Row314CommonRank (Below)
open Row314ResidualBuyerRank (rank Live)
open Row314ExternalBudget (previous)

variable {b : ℕ}

/-- Either arm may use an arbitrary old-price path before the new transfers. -/
def Contact (b : ℕ) :=
  ∃ B w x y, L*B ≤ old b ∧ 0 < w ∧ 3^43*w ≤ B ∧
    Path old (old b) b x ∧ Path old (old b) (9*b-1) y ∧ Zone B w x ∧ Zone B w y

theorem paid (inv : Inv P) (hit : Contact b) (below : Below old P b) : Q P b := by
  obtain ⟨C,u,r,s,le,wp,turn,l,h,lo,hi⟩:=hit
  have funds : Pool P (L*C) := fun c cp cu lt => below c cp cu (lt.trans_le le)
  exact ((Row314FundedBasin.label inv below l).trans (join inv funds wp turn lo)).trans
    ((Row314FundedBasin.label inv below h).trans (join inv funds wp turn hi)).symm

theorem connected (hit : Contact b) : Path old (old b) b (9*b-1) :=
  (Row314FundedBasin.supports_iff_path ..).mp (fun _ inv => paid inv hit)

theorem transport (inv : Inv P) (f : Below old P b → Q P b) :
    Below rank P b → Q P b :=
  (Row314CertifiedBudgetRank.step_iff (W:=previous) (M:=fun c => ¬Live c)
    inv _).mp ((Row314PrepaidRank.step_iff inv _).mp f)

theorem at_rank (inv : Inv P) (hit : Contact b) : Below rank P b → Q P b :=
  transport inv (paid inv hit)

#print axioms ticket78
#print axioms ticket79
#print axioms ticket89
#print axioms ticket90
#print axioms step78
#print axioms step79
#print axioms step89
#print axioms step90
#print axioms vertical
#print axioms upOne
#print axioms upTwo
#print axioms two
#print axioms one
#print axioms toEven
#print axioms toOdd
#print axioms lift
#print axioms zero
#print axioms join
#print axioms paid
#print axioms connected
#print axioms transport
#print axioms at_rank
end CollatzConjecture.PowerCycleBudget
