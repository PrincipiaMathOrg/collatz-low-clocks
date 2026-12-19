import Collatz.Community.Ledger.PowerCycleBudget
import Collatz.Community.Ledger.PowerSignRise
import Collatz.Community.Ledger.Row314SignBudget

/-!
# The original interval at the cost of the existing unit anchor

The two first climbs use the same supply as the remaining negative
steps. At 41 the positive arm can change to the paired cycle receipts.
-/
namespace CollatzConjecture.PowerSignBudget
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314CriticalHead (Head)
open Row314CommonRank (parent Below)
open Row314CostedPointed (K)
open Row314OrbitRank (Origin)
open Row314PositiveFloor (Pool)
open Row314SignInterval (Offer Window)
open Row314Physical224 (Supply)
open Row314SignRate (Signs)
open Row314FundedBasin (Path label)
open ThreeLowPairRank (Q)
set_option maxRecDepth 78000
set_option maxHeartbeats 37000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H R b n w u : ℕ}

abbrev fee := K*2^666

theorem price :
    2^994 < fee ∧ fee ≤ 2^995 ∧ fee=L*2^636 ∧ Row314SignBudget.fee=2^33*fee := by
  decide +kernel

theorem stock (inv : Inv P) (pool : Pool P R) (cash : K*(2^666*w) ≤ R) :
    Supply P (2^115*w) := by
  apply Row314PhysicalTariff.supply inv pool
  rwa [Nat.mul_assoc K,←Nat.mul_assoc (2^551),←pow_add]

theorem positive (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (cash : K*(2^666*w) ≤ R) :
    P (1+3^41*w) ↔ P (1+3^65*w) := by
  have reserve : L*(3^65*w) ≤ R := by
    apply le_trans _ cash
    rw [←Nat.mul_assoc L,←Nat.mul_assoc K]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have fund : Pool P (L*(3^65*w)) := fun c p a lt => pool c p a (lt.trans_le reserve)
  have turn : 3^43*w ≤ 3^65*w := Nat.mul_le_mul_right _ (by decide +kernel)
  have a:=PowerCycleBudget.one inv fund wp turn (by decide : 40 ≤ 65)
    (Nat.le_mul_of_pos_left _ (by decide))
  exact a.symm

theorem high (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (cash : K*(2^666*w) ≤ R) :
    (P (243*w-1) ↔ P (3^86*w-1)) ∧ (P (1+243*w) ↔ P (1+3^65*w)) := by
  have s:=stock inv pool cash
  obtain ⟨m,p⟩:=PowerSignRise.earlier inv s wp le_rfl
  have r : 2^36*(2^74*w) ≤ 2^115*w := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have t : 2^43*(3^29*w) ≤ 2^115*w := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have left:=Row314SignRate.cheaper inv s wp r
  have right:=Row314SignLadder.stretch (A:=fun z => P (1+z)) (m:=177147) (d:=43) (i:=29)
    (fun _ v q => Row314SignClocks.pos inv s v q) wp t
  rw [←Nat.mul_assoc (177147*3),show (177147:ℕ)*3*3^74=3^86 by decide +kernel] at left
  rw [←Nat.mul_assoc (177147*3),show (177147:ℕ)*3*3^29=3^41 by decide +kernel] at right
  exact ⟨m.trans left,p.trans (right.trans (positive inv pool wp cash))⟩

theorem reduce (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (cash : K*(2^666*w) ≤ R) :
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧ Signs P w v := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases unit : w%3≠0
    · obtain ⟨a,b⟩:=high inv pool wp cash
      obtain ⟨c,d⟩:=Row314LowerAnchor.high inv pool wp unit cash
      refine ⟨w,wp,unit,le_rfl,a.trans c,?_⟩
      rw [Nat.add_comm (243*w)]
      exact b.trans d
    obtain ⟨v,rfl⟩ : ∃ v, w=3*v := ⟨w/3,by omega⟩
    have vp : 0 < v := by omega
    have lt : v < 3*v := by omega
    have small : K*(2^666*v) ≤ R :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt.le)).trans cash
    obtain ⟨z,p,u,l,a,b⟩:=ih v lt vp small
    obtain ⟨m,h⟩:=PowerSignRise.fifth inv (stock inv pool small) vp le_rfl
    refine ⟨z,p,u,l.trans lt.le,?_⟩
    unfold Signs
    rw [←Nat.mul_assoc 243 3 v,show 243*3=(729:ℕ) by decide,Nat.add_comm (729*v)]
    rw [Nat.add_comm (243*v)] at b
    exact ⟨m.symm.trans a,h.symm.trans b⟩

theorem offer : Offer fee := by
  intro P R w i s p l
  rw [show fee=K*2^666 from rfl,Nat.mul_assoc] at l
  exact reduce i s p l


theorem necessary (q : Origin old b n) :
    7*old b < 6*(fee*n) := Row314SignInterval.necessary offer q

theorem unmarked (q : Origin old b n) (eq : old b=L*b) :
    7*b < 6*(2^636*n) := Row314SignInterval.unmarked offer price.2.2.1 q eq

theorem interval (inv : Inv P) (pool : Pool P R) (p : 0 < u) (unit : u%3≠0)
    (cap : 6*(fee*u) ≤ 7*R) : P u ↔ P 1 :=
  Row314SignInterval.interval offer inv pool p unit cap



open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314UnitSingle (clock)
open Row314OrbitSource (Orbit)
open Row314FourIntervalCore (sub sub_value)
open Row314TwoSigns (Branch E F)
set_option maxHeartbeats 70000000

/-- The extra root has an ordinary descent or a short signed comparison.
There is no need to restrict the smaller parameter modulo three. -/
def Route (n : ℕ) : Prop :=
  ∃ v, 0 < v ∧ v < n ∧ (Orbit n v ∨ (7*v < 6*n ∧
    (Orbit n (243*v-1) ∨ Orbit n (243*v+1) ∨ Orbit n (729*v-1))))

def target (m : ℕ) (w : Form) : Form :=
  if m=1 then w else if m=0 then ⟨243*w.constant-1,243*w.slope⟩
  else if m=2 then ⟨243*w.constant+1,243*w.slope⟩ else ⟨729*w.constant-1,729*w.slope⟩

def Valid (x w : Form) (i j m : ℕ) : Prop :=
  0 < w.constant ∧ w.constant < x.constant ∧ w.slope ≤ x.slope ∧
  (m=1 ∨ (7*w.constant < 6*x.constant ∧ 7*w.slope ≤ 6*x.slope)) ∧
  2^i ∣ x.slope ∧ 2^j ∣ (target m w).slope ∧
  endpoint x i=endpoint (target m w) j

instance (x w : Form) (i j m : ℕ) : Decidable (Valid x w i j m) := by
  unfold Valid
  infer_instance

def check : Branch → Form → Bool
  | .leaf i j m w, x => decide (Valid x w i j m)
  | .fork l r, x => check l (sub x 0 2) && check r (sub x 1 2)

section

variable {x y : Form} {i j m : ℕ}

theorem leaf (test : Valid x y i j m) (t : ℕ) : Route (value x t) := by
  obtain ⟨pos,lt,le,side,l,r,e⟩ := test
  have a := clock x i t l
  have b := clock (target m y) j t r
  rw [e] at a
  have meet := a.chain b.rev
  have p : 0 < value y t := by unfold value;omega
  refine ⟨_,p,Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le),?_⟩
  by_cases h : m=1
  · rw [target,ite_eq_left h] at meet
    exact .inl meet
  obtain ⟨l1,l2⟩ := side.resolve_left h
  apply Or.inr
  constructor
  · simp only [value,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l1 (Nat.mul_le_mul_right _ l2)
  by_cases z : m=0
  · have eq : value (target m y) t=243*value y t-1 := by
      rw [target,ite_eq_right h,ite_eq_left z]
      simp only [value,Nat.mul_add,←Nat.mul_assoc]
      omega
    rw [eq] at meet
    exact .inl meet
  by_cases a2 : m=2
  · have eq : value (target m y) t=243*value y t+1 := by
      rw [target,ite_eq_right h,ite_eq_right z,ite_eq_left a2]
      simp only [value,Nat.mul_add,←Nat.mul_assoc]
      omega
    rw [eq] at meet
    exact .inr (.inl meet)
  have eq : value (target m y) t=729*value y t-1 := by
    rw [target,ite_eq_right h,ite_eq_right z,ite_eq_right a2]
    simp only [value,Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [eq] at meet
  exact .inr (.inr meet)

theorem sound {b : Branch} (ok : check b x=true) (t : ℕ) : Route (value x t) := by
  induction b generalizing x t with
  | leaf i j m w =>
    rw [check] at ok
    exact leaf (of_decide_eq_true ok) t
  | fork l r il ir =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rcases (show t=0+2*(t/2) ∨ t=1+2*(t/2) by omega) with e|e
    · have f := il a (t/2)
      rwa [sub_value,←e] at f
    have f := ir b (t/2)
    rwa [sub_value,←e] at f

end

def extra : Branch :=
  (F (F (E 4 0 1 2 27)
   (F (F (F (F (E 8 0 0 1 27)
       (F (E 9 1 1 391 1458)
        (E 9 2 0 83 108)))
      (F (E 8 0 1 209 729)
       (F (E 9 3 2 85 216)
        (F (E 10 0 1 977 2187)
         (E 10 11 0 1939 2048)))))
     (F (F (E 8 0 1 118 729)
       (F (F (E 10 0 1 362 2187)
         (F (F (F (F (E 14 0 0 91 2187)
             (F (E 15 16 0 17747 65536)
              (E 15 2 0 6743 8748)))
            (F (E 14 1 1 11479 39366)
             (F (E 15 3 2 6925 17496)
              (F (F (F (F (F (F (F (E 22 7 2 52897 7558272)
                     (F (E 23 22 2 3189759 12582912)
                      (E 23 0 1 10811891 14348907)))
                    (E 21 0 1 2458432 4782969))
                   (E 20 0 1 841793 1594323))
                  (F (F (F (F (E 23 0 1 498614 14348907)
                      (E 23 8 0 8083561 15116544))
                     (F (F (F (E 25 1 1 6128761 86093442)
                        (E 25 10 0 34537513 60466176))
                       (F (E 25 0 0 1536229 4782969)
                        (F (E 26 2 0 7855427 19131876)
                         (E 26 23 2 68747519 75497472))))
                      (F (E 24 9 0 11862697 30233088)
                       (E 24 0 1 38413802 43046721))))
                    (E 21 0 1 3056303 4782969))
                   (E 20 7 2 1960097 2519424)))
                 (E 18 0 1 325229 531441))
                (F (F (F (E 20 8 0 50665 559872)
                   (F (F (F (E 23 0 1 1059118 14348907)
                      (E 23 14 3 6853571 11943936))
                     (F (F (F (E 25 1 1 6969517 86093442)
                        (E 25 16 3 27755459 47775744))
                       (F (F (F (E 27 9 0 7504297 90699264)
                          (E 27 2 0 33446627 57395628))
                         (E 26 0 0 9548860 14348907))
                        (F (E 26 17 3 39699395 95551488)
                         (E 26 8 0 41516521 45349632))))
                      (F (E 24 15 3 9839555 23887872)
                       (E 24 0 1 39254558 43046721))))
                    (E 21 3 2 1127005 1417176)))
                  (F (F (E 21 2 0 120635 708588)
                    (E 21 9 0 750505 1119744))
                   (E 20 0 0 148891 177147)))
                 (F (E 19 1 1 458089 1062882)
                  (F (F (F (F (F (E 24 12 0 260617 8957952)
                       (E 24 2 0 3374183 6377292))
                      (E 23 0 0 889930 1594323))
                     (F (E 23 10 0 6211625 20155392)
                      (E 23 11 0 3619849 4478976)))
                    (F (E 22 9 0 3692201 10077696)
                     (E 22 1 1 8287675 9565938)))
                   (F (E 21 0 1 2308964 4782969)
                    (E 21 8 0 4951913 5038848))))))
               (E 16 0 1 167918 177147)))))
           (F (F (F (E 15 0 1 4919 59049)
              (E 15 12 2 21503 36864))
             (F (F (E 16 0 1 29522 177147)
               (E 16 13 2 49151 73728))
              (F (F (F (E 18 19 0 54611 524288)
                 (E 18 2 0 47567 78732))
                (E 17 0 0 13942 19683))
               (F (E 17 14 2 67583 147456)
                (E 17 1 1 339529 354294)))))
            (E 13 0 1 16400 19683)))
          (F (E 12 0 1 2732 6561)
           (F (E 13 0 1 9019 19683)
            (F (F (E 15 12 0 8831 36864)
              (E 15 0 1 43670 59049))
             (F (F (E 16 0 0 1606 6561)
               (F (E 17 1 1 131935 354294)
                (E 17 2 0 22895 26244)))
              (F (E 16 13 0 36479 73728)
               (E 16 0 1 176222 177147))))))))
        (F (F (F (E 12 4 1 1211 11664)
           (E 12 2 0 587 972))
          (E 11 0 0 172 243))
         (F (F (E 12 3 2 445 1944)
           (F (F (F (F (F (F (E 18 0 1 6053 531441)
                 (E 18 8 0 286313 559872))
                (F (F (E 19 1 1 138913 1062882)
                  (E 19 9 0 706217 1119744))
                 (F (F (F (E 21 2 0 67439 708588)
                    (E 21 12 0 592393 995328))
                   (E 20 0 0 122293 177147))
                  (F (E 20 10 0 986153 2239488)
                   (E 20 11 0 467977 497664)))))
               (E 16 0 1 96644 177147))
              (F (F (E 17 1 1 52357 354294)
                (F (F (F (F (E 21 16 0 214918 5308416)
                    (E 21 0 1 2585129 4782969))
                   (F (F (F (E 23 18 0 1542022 21233664)
                      (E 23 8 0 2885353 5038848))
                     (F (E 23 0 0 514363 1594323)
                      (F (E 24 9 0 4145065 10077696)
                       (E 24 2 0 5811695 6377292))))
                    (F (E 22 1 1 3780871 9565938)
                     (E 22 17 0 9504646 10616832))))
                  (F (E 20 0 1 527677 1594323)
                   (E 20 15 0 2205574 2654208)))
                 (E 18 3 2 129733 157464)))
               (F (F (E 18 2 0 15659 78732)
                 (E 18 9 0 86953 124416))
                (E 17 0 0 17671 19683))))
             (F (F (E 16 0 1 30214 177147)
               (F (E 17 7 2 93857 279936)
                (F (E 18 0 1 221951 531441)
                 (F (F (F (F (F (E 23 2 0 60959 2125764)
                      (F (E 24 0 1 11378890 43046721)
                       (E 24 3 2 3249605 4251528)))
                     (E 22 0 0 296200 531441))
                    (F (E 22 1 1 2940115 9565938)
                     (E 22 10 0 5424169 6718464)))
                   (F (E 21 0 1 1744373 4782969)
                    (E 21 9 0 2904745 3359232)))
                  (F (E 20 8 0 805225 1679616)
                   (E 20 0 1 1561496 1594323))))))
              (E 15 0 1 49667 59049)))
            (E 13 0 1 17015 19683)))
          (E 11 1 1 4189 4374)))))
      (E 7 0 1 200 243)))
    (E 5 0 1 64 81)))
  (F (F (F (E 6 1 1 13 162)
     (E 6 2 0 7 12))
    (E 5 0 0 2 3))
   (F (F (E 6 3 2 5 24)
     (F (E 7 0 1 86 243)
      (F (F (F (F (E 11 0 0 13 243)
          (F (E 12 4 1 3227 11664)
           (E 12 2 0 755 972)))
         (F (E 11 1 1 1327 4374)
          (E 11 12 2 3291 4096)))
        (F (E 10 11 2 731 2048)
         (E 10 0 1 1874 2187)))
       (E 8 0 1 676 729))))
    (E 5 0 1 74 81))))

theorem valid_extra : check extra ⟨3,12⟩=true := by decide +kernel


/-- One interval works for units and nonunits. At four leaves the minus
comparison is taken an extra step so that the parameter is halved. -/
theorem all_inputs (inv : Inv P) (pool : Pool P R) (p : 0 < u)
    (room : 6*(fee*u) ≤ 7*R) : P u ↔ P 1 := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases unit : u%3≠0
    · exact interval inv pool p unit room
    have prior (n : ℕ) (np : 0 < n) (lt : n < u) : P n ↔ P 1 :=
      ih n lt np ((Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left fee lt.le)).trans room)
    by_cases ev : u%2=0
    · have a:=inv u
      rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr ev)] at a
      exact a.trans (prior _ (by omega) (by omega))
    by_cases lo : u%4=1
    · have a:=inv u
      rw [OneFamilyRetainedSource.step_odd (show u%2=1 by omega)] at a
      have b:=inv ((3*u+1)/2)
      rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega : ((3*u+1)/2)%2=0))] at b
      exact a.trans (b.trans (prior _ (by omega) (by omega)))
    have rt:=sound valid_extra (u/12)
    rw [show value ⟨3,12⟩ (u/12)=u by dsimp [value];omega] at rt
    obtain ⟨v,vp,lt,o|⟨small,hits⟩⟩:=rt
    · exact (o.labels inv).trans (prior v vp lt)
    have cash : fee*v ≤ R := by
      have a:=Nat.mul_le_mul_left fee small.le
      rw [Nat.mul_left_comm fee 7,Nat.mul_left_comm fee 6] at a
      exact Nat.le_of_mul_le_mul_left (a.trans room) (by decide : 0 < 7)
    obtain ⟨z,zp,_,le,left,right⟩:=offer inv pool vp cash
    have e:=prior z zp (le.trans_lt lt)
    rcases hits with h|h|h
    · exact (h.labels inv).trans (left.trans e)
    · exact (h.labels inv).trans (right.trans e)
    rw [show fee=K*2^666 from rfl,Nat.mul_assoc] at cash
    have j:=(PowerSignRise.fifth inv (stock inv pool cash) vp le_rfl).1
    exact (h.labels inv).trans (j.symm.trans (left.trans e))

theorem small (inv : Inv P) (pool : Pool P R) (p : 0 < u) (cap : 2^995*u ≤ R) :
    P u ↔ P 1 := by
  apply all_inputs inv pool p
  have le := (Nat.mul_le_mul_right u price.2.1).trans cap
  exact (Nat.mul_le_mul_left 6 le).trans (Nat.mul_le_mul_right _ (by decide))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h n w, Head h → Origin old (parent h) n → Window fee (parent h) n w → False) :=
  Row314SignInterval.open_steps_iff offer

#print axioms price
#print axioms stock
#print axioms positive
#print axioms high
#print axioms reduce
#print axioms offer
#print axioms necessary
#print axioms unmarked
#print axioms interval
#print axioms leaf
#print axioms sound
#print axioms valid_extra
#print axioms all_inputs
#print axioms small
#print axioms open_steps_iff
end CollatzConjecture.PowerSignBudget
