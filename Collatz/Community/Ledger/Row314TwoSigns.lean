import Collatz.Community.Ledger.Row314UnitSingle

namespace CollatzConjecture.Row314TwoSigns
open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314UnitSingle (Root Early positions clock)
open Row314UnitCore (First minimum lift_to_unit)
open Row314OrbitSource (Orbit)
open Row314CriticalTransfer (Inv)
open Row314FourIntervalCore (sub sub_value)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxRecDepth 82000
set_option maxHeartbeats 65000000
set_option exponentiation.threshold 8192

/-- The carry is controlled even when the smaller index is divisible by three. -/
def Short (n w : ℕ) : Prop :=
  0 < w ∧ 7*w < 6*n ∧ (w%3 ≠ 0 ∨ w%2=0 ∨ 3*w+1 < 2*n)

def Hit (n : ℕ) : Prop :=
  ∃ w, Short n w ∧ (Orbit n (243*w-1) ∨ Orbit n (243*w+1))

def Reached (n : ℕ) : Prop :=
  (∃ z, Early n z ∧ Orbit n z) ∨ Hit n

inductive Branch where
  | leaf (i j tag : ℕ) (w : Form)
  | fork (a b : Branch)

/-- Tags zero and two are the signs. Tag one is ordinary descent. -/
def target (m : ℕ) (w : Form) : Form :=
  if m=1 then w else if m=0 then ⟨243*w.constant-1,243*w.slope⟩
  else ⟨243*w.constant+1,243*w.slope⟩

def Valid (x w : Form) (i j m : ℕ) : Prop :=
  0 < w.constant ∧ w.constant < x.constant ∧ w.slope ≤ x.slope ∧
  (if m=1 then w.constant%3≠0 ∧ w.slope%3=0 else
    7*w.constant < 6*x.constant ∧ 7*w.slope ≤ 6*x.slope ∧
      ((w.constant%3≠0 ∧ w.slope%3=0) ∨ (w.constant%2=0 ∧ w.slope%2=0) ∨
        (3*w.constant+1 < 2*x.constant ∧ 3*w.slope ≤ 2*x.slope))) ∧
  2^i ∣ x.slope ∧ 2^j ∣ (target m w).slope ∧
  endpoint x i=endpoint (target m w) j

instance (x w : Form) (i j m : ℕ) : Decidable (Valid x w i j m) := by
  unfold Valid
  split <;> infer_instance

def check : Branch → Form → Bool
  | .leaf i j m w, x => decide (Valid x w i j m)
  | .fork l r, x => check l (sub x 0 2) && check r (sub x 1 2)

variable {x w : Form} {i j m n u : ℕ} {P : ℕ → Prop}

theorem leaf (test : Valid x w i j m) (t : ℕ) : Reached (value x t) := by
  obtain ⟨pos,lt,le,side,l,r,e⟩ := test
  have a := clock x i t l
  have b := clock (target m w) j t r
  rw [e] at a
  have meet := a.chain b.rev
  have p : 0 < value w t := by unfold value;omega
  by_cases h : m=1
  · rw [if_pos h] at side
    rw [target,if_pos h] at meet
    exact .inl ⟨_,⟨p,fun no => side.1 ((mod_val w t 3 _ rfl side.2).symm.trans no),
      Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le)⟩,meet⟩
  rw [if_neg h] at side
  obtain ⟨l1,l2,q⟩ := side
  have sh : Short (value x t) (value w t) := by
    refine ⟨p,?_,?_⟩
    · simp only [value,Nat.mul_add,←Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le l1 (Nat.mul_le_mul_right _ l2)
    rcases q with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact .inl (fun no => a ((mod_val w t 3 _ rfl b).symm.trans no))
    · exact .inr (.inl (mod_val w t 2 _ a b))
    apply Or.inr
    apply Or.inr
    have g := Nat.mul_le_mul_right t b
    simp only [value,Nat.mul_add,←Nat.mul_assoc]
    omega
  refine .inr ⟨_,sh,?_⟩
  by_cases z : m=0
  · have eq : value (target m w) t=243*value w t-1 := by
      rw [target,if_neg h,if_pos z]
      simp only [value,Nat.mul_add,←Nat.mul_assoc]
      omega
    rw [eq] at meet
    exact .inl meet
  have eq : value (target m w) t=243*value w t+1 := by
    rw [target,if_neg h,if_neg z]
    simp only [value,Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [eq] at meet
  exact .inr meet

theorem sound {b : Branch} (ok : check b x=true) (t : ℕ) : Reached (value x t) := by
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

abbrev E (i j m a s : ℕ) := Branch.leaf i j m ⟨a,s⟩
abbrev F := Branch.fork

def twig7 : Branch :=
  (F (F (F (F (F (E 7 0 1 5 243)
        (F (E 8 0 1 190 729)
         (F (F (E 10 0 1 416 2187)
           (F (F (F (E 13 9 0 1193 13824)
              (E 13 0 1 11540 19683))
             (F (F (E 14 1 1 6619 39366)
               (E 14 10 0 18473 27648))
              (F (F (E 15 12 0 2569 12288)
                (E 15 2 0 6203 8748))
               (E 14 0 0 2008 2187))))
            (F (E 12 8 0 2921 6912)
             (E 12 0 1 6053 6561))))
          (F (F (F (E 12 2 0 107 972)
             (E 12 4 1 7115 11664))
            (E 11 0 0 175 243))
           (F (F (F (F (F (F (E 16 0 1 2603 177147)
                 (E 16 17 0 67462 131072))
                (F (F (E 17 0 0 2605 19683)
                  (F (E 18 9 0 39337 124416)
                   (E 18 2 0 64259 78732)))
                 (F (E 17 1 1 135463 354294)
                  (E 17 18 0 231302 262144))))
               (F (E 15 16 0 18310 65536)
                (E 15 0 1 46022 59049)))
              (E 13 0 1 12155 19683))
             (E 12 3 2 1429 1944))
            (E 11 1 1 4243 4374))))))
       (E 6 3 2 13 24))
      (E 5 0 1 47 81))
     (F (E 5 0 0 1 3)
      (F (E 6 1 1 67 162)
       (E 6 2 0 11 12))))
    (F (E 4 0 1 11 27)
     (F (E 5 0 1 37 81)
      (F (F (F (F (E 9 3 2 13 216)
          (F (F (F (F (F (E 14 7 2 545 31104)
               (F (F (F (F (F (E 19 0 0 955 59049)
                    (F (E 20 2 0 60959 236196)
                     (E 20 4 1 2148683 2834352)))
                   (F (E 19 10 0 198697 746496)
                    (E 19 1 1 814351 1062882)))
                  (F (E 18 0 1 150050 531441)
                   (E 18 9 0 292009 373248)))
                 (E 16 0 1 111493 177147))
                (E 15 0 1 44804 59049)))
              (E 13 0 1 10531 19683))
             (E 12 0 1 3740 6561))
            (F (F (F (E 14 0 0 175 2187)
               (F (E 15 9 0 4009 13824)
                (E 15 2 0 6911 8748)))
              (F (E 14 1 1 12991 39366)
               (F (E 15 3 2 7261 17496)
                (F (F (F (F (E 19 17 0 67462 1179648)
                    (E 19 1 1 592225 1062882))
                   (F (F (E 20 8 0 85993 559872)
                     (E 20 18 0 1542022 2359296))
                    (F (F (E 21 2 0 142991 708588)
                      (E 21 9 0 785833 1119744))
                     (E 20 0 0 160069 177147))))
                  (F (E 18 16 0 214918 589824)
                   (E 18 0 1 459365 531441)))
                 (E 16 0 1 169619 177147)))))
             (F (F (F (E 15 0 1 6053 59049)
                (E 15 8 0 37481 62208))
               (F (F (E 16 0 1 31223 177147)
                 (E 16 9 0 84137 124416))
                (F (F (E 17 0 0 4195 19683)
                  (F (E 18 12 0 39433 110592)
                   (E 18 2 0 67439 78732)))
                 (F (E 17 1 1 164083 354294)
                  (E 17 10 0 239657 248832)))))
              (E 13 0 1 17912 19683))))
           (E 10 0 1 1706 2187)))
         (E 8 0 1 452 729))
        (F (E 8 0 0 10 27)
         (F (E 9 2 0 47 108)
          (E 9 1 1 1363 1458))))
       (F (E 7 0 1 119 243)
        (F (E 8 0 1 361 729)
         (F (F (F (F (F (F (F (F (F (E 17 7 2 545 279936)
                  (F (F (F (F (E 21 0 1 150050 4782969)
                      (E 21 9 0 1785001 3359232))
                     (F (F (E 22 10 0 945193 6718464)
                       (E 22 1 1 6128761 9565938))
                      (F (F (E 23 23 2 1638655 8388608)
                        (E 23 2 0 1478135 2125764))
                       (E 22 0 0 473347 531441))))
                    (F (E 20 0 1 498614 1594323)
                     (E 20 8 0 1365097 1679616)))
                   (E 18 0 1 399098 531441)))
                 (E 16 0 1 89263 177147))
                (E 15 0 1 29984 59049))
               (F (F (F (F (E 18 9 0 4009 124416)
                   (E 18 2 0 41903 78732))
                  (E 17 0 0 11110 19683))
                 (F (F (E 18 3 2 24757 157464)
                   (F (F (E 20 15 0 436102 2654208)
                     (E 20 0 1 1059118 1594323))
                    (F (F (E 21 0 1 990806 4782969)
                      (E 21 16 0 3753862 5308416))
                     (F (F (E 22 17 0 2426758 10616832)
                       (E 22 1 1 6969517 9565938))
                      (F (F (E 23 8 0 1205737 5038848)
                        (E 23 18 0 15697798 21233664))
                       (F (F (E 24 2 0 1560167 6377292)
                         (E 24 9 0 7504297 10077696))
                        (E 23 0 0 1577245 1594323)))))))
                  (E 17 1 1 288553 354294)))
                (F (F (F (F (F (E 20 0 0 4195 177147)
                     (F (E 21 12 0 260617 995328)
                      (E 21 2 0 539831 708588)))
                    (F (E 20 11 0 136201 497664)
                     (E 20 10 0 1732649 2239488)))
                   (F (E 19 9 0 332969 1119744)
                    (E 19 1 1 847501 1062882)))
                  (F (E 18 0 1 183200 531441)
                   (E 18 8 0 472937 559872)))
                 (E 16 0 1 155693 177147))))
              (E 13 0 1 10454 19683))
             (E 12 3 2 1093 1944))
            (E 11 1 1 2731 4374))
           (F (E 11 0 0 91 243)
            (F (E 12 4 1 5099 11664)
             (E 12 2 0 911 972))))
          (F (E 10 0 1 1091 2187)
           (F (F (E 12 12 2 1023 4096)
             (E 12 0 1 4919 6561))
            (F (F (F (E 14 14 2 2047 16384)
               (E 14 1 1 24601 39366))
              (F (E 14 0 0 820 2187)
               (F (E 15 2 0 3827 8748)
                (F (E 16 0 1 83035 177147)
                 (E 16 3 2 16949 17496)))))
             (F (E 13 0 1 9839 19683)
              (E 13 13 2 8191 8192))))))))))))

theorem valid7 : check twig7 ⟨7,12⟩=true := by decide +kernel

def twig11 : Branch :=
  (F (F (F (E 5 0 1 10 81)
      (E 5 3 2 5 8))
     (E 4 0 1 20 27))
    (F (F (E 5 0 1 20 81)
      (E 5 2 0 3 4))
     (E 4 0 0 1 1)))

theorem valid11 : check twig11 ⟨11,12⟩=true := by decide +kernel

/-- At an ordinary minimum the two clocks reach one of just two signed
progressions. The smaller parameter need not be coprime to three. -/
theorem issue (h : Root n) : Hit n := by
  have a := positions h
  have reach : Reached n := by
    rcases (show n%12=7 ∨ n%12=11 by omega) with e|e
    · have eq : value ⟨7,12⟩ (n/12)=n := by dsimp [value];omega
      have hit := sound valid7 (n/12)
      rwa [eq] at hit
    have eq : value ⟨11,12⟩ (n/12)=n := by dsimp [value];omega
    have hit := sound valid11 (n/12)
    rwa [eq] at hit
  rcases reach with ⟨_,⟨p,v,l⟩,o⟩|ok
  · exact (h.2.2 _ p v l o).elim
  exact ok

theorem earlier (inv : Inv P) (f : First P n) (s : Short n u) : P u ↔ P 1 := by
  obtain ⟨p,l,q⟩ := s
  rcases q with unit|ev|small
  · exact f.prior u p unit (by omega)
  · obtain ⟨v,a,b,c,d⟩ := lift_to_unit inv (x:=u/2) (by omega)
    have h := inv u
    rw [shortcutStep,if_pos (Nat.even_iff.mpr ev)] at h
    exact h.trans (d.trans (f.prior v a b (by omega)))
  obtain ⟨v,a,b,c,d⟩ := lift_to_unit inv p
  exact d.trans (f.prior v a b (by omega))

def Pair (P : ℕ → Prop) (u : ℕ) :=
  (P (243*u-1) ↔ P u) ∧ (P (243*u+1) ↔ P u)

def Paid (P : ℕ → Prop) (n u : ℕ) :=
  ∃ v, Early n v ∧ (P (243*u-1) ↔ P v) ∧ (P (243*u+1) ↔ P v)

theorem escape (inv : Inv P) (f : First P n)
    (solve : ∀ u, Short n u → Paid P n u) : False := by
  obtain ⟨w,q,hit⟩ := issue (show Root n from ⟨f.large,f.unit,f.clean inv⟩)
  obtain ⟨v,⟨p,b,l⟩,neg,pos⟩ := solve w q
  apply f.differs
  have link : P n ↔ P v := by
    rcases hit with e|e
    · exact (e.labels inv).trans neg
    exact (e.labels inv).trans pos
  exact link.trans (f.prior v p b l)

/-- This statement takes only the sign actually reached by the ordinary
orbit. The proof of the earlier index works for every invariant. -/
theorem failed (inv : Inv P) (f : First P n) :
    ∃ w, Short n w ∧ (P w ↔ P 1) ∧
      ((Orbit n (243*w-1) ∧ ¬(P (243*w-1) ↔ P w)) ∨
       (Orbit n (243*w+1) ∧ ¬(P (243*w+1) ↔ P w))) := by
  obtain ⟨w,q,hit⟩ := issue (show Root n from ⟨f.large,f.unit,f.clean inv⟩)
  have a := earlier inv f q
  refine ⟨w,q,a,?_⟩
  rcases hit with e|e
  · exact .inl ⟨e,fun ok => f.differs ((e.labels inv).trans (ok.trans a))⟩
  exact .inr ⟨e,fun ok => f.differs ((e.labels inv).trans (ok.trans a))⟩

theorem interval {N : ℕ} (inv : Inv P)
    (pay : ∀ w, 0<w → 7*w < 6*N → Pair P w)
    (p : 0<u) (v : u%3≠0) (le : u≤N) : P u ↔ P 1 := by
  by_contra no
  obtain ⟨z,lt,f⟩ := minimum p v no
  obtain ⟨w,⟨wp,s,_⟩,_,bad⟩ := failed inv f
  have b := pay w wp (by omega)
  rcases bad with e|e
  · exact e.2 b.1
  exact e.2 b.2

def Remaining : Prop := ∀ n w, Root n → Short n w →
  (∀ z, Early n z → ReachesOne z) →
  (Orbit n (243*w-1) → ReachesOne (243*w-1)) ∧
  (Orbit n (243*w+1) → ReachesOne (243*w+1))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · intro done n w _ s _
    have ok := collatz_of_open_steps done.1 done.2
    have := s.1
    exact ⟨fun _ => ok _ (by omega),fun _ => ok _ (by omega)⟩
  intro solve
  have inv := reachesOne_shortcut_invariant
  apply open_steps_of_collatz
  intro x p
  obtain ⟨u,a,v,_,eq⟩ := lift_to_unit inv p
  by_contra no
  have bad : ¬(ReachesOne u ↔ ReachesOne 1) := fun h => no (eq.mpr (h.mpr ⟨0,rfl⟩))
  obtain ⟨n,_,f⟩ := minimum a v bad
  have r : Root n := ⟨f.large,f.unit,f.clean inv⟩
  obtain ⟨w,sh,hit⟩ := issue r
  have answer := solve n w r sh (fun z e => (f.prior z e.1 e.2.1 e.2.2).mpr ⟨0,rfl⟩)
  apply f.differs
  refine iff_of_true ?_ (show ReachesOne 1 from ⟨0,rfl⟩)
  rcases hit with e|e
  · exact (e.labels inv).mpr (answer.1 e)
  exact (e.labels inv).mpr (answer.2 e)

#print axioms sound
#print axioms valid7
#print axioms valid11
#print axioms issue
#print axioms earlier
#print axioms escape
#print axioms failed
#print axioms interval
#print axioms open_steps_iff
end CollatzConjecture.Row314TwoSigns
