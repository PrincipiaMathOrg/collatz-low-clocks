import Collatz.Community.Ledger.Row314FourRestricted
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

namespace CollatzConjecture.Row314PhysicalCore
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314FourIntervalCore (Tree Gate sub sub_value clock_label)
open Row314CriticalTransfer (Inv)
open TriplingOneFamilySparseRequests (RequestRay Q source parent SourceRule RayBounds rayOK)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 90000
set_option maxHeartbeats 90000000

def enter (g : Gate) : Form :=
  endpoint (if g.reverse then upper g.atIndex else g.atIndex) g.clock

def leave (g : Gate) : Form :=
  endpoint (if g.reverse then g.atIndex else upper g.atIndex) g.clock

def ask (f : Form) (g : Gate) : RequestRay :=
  ⟨f.constant,f.slope,g.atIndex.constant,g.atIndex.slope⟩

def rows : Tree → Form → List RequestRay
  | .leaf _ _ _ gs, x => gs.map (ask x)
  | .fork l r, x => rows l (sub x 0 2) ++ rows r (sub x 1 2)
  | .thirds l c r, x => rows l (sub x 0 3) ++ (rows c (sub x 1 3) ++ rows r (sub x 2 3))

def check (y : Form) : Form → List Gate → Bool
  | x, [] => decide (x=y)
  | x, g::gs => decide (0<g.atIndex.constant ∧ 2^g.clock ∣ g.atIndex.slope ∧ x=enter g) &&
      check y (leave g) gs

def audit : Tree → Form → Bool
  | .leaf i z j gs, x =>
    decide (0<z.constant ∧ z.constant<x.constant ∧ z.slope≤x.slope ∧ 2^i ∣ x.slope ∧ 2^j ∣ z.slope) &&
      check (endpoint z j) (endpoint x i) gs
  | .fork l r, x => audit l (sub x 0 2) && audit r (sub x 1 2)
  | .thirds l c r, x =>
    audit l (sub x 0 3) && audit c (sub x 1 3) && audit r (sub x 2 3)

def Pays (P : ℕ → Prop) (n : ℕ) (rs : List RequestRay) : Prop :=
  ∀ r∈rs, ∀ t, source r t=n → Q P (parent r t)

def Smaller (P : ℕ → Prop) (n : ℕ) : Prop := ∃ z, 0<z ∧ z<n ∧ (P n ↔ P z)

variable {P : ℕ → Prop} {t n : ℕ} {x y f : Form} {a b : List RequestRay}

theorem Pays.split (h : Pays P n (a++b)) : Pays P n a ∧ Pays P n b :=
  ⟨fun q mem => h q (List.mem_append.mpr (.inl mem)),
   fun q mem => h q (List.mem_append.mpr (.inr mem))⟩

theorem leg (inv : Inv P) {g : Gate} (pos : 0<g.atIndex.constant)
    (dvd : 2^g.clock ∣ g.atIndex.slope) (hit : Q P (value g.atIndex t)) :
    P (value (enter g) t) ↔ P (value (leave g) t) := by
  have l := clock_label inv g.atIndex g.clock t dvd
  have r := clock_label inv (upper g.atIndex) g.clock t (dvd_mul_of_dvd_right dvd 9)
  rw [upper_value g.atIndex t pos] at r
  have pair := l.symm.trans (hit.trans r)
  unfold enter leave
  cases g.reverse
  · exact pair
  · exact pair.symm

theorem path (inv : Inv P) {gs : List Gate} (ok : check y x gs=true)
    (paid : Pays P (value f t) (gs.map (ask f))) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true ok
    rw [eq]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pos,dvd,rfl⟩ := of_decide_eq_true head
    have hit : Q P (value g.atIndex t) :=
      paid (ask f g) (List.mem_cons_self ..) t rfl
    have rest : Pays P (value f t) (gs.map (ask f)) :=
      fun r rm => paid r (List.mem_cons_of_mem _ rm)
    exact (leg inv pos dvd hit).trans (ih tail rest)

theorem descend (inv : Inv P) {tr : Tree} (ok : audit tr x=true) (u : ℕ)
    (paid : Pays P (value x u) (rows tr x)) : Smaller P (value x u) := by
  induction tr generalizing x u with
  | leaf i z j gs =>
    obtain ⟨small,linked⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pos,lt,le,ai,bj⟩ := of_decide_eq_true small
    have walk := path inv linked (f:=x) (t:=u) paid
    exact ⟨value z u,by unfold value; omega,
      Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right u le),
      (clock_label inv x i u ai).trans (walk.trans (clock_label inv z j u bj).symm)⟩
  | fork l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [rows] at paid
    obtain ⟨pl,pr⟩ := paid.split
    rcases (show u=0+2*(u/2) ∨ u=1+2*(u/2) by omega) with e|e
    · have eq : value x u=value (sub x 0 2) (u/2) := by rw [sub_value,←e]
      rw [eq] at pl ⊢
      exact ih a (u/2) pl
    have eq : value x u=value (sub x 1 2) (u/2) := by rw [sub_value,←e]
    rw [eq] at pr ⊢
    exact jh b (u/2) pr
  | thirds l c r ih jh kh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp a
    rw [rows] at paid
    obtain ⟨pl,q⟩ := paid.split
    obtain ⟨pc,pr⟩ := q.split
    rcases (show u=0+3*(u/3) ∨ u=1+3*(u/3) ∨ u=2+3*(u/3) by omega) with e|e|e
    · have eq : value x u=value (sub x 0 3) (u/3) := by rw [sub_value,←e]
      rw [eq] at pl ⊢
      exact ih a (u/3) pl
    · have eq : value x u=value (sub x 1 3) (u/3) := by rw [sub_value,←e]
      rw [eq] at pc ⊢
      exact jh d (u/3) pc
    have eq : value x u=value (sub x 2 3) (u/3) := by rw [sub_value,←e]
    rw [eq] at pr ⊢
    exact kh b (u/3) pr

theorem position (inv : Inv P) (gt : 1<n) (no : ¬Smaller P n) :
    n%36=3 ∨ n%36=7 ∨ n%36=15 ∨ n%36=19 ∨ n%36=27 := by
  let D := fun z => (P n ↔ P z)
  have di : Inv D := by intro z; unfold D; rw [inv z]
  have least : ∀ z, 0<z → D z → n≤z :=
    fun z zp dz => le_of_not_gt (fun h => no ⟨z,zp,h,dz⟩)
  obtain ⟨f,t,w⟩ := Row314FourRestricted.position di gt Iff.rfl least
  have cls : ∀ r : Fin 36, r.val%4=3 → r.val%3≠2 → r.val%9≠4 →
      r.val=3 ∨ r.val=7 ∨ r.val=15 ∨ r.val=19 ∨ r.val=27 := by decide +kernel
  have h := cls ⟨n%36,Nat.mod_lt _ (by decide)⟩
  change n%36%4=3 → n%36%3≠2 → n%36%9≠4 →
    n%36=3 ∨ n%36=7 ∨ n%36=15 ∨ n%36=19 ∨ n%36=27 at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 4∣36),
      Nat.mod_mod_of_dvd _ (by decide : 3∣36),
      Nat.mod_mod_of_dvd _ (by decide : 9∣36)] at h
  exact h f t w

theorem at_row (inv : Inv P) {tr : Tree} {d : ℕ} (ok : audit tr ⟨d,36⟩=true)
    (eq : n%36=d) (paid : Pays P n (rows tr ⟨d,36⟩)) : Smaller P n := by
  have decomp : n=value ⟨d,36⟩ (n/36) := by rw [← eq]; exact (Nat.mod_add_div n 36).symm
  rw [decomp] at paid ⊢
  exact descend inv ok _ paid

theorem combine_bounds {K} (l : RayBounds a K) (r : RayBounds b K) :
    RayBounds (a++b) K := by
  intro q mem
  exact (List.mem_append.mp mem).elim (l q) (r q)

#print axioms leg
#print axioms path
#print axioms descend
#print axioms position
#print axioms at_row
end CollatzConjecture.Row314PhysicalCore
