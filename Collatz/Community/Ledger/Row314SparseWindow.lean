import Collatz.Community.Ledger.Row314CommonSparse
import Collatz.Community.Ledger.Row314Ray29Window

namespace CollatzConjecture.Row314SparseWindow
open Row314CriticalTransfer (Active Valid Inv Distinct)
open Row314CriticalOriginal (old L lp original_distinct two_original)
open Row314CommonRank (Below)
open Row314CommonSparse (cost Paid Needed earlier protected_at)
open Row314BasinMinimum (Along least least_spec least_le root_value linked origin_active max_eq)
open Row314OrbitRank (Origin Agree assigned represented)
open Row314Ray29Transfer (B)
open Row314Ray29Window (x y left right arms exact_size)
open Row314UnitContacts (price29)
open ThreeLowPairRank (Q)
set_option maxRecDepth 62000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 8192

variable {U V : ℕ → ℕ} {b n c z t k m : ℕ} {P : ℕ → Prop}

/-- Compare the buyers of the same first unit under two orders. The
buyers need not be the same integer or the endpoints of the same link. -/
theorem compare (q : Origin U b n) (r : Origin V c n)
    (bound : ∀ i, U i ≤ k*V i) : U b ≤ k*V c := by
  obtain ⟨P,inv,low,_,f⟩ := q.obstruction
  have v := (origin_active r).1
  by_contra! lt
  have below : Below V P c := by
    intro d p u l
    exact low d p u ((bound d).trans_lt ((Nat.mul_le_mul_left k l.le).trans_lt lt))
  have hit : Q P c := low _ v.1 v.2 ((bound c).trans_lt lt)
  exact f.differs ((linked r inv below f.prior).mp hit)

theorem protected_price (t : ℕ) : cost (B t)=1729*old (B t) :=
  protected_at (b:=B t) (by unfold B;omega)

theorem price (t : ℕ) : cost (B t)=1729*(L*B t) := by
  rw [protected_price,price29]

theorem agrees (i : Inv P) (l : Below cost P (B t)) (p : 0<z)
    (small : 1917*z ≤ B t) : P z ↔ P 1 := by
  apply Row314CommonSparse.interval i l p
  rw [price]
  calc
    1917*(L*(1729*z)) = 1729*(L*(1917*z)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)

theorem high (i : Inv P) (l : Below cost P (B t)) : P (y t) ↔ P 1 := by
  have pos : 0<y t := (exact_size t).2.2.1
  have small : 7281*y t<B t := (exact_size t).2.2.2.2.2.2.1
  exact agrees (z:=y t) i l pos
    ((Nat.mul_le_mul_right (y t) (by decide : (1917:ℕ)≤7281)).trans small.le)

def Exit (t : ℕ) : Prop :=
  ∃ z, 0<z ∧ 1917*z ≤ B t ∧ Along cost (B t) (x t) z

theorem paid_iff : Paid (B t) ↔ Exit t := by
  constructor
  · intro paid
    refine ⟨1,by decide,by unfold B;omega,?_⟩
    intro P i l
    exact ((arms i t).mp (paid P i l)).trans (high i l)
  rintro ⟨z,p,small,e⟩ P i l
  exact (arms i t).mpr ((e P i l).trans ((agrees i l p small).trans (high i l).symm))

theorem transport {u : ℕ} (p : Along old (B t) z u) : Along cost (B t) z u :=
  fun P i l => p P i (earlier (protected_price t) l)

theorem pay_from_old (p : 0<z) (small : 1917*z ≤ B t)
    (e : Along old (B t) (x t) z) : Paid (B t) :=
  paid_iff.mpr ⟨z,p,small,transport e⟩

theorem floor (q : Origin cost (B t) n) : B t < 1917*n := by
  obtain ⟨P,i,l,_,f⟩ := q.obstruction
  exact lt_of_not_ge (fun h => f.differs (agrees i l (by have := f.large;omega) h))

theorem first (q : Origin cost (B t) n) : Along cost (B t) n (x t) := by
  have p : 0<B t := by unfold B;omega
  have u : 0<9*B t-1 := by omega
  have small : least cost (B t) (9*B t-1) ≤ 1 :=
    least_le u ⟨by decide,by decide,fun _ i l => (right i t).trans (high i l)⟩
  have big := q.root.1
  have a := max_eq q
  have eq : least cost (B t) (B t)=n := by omega
  have h := (least_spec cost (B t) p).2.2
  rw [eq] at h
  exact h.rev.chain (fun _ i _ => left i t)

theorem squeeze {a b c m : ℕ} (eq : 16*b=2187*a+2923)
    (ylt : 7281*c<b) (hi : b<1917*m) (lo : m≤a) :
    136*m<b ∧ b<1917*m ∧ 3*c < m ∧ m≤a := by omega

theorem bounds (q : Origin cost (B t) n) :
    136*n<B t ∧ B t<1917*n ∧ 3*y t<n ∧ n≤x t := by
  have pos : 0<n := by have := q.root.1; omega
  have px : 0<x t := (exact_size t).2.2.1.trans (exact_size t).2.2.2.1
  have ux : x t%3≠0 := ne_of_eq_of_ne (exact_size t).2.2.2.2.1 (by decide)
  have l : n≤x t := (root_value q).symm.le.trans
    (least_le pos ⟨px,ux,first q⟩)
  exact squeeze (exact_size t).1 (exact_size t).2.2.2.2.2.2.1 (floor q) l

theorem old_rep (q : Origin cost (B t) n) :
    ∃ c, Origin old c n ∧ L*B t ≤ old c ∧
      ((old c=L*c ∧ B t≤c) ∨ (old c=c ∧ L*B t≤c)) := by
  obtain ⟨c,r,_⟩ := represented original_distinct q.root
  have d := compare q r Row314CommonSparse.ceiling
  rw [price] at d
  have l : L*B t ≤ old c := Nat.le_of_mul_le_mul_left d (by decide)
  refine ⟨c,r,l,?_⟩
  rcases (two_original (origin_active r)).2 with h|h
  · exact .inr ⟨h,l.trans_eq h⟩
  exact .inl ⟨h,Nat.le_of_mul_le_mul_left (l.trans_eq h) lp⟩

theorem compare_first (q : Origin cost (B t) n) (p : Origin old (B t) m) : n ≤ m := by
  obtain ⟨P,i,l,_,f⟩ := q.obstruction
  by_contra! lt
  have v := p.root
  have low := earlier (protected_price t) l
  have small : P m ↔ P 1 := f.prior m (by have := v.1;omega) v.2.1 lt
  have g : Agree P m := fun a pos u h => f.prior a pos u (h.trans lt)
  have hit := (linked p i low g).mpr small
  exact f.differs (((first q P i l).trans ((arms i t).mp hit)).trans (high i l))

def Remaining : Prop :=
  (∀ t, Exit t) ∧
  ∀ d, Valid d → Needed d → (∀ t, d≠B t) → Paid d

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · intro done
    have all := collatz_of_open_steps done.1 done.2
    have paid (b : ℕ) (v : Valid b) : Paid b := by
      intro P i _
      have lab (z : ℕ) (pos : 0<z) : P z ↔ P 1 := by
        obtain ⟨j,e⟩ := (reachesOne_iff_shortcut z).mp (all z pos)
        have u := Row314PositiveFloor.line i j z
        rwa [e] at u
      exact (lab b v.1).trans (lab (9*b-1) (by have := v.1;omega)).symm
    exact ⟨fun t => paid_iff.mp (paid (B t) ⟨by unfold B;omega,by unfold B;omega⟩),
      fun d v _ _ => paid d v⟩
  intro s
  apply Row314CommonSparse.open_steps_iff.mpr
  intro d v g
  have pay : Paid d := by
    by_cases e : ∃ t, d=B t
    · obtain ⟨t,rfl⟩ := e
      exact paid_iff.mpr (s.1 t)
    exact s.2 d v g (fun t q => e ⟨t,q⟩)
  exact pay ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant

#print axioms compare
#print axioms protected_price
#print axioms high
#print axioms paid_iff
#print axioms transport
#print axioms pay_from_old
#print axioms first
#print axioms bounds
#print axioms old_rep
#print axioms compare_first
#print axioms open_steps_iff
end CollatzConjecture.Row314SparseWindow
