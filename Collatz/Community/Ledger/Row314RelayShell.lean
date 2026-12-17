import Collatz.Community.Ledger.Row314RelayRay
import Collatz.Community.Ledger.Row314UnitCore

/-!
A movable finite interval of comparisons suffices for all earlier units.
An adjacent change within the interval would keep losing a factor of two
while remaining within the same interval.
-/
namespace CollatzConjecture.Row314RelayShell
open Row314CriticalTransfer (Inv)
open Row314RelayRay (f g Adj even_f odd_f even_g odd_g)
open Row314RelayPositive (unit_pow double_pow)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

variable {P : ℕ → Prop} {n d t x y k : ℕ}

def Band (P : ℕ → Prop) (n : ℕ) :=
  ∀ t, n≤ t+1 → t+1≤6*n → Adj P t

def Cut (P : ℕ → Prop) (n d : ℕ) : Prop :=
  2*n≤ d ∧ d≤6*n ∧ ¬(g P (d-1) ↔ g P d)

theorem shift (p : 0< n) (i : Inv P) (a : Band P n) (h : Cut P n d) :
    ∃ s, d=2*s ∧ (Cut P n s ∨ Cut P n (3*s)) := by
  obtain ⟨l,r,w⟩:=h
  by_cases z : d%2=1
  · obtain ⟨s,e⟩ : ∃ s, d=2*s+1 := ⟨d/2,by omega⟩
    apply False.elim
    apply w
    rw [e,show 2*s+1-1=2*s by omega]
    exact (even_g i s).trans ((a s (by omega) (by omega)).trans
      ((odd_f i s).symm.trans (a _ (by omega) (by omega))))
  obtain ⟨s,e⟩ : ∃ s, d=2*s := ⟨d/2,by omega⟩
  refine ⟨s,e,?_⟩
  rw [e] at w
  have b : 2*s-1=2*(s-1)+1 := by omega
  by_cases m : 4*n≤ d
  · left
    refine ⟨by omega,by omega,fun c => w ?_⟩
    rw [b]
    exact (a _ (by omega) (by omega)).symm.trans ((odd_f i (s-1)).trans
      (c.trans ((a s (by omega) (by omega)).symm.trans (even_g i s).symm)))
  right
  refine ⟨by omega,by omega,fun c => w ?_⟩
  rw [b]
  have z:=odd_g i (s-1)
  rw [show 3*(s-1)+2=3*s-1 by omega] at z
  exact z.trans (c.trans ((even_f i s).symm.trans (a _ (by omega) (by omega))))

theorem strip (k d : ℕ) (h : 2^k∣3*d) : 2^k∣d := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,e⟩:=h
    rw [pow_succ',Nat.mul_assoc] at e
    obtain ⟨v,b⟩ : ∃ v, d=2*v := ⟨d/2,by omega⟩
    rw [b,pow_succ']
    obtain ⟨q,f⟩:=ih v ⟨u,by omega⟩
    exact ⟨q,by rw [Nat.mul_assoc,f]⟩

theorem divisible (p : 0< n) (i : Inv P) (a : Band P n)
    (h : Cut P n d) (k : ℕ) : 2^k ∣ d := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨s,e,c⟩:=shift p i a h
    have v : 2^k ∣ s := by
      rcases c with c|c
      · exact ih c
      exact strip k s (ih c)
    obtain ⟨q,f⟩:=v
    exact ⟨q,by rw [e,pow_succ',Nat.mul_assoc,f]⟩

theorem across (p : 0< n) (i : Inv P) (a : Band P n)
    (l : 2*n≤ d) (r : d≤6*n) : g P (d-1) ↔ g P d := by
  by_contra no
  have b:=divisible p i a (d:=d) ⟨l,r,no⟩ (Nat.log 2 d+1)
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) d).not_ge
    (Nat.le_of_dvd (by omega) b)

theorem flat (p : 0< n) (i : Inv P) (a : Band P n)
    (l : 2*n≤ t) (r : t≤6*n) : g P t ↔ g P (2*n) := by
  induction t, l using Nat.le_induction with
  | base => exact Iff.rfl
  | succ t l ih =>
    have e:=across p i a (d:=t+1) (by omega) r
    rw [Nat.add_sub_cancel] at e
    exact e.symm.trans (ih (by omega))

theorem binary_hit (p : 0< n) (q : 0< x) (l : x≤6*n) :
    ∃ j : ℕ, 6*n≤2^j*x ∧ 2^j*x<12*n := by
  have e : ∃ j, 6*n≤2^j*x := by
    refine ⟨Nat.log 2 (6*n)+1,?_⟩
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le.trans
      (Nat.le_mul_of_pos_right _ q)
  refine ⟨Nat.find e,Nat.find_spec e,?_⟩
  by_cases z : Nat.find e=0
  · rw [z,pow_zero,one_mul];omega
  obtain ⟨j,h⟩:=Nat.exists_eq_succ_of_ne_zero z
  have b : ¬6*n≤2^j*x := Nat.find_min e (show j< Nat.find e by omega)
  rw [h,pow_succ',Nat.mul_assoc]
  omega

theorem label (p : 0< n) (i : Inv P) (a : Band P n)
    (u : x%3≠0) (l : x≤6*n) : P x ↔ g P (2*n) := by
  obtain ⟨j,s,b⟩:=binary_hit p (by omega : 0< x) l
  have w:=unit_pow u j
  let t:=2^j*x/3
  have v : 2*n≤ t := by dsimp [t];omega
  have h : t+1≤6*n := by dsimp [t];omega
  apply (double_pow i j x).symm.trans
  apply Iff.trans _ (flat p i a v (by omega))
  rcases (show 2^j*x=3*t+1 ∨ 2^j*x=3*t+2 by dsimp [t];omega) with r|r
  · rw [r];exact a t (by omega) h
  rw [r];exact Iff.rfl

theorem constant_below (p : 0< n) (i : Inv P) (a : Band P n)
    (u : x%3≠0) (l : x≤6*n) : P x ↔ P 1 :=
  (label p i a u l).trans (label p i a (x:=1) (by decide) (by omega)).symm

theorem miss (i : Inv P) (u : x%3≠0) (h : ¬(P x ↔ P 1))
    (p : 0< n) (b : x≤6*n) : ∃ t, n≤ t+1 ∧ t+1≤6*n ∧ ¬Adj P t := by
  by_contra no
  exact h (constant_below p i (fun t l r => Classical.byContradiction fun a => no ⟨t,l,r,a⟩) u b)

theorem complete (i : Inv P) (h : ∀ N, ∃ n, N≤ n ∧ Band P n) (x : ℕ) (q : 0< x) :
    P x ↔ P 1 := by
  obtain ⟨y,p,z,_,a⟩:=Row314UnitCore.lift_to_unit i q
  obtain ⟨n,l,b⟩:=h y
  exact a.trans (constant_below (by omega) i b z (by omega))

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ N, ∃ n, N≤ n ∧ Band ReachesOne n := by
  constructor
  · intro done N
    have h:=collatz_of_open_steps done.1 done.2
    exact ⟨N,le_rfl,fun t _ _ => iff_of_true (h (3*t+1) (by omega)) (h (3*t+2) (by omega))⟩
  intro h
  exact open_steps_of_collatz fun x p =>
    (complete reachesOne_shortcut_invariant h x p).mpr ⟨0,rfl⟩

#print axioms shift
#print axioms strip
#print axioms divisible
#print axioms across
#print axioms flat
#print axioms binary_hit
#print axioms label
#print axioms constant_below
#print axioms miss
#print axioms complete
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayShell
