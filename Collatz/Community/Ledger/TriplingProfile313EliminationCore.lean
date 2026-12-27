import Collatz.Community.Ledger.TriplingChargedClassRank

/-! The one-tier affine certificate interface for profile (3;1,3).
The certificate may use six other physical rows below4096B, or its own row
strictly below B. No larger-parent induction premise is assumed. The finite
data and the actual rank/client are supplied in separate modules. -/
namespace CollatzConjecture.TriplingProfile313Elimination
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Q (P : Nat → Prop) (c : Nat) : Prop := P c ↔ P (9*c-1)
def K : Nat := 4096

theorem target_iff {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : Nat) :
    Q P (118+288*k) ↔ (P (59+144*k) ↔ P (199+486*k)) := by
  have e0 : Even (118+288*k) := ⟨59+144*k,by ring⟩
  have s0 : shortcutStep (118+288*k)=59+144*k := by
    rw [shortcutStep,if_pos e0]; omega
  have o1 : ¬Even (1061+2592*k) := by
    rw [Nat.not_even_iff_odd]; exact ⟨530+1296*k,by ring⟩
  have s1 : shortcutStep (1061+2592*k)=1592+3888*k := by
    rw [shortcutStep,if_neg o1]; omega
  have e2 : Even (1592+3888*k) := ⟨796+1944*k,by ring⟩
  have s2 : shortcutStep (1592+3888*k)=796+1944*k := by
    rw [shortcutStep,if_pos e2]; omega
  have e3 : Even (796+1944*k) := ⟨398+972*k,by ring⟩
  have s3 : shortcutStep (796+1944*k)=398+972*k := by
    rw [shortcutStep,if_pos e3]; omega
  have e4 : Even (398+972*k) := ⟨199+486*k,by ring⟩
  have s4 : shortcutStep (398+972*k)=199+486*k := by
    rw [shortcutStep,if_pos e4]; omega
  have hb : P (118+288*k) ↔ P (59+144*k) := s0 ▸ hp _
  have hv : P (9*(118+288*k)-1) ↔ P (199+486*k) := by
    rw [show 9*(118+288*k)-1=1061+2592*k by omega]
    exact (s1 ▸ hp _).trans ((s2 ▸ hp _).trans ((s3 ▸ hp _).trans (s4 ▸ hp _)))
  unfold Q
  rw [hb,hv]

def helpers : List (Nat × Nat) :=
  [(288,244),(288,28),(576,568),(144,91),(288,82),(576,460)]
def inU (n : Nat) : Bool := helpers.any (fun c => n%c.1 == c.2)
def resU (x : Form) : Bool :=
  helpers.any (fun c => decide (x.1%c.1=c.2 ∧ x.2%c.1=0))
def resOwn (x : Form) : Bool := decide (x.1%288=118 ∧ x.2%288=0)
def gateOK (pa ps : Nat) (x : Form) : Bool :=
  (resU x || (resOwn x && decide (x.1<pa ∧ x.2≤ps))) &&
    decide (x.1<K*pa ∧ x.2≤K*ps)

theorem resU_sound {x : Form} (h : resU x=true) (k : Nat) : inU (value x k)=true := by
  obtain ⟨c,hc,ok⟩ := List.any_eq_true.mp h
  have hm : x.1%c.1=c.2 ∧ x.2%c.1=0 := of_decide_eq_true ok
  apply List.any_eq_true.mpr
  exact ⟨c,hc,by simpa only [beq_iff_eq,value] using test_mod x.1 x.2 k c.1 c.2 hm.1 hm.2⟩

structure Hyps (P : Nat → Prop) (B : Nat) : Prop where
  prof : ∀ c, 0<c → c%9=1 → inU c=true → c<K*B → Q P c
  target : ∀ c, 0<c → c%288=118 → c<B → Q P c

theorem gate_sound {P : Nat → Prop} {pa ps k : Nat} (H : Hyps P (pa+ps*k))
    (x : Form) (pos : 0<value x k) (adm : value x k%9=1)
    (ok : gateOK pa ps x=true) : Q P (value x k) := by
  obtain ⟨choice,bound⟩ := Bool.and_eq_true_iff.mp ok
  have bound' : x.1<K*pa ∧ x.2≤K*ps := of_decide_eq_true bound
  have price : value x k<K*(pa+ps*k) := by
    calc value x k = x.1+x.2*k := rfl
      _ < K*pa+(K*ps)*k := Nat.add_lt_add_of_lt_of_le bound'.1
        (Nat.mul_le_mul_right k bound'.2)
      _ = K*(pa+ps*k) := by ring
  rcases Bool.or_eq_true_iff.mp choice with u|own
  · exact H.prof _ pos adm (resU_sound u k) price
  · obtain ⟨ownClass,small⟩ := Bool.and_eq_true_iff.mp own
    have hc : x.1%288=118 ∧ x.2%288=0 := of_decide_eq_true ownClass
    have sz : x.1<pa ∧ x.2≤ps := of_decide_eq_true small
    apply H.target _ pos (test_mod x.1 x.2 k 288 118 hc.1 hc.2)
    exact Nat.add_lt_add_of_lt_of_le sz.1 (Nat.mul_le_mul_right k sz.2)

inductive Cert where
  | leaf (l r : Nat)
  | two (l r : Cert)
  | three (l m r : Cert)

def leafOK (look : Nat → List Nat) (a s l r : Nat) : Bool :=
  match follow (gateOK (118+288*a) (288*s)) (59+144*a,144*s) (look l),
        follow (gateOK (118+288*a) (288*s)) (199+486*a,486*s) (look r) with
  | some x,some y => decide (x=y)
  | _,_ => false

def check (look : Nat → List Nat) : Cert → Nat → Nat → Bool
  | .leaf l r,a,s => leafOK look a s l r
  | .two l r,a,s => check look l a (2*s) && check look r (a+s) (2*s)
  | .three l m r,a,s =>
      check look l a (3*s) && check look m (a+s) (3*s) && check look r (a+2*s) (3*s)

theorem leaf_sound {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {look : Nat → List Nat} {a s l r k : Nat}
    (h : leafOK look a s l r=true) (H : Hyps P (118+288*(a+s*k))) :
    Q P (118+288*(a+s*k)) := by
  have eqB : (118+288*a)+(288*s)*k=118+288*(a+s*k) := by ring
  have Ht : Hyps P ((118+288*a)+(288*s)*k) := eqB.symm ▸ H
  have gate : ∀ c : Form, 0<value c k → value c k%9=1 →
      gateOK (118+288*a) (288*s) c=true →
      (P (value c k) ↔ P (9*value c k-1)) :=
    fun c pc ac ok => gate_sound Ht c pc ac ok
  rw [target_iff hp]
  unfold leafOK at h
  split at h
  · rename_i x y hx hy
    have eq : x=y := of_decide_eq_true h
    have lu := walk_label hp gate _ _ _ hx
    have lv := walk_label hp gate _ _ _ hy
    have vu : value (59+144*a,144*s) k=59+144*(a+s*k) := by
      simp only [value]; ring
    have vv : value (199+486*a,486*s) k=199+486*(a+s*k) := by
      simp only [value]; ring
    rw [vu] at lu
    rw [vv,←eq] at lv
    exact lu.trans lv.symm
  · exact absurd h (by simp)

theorem check_sound {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (look : Nat → List Nat) :
    ∀ (t : Cert) (a s k : Nat), check look t a s=true →
      Hyps P (118+288*(a+s*k)) → Q P (118+288*(a+s*k))
  | .leaf l r,a,s,k,h,H => leaf_sound hp h H
  | .two l r,a,s,k,h,H => by
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look l a (2*s) j hl H
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look r (a+s) (2*s) j hr H
  | .three l m r,a,s,k,h,H => by
    obtain ⟨hlm,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp hlm
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look l a (3*s) j hl H
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look m (a+s) (3*s) j hm H
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look r (a+2*s) (3*s) j hr H

#print axioms check_sound
end CollatzConjecture.TriplingProfile313Elimination
