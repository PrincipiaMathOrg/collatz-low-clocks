import Collatz.Community.Ledger.Row314WitnessBlocks
import Collatz.Community.Ledger.WalletFiveEqualRank

/-! # Straight and reversed links for the 532 mod 576 window

A row certifies a short list independent of the invariant. The positions
in the row are not bounded, and all comparisons lie in the stated window.
The data come from @uimspeedrun's Principia n-32a9a2bc71 (single.txt).
-/
namespace CollatzConjecture.WalletPathKernel
open Function
open Row314WitnessBlocks (fast_iter fast_iter_eq)
open WalletFiveEqualRank (Q)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

abbrev Label := ℕ × ℕ
def val (v : Label) (t : ℕ) := v.1 + v.2*t
def gap (i j : ℕ) := 2^i*3^j
def lo (x i j : ℕ) := fast_iter i 0 x (3^j)
def hi (x i j : ℕ) := lo (9*x-1) i (j+2)
def Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)
def Valid (x c : ℕ) := c%576=532 ∧ 35*x<c ∧ c≤2^21*x
def Witness (x : ℕ) := ∃ L : List ℕ, L.length≤28 ∧ (∀ c∈L, Valid x c) ∧
    ∀ P : ℕ → Prop, Inv P → (∀ c∈L, Q P c) → Q P x

variable {P : ℕ → Prop} {x i j t : ℕ}

theorem walk (inv : Inv P) (d n : ℕ) : P n ↔ P (shortcutStep^[d] n) := by
  induction d with
  | zero => rfl
  | succ d h =>
    rw [iterate_succ_apply']
    exact h.trans (inv _)

theorem norm_lo (inv : Inv P) (x i j t : ℕ) :
    P (x+gap i j*t) ↔ P (val (lo x i j) t) := by
  have h := Ray40Witness.iter_spec i 0 x (3^j) t
  simp only [Nat.zero_mod,Nat.zero_add] at h
  unfold lo val
  rw [fast_iter_eq,←h,show x+gap i j*t=x+3^j*(2^i*t) by unfold gap;ring]
  exact walk inv i _

theorem norm_hi (inv : Inv P) (pos : 0<x) (i j t : ℕ) :
    P (9*(x+gap i j*t)-1) ↔ P (val (hi x i j) t) := by
  have e : gap i (j+2) = 9*gap i j := by unfold gap;rw [pow_add];ring
  rw [show 9*(x+gap i j*t)-1=9*x-1+gap i (j+2)*t by rw [e,Nat.mul_assoc];omega]
  exact norm_lo inv _ _ _ _

/-- The low bit chooses the direction, five bits give i−6 and five give j−2.
    A row checks the actual stride, bounds and progression as natural numbers. -/
def a (u : ℕ) := 532+576*(u/2048)
def d (u : ℕ) := 6+u/2%32
def e (u : ℕ) := 2+u/64%32
def b (u : ℕ) := gap (d u) (e u)
def buy (t u : ℕ) := a u+b u*t
def low (u : ℕ) := lo (a u) (d u) (e u)
def high (u : ℕ) := hi (a u) (d u) (e u)
def src (u : ℕ) := if u%2=0 then low u else high u
def dst (u : ℕ) := if u%2=0 then high u else low u

def Fee (x s u : ℕ) := b u%576=0 ∧ 35*x<a u ∧ 35*s≤b u ∧
    a u≤2097152*x ∧ b u≤2097152*s

instance (x s u : ℕ) : Decidable (Fee x s u) := by unfold Fee;infer_instance

theorem price {s u : ℕ} (fee : Fee x s u) (t : ℕ) : Valid (x+s*t) (buy t u) := by
  obtain ⟨div,lb,ls,ub,us⟩ := fee
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero div
    unfold buy a
    rw [hq,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  · rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lb (Nat.mul_le_mul_right t ls)
  · rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add ub (Nat.mul_le_mul_right t us)

theorem edge (inv : Inv P) (t u : ℕ) (q : Q P (buy t u)) :
    P (val (src u) t) ↔ P (val (dst u) t) := by
  have p : 0<a u := by unfold a;omega
  have eq : P (val (low u) t) ↔ P (val (high u) t) :=
    (norm_lo inv _ _ _ _).symm.trans (q.trans (norm_hi inv p _ _ _))
  unfold src dst
  by_cases f : u%2=0
  · rw [if_pos f,if_pos f]
    exact eq
  · rw [if_neg f,if_neg f]
    exact eq.symm

def check (x s : ℕ) (v : Label) : List ℕ → Label → Bool
  | [], f => decide (f=v)
  | u::us, f => decide (Fee x s u ∧ f=src u) && check x s v us (dst u)

theorem within {s : ℕ} {v f : Label} (us : List ℕ)
    (ok : check x s v us f=true) (t : ℕ) :
    ∀ c ∈ us.map (buy t), Valid (x+s*t) c := by
  induction us generalizing f with
  | nil => simp
  | cons u us ih =>
    obtain ⟨fee,more⟩ := Bool.and_eq_true_iff.mp ok
    intro c hc
    rw [List.map_cons] at hc
    rcases List.mem_cons.mp hc with rfl|rest
    · exact price (of_decide_eq_true fee).1 t
    · exact ih more _ rest

theorem transfer (inv : Inv P) {s : ℕ} {v f : Label} (us : List ℕ)
    (ok : check x s v us f=true) (t : ℕ)
    (pay : ∀ c ∈ us.map (buy t), Q P c) : P (val f t) ↔ P (val v t) := by
  induction us generalizing f with
  | nil =>
    rw [show f=v from of_decide_eq_true ok]
  | cons u us ih =>
    obtain ⟨fee,more⟩ := Bool.and_eq_true_iff.mp ok
    rw [(of_decide_eq_true fee).2]
    refine (edge inv t u (pay _ (by simp))).trans (ih more ?_)
    exact fun c g => pay c (by rw [List.map_cons];exact List.mem_cons_of_mem _ g)

def Row (x i j : ℕ) := ∀ t, Witness (x+gap i j*t)

def leaf (x i j : ℕ) (us : List ℕ) :=
  decide (0<x ∧ us.length≤28) && check x (gap i j) (hi x i j) us (lo x i j)

theorem sound {us : List ℕ} (ok : leaf x i j us=true) : Row x i j := by
  intro t
  obtain ⟨bounds,chain⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pos,short⟩ := of_decide_eq_true bounds
  refine ⟨us.map (buy t),by simpa using short,within us chain t,?_⟩
  intro P inv pay
  exact (norm_lo inv x i j t).trans
    ((transfer inv us chain t pay).trans (norm_hi inv pos i j t).symm)

theorem two (left : Row x (i+1) j)
    (right : Row (x+gap i j) (i+1) j) : Row x i j := by
  intro t
  obtain ⟨q,h|h⟩ : ∃ q, t=2*q ∨ t=2*q+1 := ⟨t/2,by omega⟩
  · rw [h,show x+gap i j*(2*q)=x+gap (i+1) j*q by unfold gap;rw [pow_succ];ring]
    exact left q
  · rw [h,show x+gap i j*(2*q+1)=x+gap i j+gap (i+1) j*q by
      unfold gap;rw [pow_succ];ring]
    exact right q

theorem three (l : Row x i (j+1))
    (mid : Row (x+gap i j) i (j+1))
    (r : Row (x+2*gap i j) i (j+1)) : Row x i j := by
  intro t
  obtain ⟨q,h|h|h⟩ : ∃ q, t=3*q ∨ t=3*q+1 ∨ t=3*q+2 := ⟨t/3,by omega⟩
  · rw [h,show x+gap i j*(3*q)=x+gap i (j+1)*q by unfold gap;rw [pow_succ];ring]
    exact l q
  · rw [h,show x+gap i j*(3*q+1)=x+gap i j+gap i (j+1)*q by
      unfold gap;rw [pow_succ];ring]
    exact mid q
  · rw [h,show x+gap i j*(3*q+2)=x+2*gap i j+gap i (j+1)*q by
      unfold gap;rw [pow_succ];ring]
    exact r q

inductive Tree where
  | leaf (ops : List ℕ)
  | pair (l r : Tree)
  | triple (l mid r : Tree)

def validTree : Tree → ℕ → ℕ → ℕ → Bool
  | .leaf ops, a, i, j => leaf a i j ops
  | .pair l r, a, i, j => validTree l a (i+1) j &&
      validTree r (a+gap i j) (i+1) j
  | .triple l mid r, a, i, j => validTree l a i (j+1) &&
      (validTree mid (a+gap i j) i (j+1) &&
       validTree r (a+2*gap i j) i (j+1))

theorem tree_sound (tree : Tree) (ok : validTree tree x i j = true) : Row x i j := by
  induction tree generalizing x i j with
  | leaf ops =>
    rw [validTree] at ok
    exact sound ok
  | pair l r hl hr =>
    rw [validTree,Bool.and_eq_true_iff] at ok
    exact two (hl ok.1) (hr ok.2)
  | triple l mid r hl hm hr =>
    rw [validTree,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at ok
    exact three (hl ok.1) (hm ok.2.1) (hr ok.2.2)

theorem all_units (root : Row 1 0 2) {n : ℕ} (unit : n%9=1) : Witness n := by
  have sub := root (n/9)
  rw [show 1+gap 0 2*(n/9)=n by rw [show gap 0 2=9 by decide];omega] at sub
  exact sub

example : Row 334 0 6 := sound (us:=[958484]) (by decide +kernel)

#print axioms walk
#print axioms norm_lo
#print axioms norm_hi
#print axioms price
#print axioms edge
#print axioms within
#print axioms transfer
#print axioms sound
#print axioms two
#print axioms three
#print axioms tree_sound
#print axioms all_units
end CollatzConjecture.WalletPathKernel
