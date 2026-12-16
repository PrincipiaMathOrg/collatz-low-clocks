import Collatz.Community.Ledger.Row314RelayPositive

/-!
A single ray in the ternary prefix tree and propagation using adjacent
unit labels. Each edge has at most four requests. At most eight requests
are needed in any half-open interval [n,2n).
-/
namespace CollatzConjecture.Row314RelayRay
open Row314CriticalTransfer (Inv)
open Row314RelayPositive (unit_pow twice double_pow odd_change)
open Row314RelayInterval (contact)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

variable {P R : ℕ → Prop} {t u v x y z n m k : ℕ}

def Prefix (t u : ℕ) : Prop := ∃ j : ℕ, u/3^j=t
def Hit (x u : ℕ) : Prop := ∃ j : ℕ, 2^j*x=3*u+1 ∨ 2^j*x=3*u+2
def Leading : Prop := ∀ {t x : ℕ}, 0< t → 0< x →
  ∃ j k : ℕ, 2≤ k ∧ t*3^k≤2^j*x ∧ 2^j*x<(t+1)*3^k

structure Route (R : ℕ → Prop) : Prop where
  pos : ∀ {t}, R t → 0< t
  parent : ∀ {t}, R t → 1< t → R (t/3)
  gap : ∀ {t u}, R t → R u → t< u → 3*t≤ u
  reaches : ∀ x, x%3≠0 → ∃ t, R t ∧ Hit x t

theorem Prefix.refl (u : ℕ) : Prefix u u := ⟨0,by simp⟩

theorem Prefix.trans (h : Prefix t u) (g : Prefix u v) : Prefix t v := by
  obtain ⟨i,rfl⟩:=h
  obtain ⟨j,rfl⟩:=g
  exact ⟨j+i,by rw [Nat.div_div_eq_div_mul,pow_add]⟩

theorem gap (a : Prefix t v) (b : Prefix u v) (p : t< u) : 3*t≤ u := by
  obtain ⟨i,rfl⟩:=a
  obtain ⟨j,rfl⟩:=b
  have c : j< i := by
    by_contra! h
    have s : v/3^j ≤ v/3^i :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (by positivity)
    omega
  obtain ⟨k,h⟩:=Nat.exists_eq_add_of_le (show j+1≤ i by omega)
  rw [h,pow_add,pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  have d:=(Nat.div_le_self (v/3^j/3) (3^k))
  omega

theorem extension (a : Leading) (p : 0< t) (x : ℕ) :
    ∃ u, Prefix t u ∧ 0< u ∧ (x%3≠0 → Hit x u) := by
  by_cases h : x%3=0
  · exact ⟨t,Prefix.refl _,p,fun no => (no h).elim⟩
  obtain ⟨j,k,q,l,r⟩:=a p (show 0< x by omega)
  have w : 2^j*x/3^k=t := by
    have lt := (Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ)<3^k)).mpr r
    have le := (Nat.le_div_iff_mul_le (by positivity : (0:ℕ)<3^k)).mpr l
    omega
  obtain ⟨i,e⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  rw [e,pow_succ',←Nat.div_div_eq_div_mul] at w
  have f:=Nat.div_le_self (2^j*x/3) (3^i)
  refine ⟨2^j*x/3,⟨i,w⟩,by omega,fun _ => ⟨j,?_⟩⟩
  have u:=unit_pow h j
  omega

theorem route (a : Leading) : ∃ R, Route R := by
  classical
  let advance (t x : ℕ) := if p : 0< t then (extension a p x).choose else 1
  let mark : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) 1 (fun x t => advance t x)
  have grow (x : ℕ) (p : 0< mark x) :
      Prefix (mark x) (mark (x+1)) ∧ 0< mark (x+1) ∧
      (x%3≠0 → Hit x (mark (x+1))) := by
    change Prefix (mark x) (advance (mark x) x) ∧ 0< advance (mark x) x ∧
        (x%3≠0 → Hit x (advance (mark x) x))
    dsimp only [advance]
    rw [dif_pos p]
    exact (extension a p x).choose_spec
  have pos (x : ℕ) : 0< mark x := by
    induction x with
    | zero => exact Nat.zero_lt_one
    | succ x ih => exact (grow x ih).2.1
  have tower {n m : ℕ} (l : n≤ m) : Prefix (mark n) (mark m) := by
    induction m, l using Nat.le_induction with
    | base => exact Prefix.refl _
    | succ m _ ih => exact ih.trans (grow m (pos m)).1
  let R (t : ℕ) := 0< t ∧ ∃ j, Prefix t (mark j)
  have root {u j : ℕ} (e : Prefix u (mark j)) (p : 0< u) (w : u<3) : u=1 := by
    have v:=tower (Nat.zero_le j)
    have b : Prefix 1 (mark j) := v
    by_contra no
    have l:=gap b e (by omega)
    omega
  refine ⟨R,fun {_} h => h.1,?_,?_,?_⟩
  · rintro t ⟨p,j,e⟩ h
    have q : 0< t/3 := by
      by_contra! l
      have w:=root e p (by omega)
      omega
    exact ⟨q,j,Prefix.trans (show Prefix (t/3) t from ⟨1,by simp⟩) e⟩
  · rintro t u ⟨_,j,e⟩ ⟨_,k,f⟩ l
    exact gap (e.trans (tower (le_max_left j k))) (f.trans (tower (le_max_right j k))) l
  intro x h
  exact ⟨_,⟨pos (x+1),x+1,Prefix.refl _⟩,(grow x (pos x)).2.2 h⟩

def digit (t d : ℕ) : List ℕ :=
  if d=0 then [2*t,3*t]
  else if d=2 then [2*t+1,3*t+2]
  else if t%2=0 then [2*t,3*t/2,3*t+1]
  else [2*t+1,3*t+2,(3*t+1)/2,3*t+1]

def calls (u : ℕ) := digit (u/3) (u%3)
def Ask (R : ℕ → Prop) (x : ℕ) : Prop := ∃ u, R u ∧ 1< u ∧ x∈calls u
def f (P : ℕ → Prop) (t : ℕ) := P (3*t+1)
def g (P : ℕ → Prop) (t : ℕ) := P (3*t+2)
def Both (P : ℕ → Prop) (t : ℕ) := (f P t ↔ P 1) ∧ (g P t ↔ P 1)
def Adj (P : ℕ → Prop) (t : ℕ) := f P t ↔ g P t

theorem size (u : ℕ) : (calls u).length ≤ 4 := by
  unfold calls digit
  split_ifs <;> simp

theorem span (h : x∈calls u) : u≤2*x+1 ∧ x≤ u+1 := by
  unfold calls digit at h
  split_ifs at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;> omega

theorem even_g (i : Inv P) (t : ℕ) : g P (2*t) ↔ f P t := by
  unfold f g
  rw [show 3*(2*t)+2=2*(3*t+1) by omega]
  exact twice i _

theorem odd_f (i : Inv P) (t : ℕ) : f P (2*t+1) ↔ g P t := by
  unfold f g
  rw [show 3*(2*t+1)+1=2*(3*t+2) by omega]
  exact twice i _

theorem even_f (i : Inv P) (t : ℕ) : f P (2*t) ↔ g P (3*t) := by
  unfold f g
  rw [show 3*(2*t)+1=1+6*t by omega,show 3*(3*t)+2=2+9*t by omega]
  exact contact (x:=⟨1,6⟩) (y:=⟨2,9⟩) (i:=1) (j:=0) i (by decide +kernel) t

theorem odd_g (i : Inv P) (t : ℕ) : g P (2*t+1) ↔ g P (3*t+2) := by
  unfold g
  rw [show 3*(2*t+1)+2=5+6*t by omega,show 3*(3*t+2)+2=8+9*t by omega]
  exact contact (x:=⟨5,6⟩) (y:=⟨8,9⟩) (i:=1) (j:=0) i (by decide +kernel) t

theorem from_g (h : Adj P u) (p : g P u ↔ P 1) : Both P u := ⟨h.trans p,p⟩
theorem from_f (h : Adj P u) (p : f P u ↔ P 1) : Both P u := ⟨p,h.symm.trans p⟩

theorem carry (i : Inv P) (a : Both P t) (q : u/3=t)
    (b : ∀ x∈calls u, Adj P x) : Both P u := by
  have l (s : Adj P (2*t)) : g P (3*t) ↔ P 1 :=
    (even_f i t).symm.trans (s.trans ((even_g i t).trans a.1))
  have r (s : Adj P (2*t+1)) : g P (3*t+2) ↔ P 1 :=
    (odd_g i t).symm.trans (s.symm.trans ((odd_f i t).trans a.2))
  unfold calls digit at b
  rw [q] at b
  by_cases w : u%3=0
  · rw [if_pos w] at b
    rw [show u=3*t by omega]
    exact from_g (b _ (by simp)) (l (b _ (by simp)))
  rw [if_neg w] at b
  by_cases v : u%3=2
  · rw [if_pos v] at b
    rw [show u=3*t+2 by omega]
    exact from_g (b _ (by simp)) (r (b _ (by simp)))
  rw [if_neg v] at b
  rw [show u=3*t+1 by omega]
  by_cases e : t%2=0
  · rw [if_pos e] at b
    have z:=l (b _ (by simp))
    have s:=b (3*t/2) (by simp)
    apply from_f (b _ (by simp))
    have f0:=even_g i (3*t/2)
    have f1:=odd_f i (3*t/2)
    rw [show 2*(3*t/2)=3*t by omega] at f0 f1
    exact f1.trans (s.symm.trans (f0.symm.trans z))
  rw [if_neg e] at b
  have z:=(b (3*t+2) (by simp)).trans (r (b _ (by simp)))
  have s:=b ((3*t+1)/2) (by simp)
  apply from_g (b _ (by simp))
  have f0:=even_g i ((3*t+1)/2)
  have f1:=odd_f i ((3*t+1)/2)
  rw [show 2*((3*t+1)/2)+1=3*t+2 by omega] at f1
  rw [show 2*((3*t+1)/2)=3*t+1 by omega] at f0
  exact f0.trans (s.trans (f1.symm.trans z))

theorem root (i : Inv P) : Both P 1 := by
  have a : P (2^2*1) ↔ P 1 := double_pow i 2 1
  have b : P (2^3*1) ↔ P 1 := double_pow i 3 1
  have c : P 5 ↔ P 8 := contact (x:=⟨5,6⟩) (y:=⟨8,9⟩)
    (i:=1) (j:=0) i (by decide +kernel) 0
  exact ⟨a,c.trans b⟩

theorem along (r : Route R) (i : Inv P) (h : ∀ x, Ask R x → Adj P x)
    (m : R u) : Both P u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have p:=r.pos m
    by_cases e : u=1
    · rw [e];exact root i
    have g : 1< u := by omega
    apply carry i (ih (u/3) (by omega) (r.parent m g)) rfl
    exact fun x q => h x ⟨u,m,g,q⟩

theorem constant (r : Route R) (i : Inv P) (h : ∀ x, Ask R x → Adj P x)
    (n : ℕ) (p : 0< n) : P n ↔ P 1 := by
  have a (x : ℕ) (u : x%3≠0) : P x ↔ P 1 := by
    obtain ⟨t,v,j,e⟩:=r.reaches x u
    have b:=along r i h v
    apply (double_pow i j x).symm.trans
    rcases e with e|e
    · rw [e];exact b.1
    rw [e];exact b.2
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases w : n%2=1
    · exact (odd_change i w).trans (a _ (by omega))
    have s : P n ↔ P (n/2) := by
      have e:=twice i (n/2)
      rwa [show 2*(n/2)=n by omega] at e
    exact s.trans (ih _ (by omega) (by omega))

theorem open_steps_iff (r : Route R) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ x, Ask R x → Adj ReachesOne x := by
  constructor
  · intro done x _
    have c:=collatz_of_open_steps done.1 done.2
    exact iff_of_true (c _ (by omega : 0<3*x+1)) (c _ (by omega : 0<3*x+2))
  intro h
  apply open_steps_of_collatz
  intro n p
  exact (constant r reachesOne_shortcut_invariant h n p).mpr ⟨0,rfl⟩

theorem two_sites (r : Route R) (n : ℕ) : ∃ a b : ℕ,
    ∀ u, R u → 1< u → n≤ u+1 → u≤4*n → u=a ∨ u=b := by
  classical
  let T (u : ℕ) := R u ∧ 1< u ∧ n≤ u+1 ∧ u≤4*n
  suffices ∃ a b : ℕ, ∀ u, T u → u=a ∨ u=b by
    obtain ⟨a,b,h⟩:=this
    exact ⟨a,b,fun u x y z v => h u ⟨x,y,z,v⟩⟩
  by_cases h : ∃ u, T u
  · obtain ⟨a,p⟩:=h
    by_cases v : ∃ u, T u ∧ u≠a
    · obtain ⟨b,q,ne⟩:=v
      refine ⟨a,b,fun u w => ?_⟩
      have no {x y z : ℕ} (l : T x) (m : T y) (k : T z)
          (f : x< y) (g : y< z) : False := by
        have A:=r.gap l.1 m.1 f
        have B:=r.gap m.1 k.1 g
        have C:=l.2
        have D:=k.2
        omega
      rcases lt_or_gt_of_ne ne with lt|lt
      · rcases lt_trichotomy u b with s|s|s
        · exact (no w q p s lt).elim
        · exact .inr s
        rcases lt_trichotomy u a with z|z|z
        · exact (no q w p s z).elim
        · exact .inl z
        exact (no q p w lt z).elim
      rcases lt_trichotomy u a with s|s|s
      · exact (no w p q s lt).elim
      · exact .inl s
      rcases lt_trichotomy u b with z|z|z
      · exact (no p w q s z).elim
      · exact .inr z
      exact (no p q w lt z).elim
    exact ⟨a,a,fun u w => .inl (Classical.byContradiction fun ne => v ⟨u,w,ne⟩)⟩
  exact ⟨0,0,fun u w => (h ⟨u,w⟩).elim⟩

theorem eight (r : Route R) (n : ℕ) : ∃ xs : List ℕ, xs.length ≤ 8 ∧
    ∀ x, Ask R x → n≤ x → x<2*n → x∈xs := by
  obtain ⟨a,b,c⟩:=two_sites r n
  refine ⟨calls a ++ calls b,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (size a) (size b)
  rintro x ⟨u,m,p,h⟩ l k
  obtain ⟨s,y⟩:=span h
  rcases c u m p (by omega) (by omega) with e|e
  · rw [e] at h
    exact List.mem_append.mpr (.inl h)
  rw [e] at h
  exact List.mem_append.mpr (.inr h)

#print axioms Prefix.refl
#print axioms Prefix.trans
#print axioms gap
#print axioms extension
#print axioms route
#print axioms size
#print axioms span
#print axioms even_g
#print axioms odd_f
#print axioms even_f
#print axioms odd_g
#print axioms from_g
#print axioms from_f
#print axioms carry
#print axioms root
#print axioms along
#print axioms constant
#print axioms open_steps_iff
#print axioms two_sites
#print axioms eight
end CollatzConjecture.Row314RelayRay
