import Collatz.Community.Ledger.B09ForkGraph

/-! The same odd-run choice governs many joins. Allow different odd parts
at successive internal vertices, retaining the original earlier rank. -/
namespace CollatzConjecture.B09NestedFork
open B09BottomDescent AdjacentSmoothTransport B09ForkGraph
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

def nf : ℕ → ℕ → ℕ → Form
  | 0, c, l => (c,l)
  | k+1, c, l => if c%2=0 then nf k (c/2) l else nf k ((3*c+1)/2) (3*l)

abbrev Ctx := List (ℕ × ℕ × ℕ)
def Knows (P : ℕ → Prop) (t : ℕ) (Γ : Ctx) :=
  ∀ a l p, (a,l,p) ∈ Γ → ∀ i : ℕ, i%2=p →
    (P (value (jet a (3^l) i) t) ↔ P (value (jet a (3^l) (i+1)) t))

def valid (a d c k l : ℕ) : Bool :=
  let step := 2^k*3^l
  decide (0<c ∧ c<b9 a ∧ step ≤ 294912*d ∧
    (c%144=91 ∧ step%144=0 ∨ (c%288=244 ∨ c%288=82) ∧ step%288=0))

def turn (x u v : Form) : Option Form :=
  if x=u then some v else if x=v then some u else none

inductive Op where
  | row (c k l : ℕ)
  | bit (a l i : ℕ)

def next (a d : ℕ) (Γ : Ctx) (x : Form) : Op → Option Form
  | .row c k l => if valid a d c k l then turn x (nf k c (3^l)) (nf k (9*c-1) (9*3^l)) else none
  | .bit u l i => if (u,l,i%2) ∈ Γ then turn x (jet u (3^l) i) (jet u (3^l) (i+1)) else none

def walk (a d : ℕ) (Γ : Ctx) (x : Form) : List Op → Option Form
  | [] => some x
  | h::r => (next a d Γ x h).bind (fun y => walk a d Γ y r)

inductive Proof where
  | path (steps : List Op)
  | fork (u l : ℕ) (left right : Proof)

def verify (a d : ℕ) (x y : Form) (Γ : Ctx) : Proof → Bool
  | .path w => walk a d Γ x w == some y
  | .fork u l L R => decide (0<u) && verify a d x y ((u,l,0)::Γ) L &&
      verify a d x y ((u,l,1)::Γ) R

structure Cert where
  a : ℕ
  m : ℕ
  q : ℕ
  proof : Proof

def modulus (p : Cert) : ℕ := 2^p.m*3^p.q
def test (p : Cert) := verify p.a (modulus p)
  (nf p.m (48340+59049*p.a) (59049*3^p.q))
  (nf p.m (48341+59049*p.a) (59049*3^p.q)) [] p.proof
def Hit (ps : List Cert) (j : ℕ) : Prop := ps.any (fun p => j%modulus p == p.a)=true

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem scale (k c l t : ℕ) : P (c+2^k*l*t) ↔ P (value (nf k c l) t) := by
  induction k generalizing c l with
  | zero => simp [nf,value]
  | succ k ih =>
    rw [nf,pow_succ',mul_assoc 2,mul_assoc 2]
    split
    · rw [show c+2*(2^k*l*t)=2*(c/2+2^k*l*t) by omega,double_label inv]
      exact ih _ _
    · apply Iff.trans _ (ih ((3*c+1)/2) (3*l))
      apply odd_label inv (by omega)
      rw [show 2^k*(3*l)*t=3*(2^k*l*t) by ring];omega

theorem prior {a d t c k l : ℕ} (paid : Paid P (b9 (a+d*t)))
    (ok : valid a d c k l=true) :
    P (value (nf k c (3^l)) t) ↔ P (value (nf k (9*c-1) (9*3^l)) t) := by
  simp only [valid,decide_eq_true_eq] at ok
  obtain ⟨pos,lo,ds,mod⟩ := ok
  have h : Q P (c+2^k*3^l*t) := by
    refine paid _ (Nat.add_pos_left pos _) ?_ ?_
    · rcases mod with ⟨u,v⟩|⟨u|u,v⟩
      · exact Or.inl (test_mod _ _ _ _ _ u v)
      · exact Or.inr (Or.inl (test_mod _ _ _ _ _ u v))
      · exact Or.inr (Or.inr (test_mod _ _ _ _ _ u v))
    · rw [show b9 (a+d*t)=b9 a+294912*d*t by unfold b9;ring]
      exact Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right _ ds)
  unfold Q at h
  have e : 9*(c+2^k*3^l*t)-1=9*c-1+2^k*(9*3^l)*t := by
    rw [mul_add,show 9*(2^k*3^l*t)=2^k*(9*3^l)*t by ring];omega
  rw [e,scale inv k,scale inv k] at h
  exact h

omit inv in
private theorem turnEq {t : ℕ} {x y u v : Form} (eq : P (value u t) ↔ P (value v t))
    (ok : turn x u v=some y) : P (value x t) ↔ P (value y t) := by
  unfold turn at ok
  split_ifs at ok <;> simp_all

theorem soundStep {a d t : ℕ} {Γ : Ctx} {x y : Form} {o : Op}
    (paid : Paid P (b9 (a+d*t))) (ctx : Knows P t Γ) (h : next a d Γ x o=some y) :
    P (value x t) ↔ P (value y t) := by
  cases o with
  | row c k l =>
    simp only [next] at h
    split at h
    · exact turnEq (prior inv paid (by assumption)) h
    contradiction
  | bit u l i =>
    simp only [next] at h
    split at h
    · exact turnEq (ctx u l (i%2) (by assumption) i rfl) h
    contradiction

theorem soundWalk {a d t : ℕ} {Γ : Ctx} {x y : Form} {ops : List Op}
    (paid : Paid P (b9 (a+d*t))) (ctx : Knows P t Γ) (h : walk a d Γ x ops=some y) :
    P (value x t) ↔ P (value y t) := by
  induction ops generalizing x with
  | nil => simp only [walk,Option.some.injEq] at h;rw [h]
  | cons hd tl ih =>
    rw [walk] at h
    cases e : next a d Γ x hd with
    | none => simp [e] at h
    | some z =>
      rw [e] at h
      exact (soundStep inv paid ctx e).trans (ih h)

theorem extend {t : ℕ} {Γ : Ctx} (ctx : Knows P t Γ) (u l : ℕ) (pos : 0<u) :
    Knows P t ((u,l,0)::Γ) ∨ Knows P t ((u,l,1)::Γ) := by
  obtain ⟨r,odd,f⟩ := coupled inv u (3^l) t pos
  have add (p : ℕ) (cond : ∀ i : ℕ, i%2=p → 3^i*r%4=3) : Knows P t ((u,l,p)::Γ) := by
    intro a d b mem i eq
    rcases List.mem_cons.mp mem with e|m
    · obtain ⟨rfl,h⟩ := Prod.mk.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact f i (cond _ eq)
    exact ctx a d b m i eq
  have red (i : ℕ) : 3^i%4=3^(i%2)%4 := by
    conv => lhs; rw [← Nat.mod_add_div i 2, pow_add, pow_mul, Nat.mul_mod]
    have h (d : ℕ) : (3^2)^d%4=1 := by
      induction d with
      | zero => decide
      | succ d ih => rw [pow_succ,Nat.mul_mod,ih];decide
    rw [h, mul_one, Nat.mod_mod]
  by_cases b : r%4=3
  · left;apply add 0;intro i h;rw [Nat.mul_mod,red,h,b];decide
  right;apply add 1;intro i h;rw [Nat.mul_mod,red,h,show r%4=1 by omega];decide

theorem sound {a d t : ℕ} {Γ : Ctx} {x y : Form} {w : Proof}
    (paid : Paid P (b9 (a+d*t))) (ctx : Knows P t Γ) (h : verify a d x y Γ w=true) :
    P (value x t) ↔ P (value y t) := by
  induction w generalizing Γ with
  | path ops =>
    simp only [verify,beq_iff_eq] at h
    exact soundWalk inv paid ctx h
  | fork u l L R il ir =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases extend inv ctx u l h.1.1 with left|right
    · exact il left h.1.2
    · exact ir right h.2

theorem one (p : Cert) (ok : test p=true) (t : ℕ)
    (paid : Paid P (b9 (p.a+modulus p*t))) : Q P (b9 (p.a+modulus p*t)) := by
  have h := sound inv paid (Γ:=[]) (by simp [Knows]) ok
  rw [nine inv]
  unfold Near modulus
  rw [show 1+(48339+59049*(p.a+2^p.m*3^p.q*t))=
          48340+59049*p.a+2^p.m*(59049*3^p.q)*t by ring,
      show 2+(48339+59049*(p.a+2^p.m*3^p.q*t))=
          48341+59049*p.a+2^p.m*(59049*3^p.q)*t by ring,scale inv p.m,scale inv p.m]
  exact h

theorem close {ps : List Cert} {j : ℕ} (pass : ps.all test=true)
    (paid : Paid P (b9 j)) (hit : Hit ps j) : Q P (b9 j) := by
  obtain ⟨p,mem,e⟩ := List.any_eq_true.mp hit
  have eq : j=p.a+modulus p*(j/modulus p) := by
    rw [←show j%modulus p=p.a from beq_iff_eq.mp e,Nat.mod_add_div]
  have r := one inv p (List.all_eq_true.mp pass _ mem) (j/modulus p)
  rw [←eq] at r
  exact r paid

end CollatzConjecture.B09NestedFork
