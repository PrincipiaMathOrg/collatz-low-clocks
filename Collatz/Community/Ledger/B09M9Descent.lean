import Collatz.Community.Ledger.B09ShiftRank

/-! A failed B09 comparison yields a strictly cheaper failed M9 comparison.
A single finite tree works for every shortcut-invariant predicate. -/
namespace CollatzConjecture.B09M9Descent
open B09BottomDescent AdjacentSmoothTransport B09ForkGraph B09ShiftRank
open B09NestedFork (Ctx Knows Op Proof Cert nf scale turn extend)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def free (x y : ℕ) : Bool :=
  decide ((y%144=0 ∧ (x%144=10 ∨ x%144=46 ∨ x%144=91)) ∨
    (y%288=0 ∧ (x%288=28 ∨ x%288=82 ∨ x%288=118 ∨ x%288=244)) ∨
    (y%576=0 ∧ (x%576=460 ∨ x%576=568)))

theorem low {x y : ℕ} (t : ℕ) (h : free x y = true) : rank (x+y*t) = x+y*t := by
  simp only [free, decide_eq_true_eq] at h
  have residues : (x+y*t)%144=10 ∨ (x+y*t)%144=46 ∨ (x+y*t)%144=91 ∨
      (x+y*t)%288=28 ∨ (x+y*t)%288=82 ∨ (x+y*t)%288=118 ∨ (x+y*t)%288=244 ∨
      (x+y*t)%576=460 ∨ (x+y*t)%576=568 := by
    rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · have e : (x+y*t)%144=x%144 := by simp [Nat.add_mod, Nat.mul_mod, a]
      omega
    · have e : (x+y*t)%288=x%288 := by simp [Nat.add_mod, Nat.mul_mod, a]
      omega
    · have e : (x+y*t)%576=x%576 := by simp [Nat.add_mod, Nat.mul_mod, a]
      omega
  have l : ∀ c ∈ TriplingClockTwoNine.marks, (x+y*t)%c.1≠c.2 := by
    delta TriplingClockTwoNine.marks
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro c e
    clear h
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  unfold rank
  rw [ite_eq_left l]

def valid (a d c k l : ℕ) : Bool :=
  let s := 2^k*3^l
  decide (0<c ∧ c%9=1 ∧ s%9=0 ∧
    ((c<b9 a ∧ s≤294912*d ∧ free c s=true) ∨ (152*c<b9 a ∧ 152*s≤294912*d)))

def next (a d : ℕ) (Γ : Ctx) (x : Form) : Op → Option Form
  | .row c k l => if valid a d c k l then turn x (nf k c (3^l)) (nf k (9*c-1) (9*3^l)) else none
  | .bit u l i => if (u,l,i%2) ∈ Γ then turn x (jet u (3^l) i) (jet u (3^l) (i+1)) else none

def walk (a d : ℕ) (Γ : Ctx) (x : Form) : List Op → Option Form
  | [] => some x
  | h::r => (next a d Γ x h).bind (fun y => walk a d Γ y r)

def verify (a d : ℕ) (x y : Form) (Γ : Ctx) : Proof → Bool
  | .path w => walk a d Γ x w == some y
  | .fork u l L R => decide (0<u) && verify a d x y ((u,l,0)::Γ) L &&
      verify a d x y ((u,l,1)::Γ) R

def modulus (p : Cert) : ℕ := 2^p.m*3^p.q
def test (p : Cert) := verify p.a (modulus p)
  (nf p.m (48340+59049*p.a) (59049*3^p.q))
  (nf p.m (48341+59049*p.a) (59049*3^p.q)) [] p.proof

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
theorem prior {a d t c k l : ℕ} (paid : Below P (b9 (a+d*t)))
    (ok : valid a d c k l=true) :
    P (value (nf k c (3^l)) t) ↔ P (value (nf k (9*c-1) (9*3^l)) t) := by
  simp only [valid,decide_eq_true_eq] at ok
  obtain ⟨pos,cong,stride,fee⟩ := ok
  have h : Q P (c+2^k*3^l*t) := by
    apply paid _ (Nat.add_pos_left pos _) (test_mod _ _ _ _ _ cong stride)
    have big : b9 (a+d*t) ≤ rank (b9 (a+d*t)) := by unfold rank;split <;> omega
    apply lt_of_lt_of_le _ big
    rw [show b9 (a+d*t)=b9 a+294912*d*t by unfold b9;ring]
    rcases fee with ⟨u,v,g⟩|⟨u,v⟩
    · rw [low t g]
      exact Nat.add_lt_add_of_lt_of_le u (Nat.mul_le_mul_right t v)
    · have h1 := Nat.mul_le_mul_right t v
      rw [Nat.mul_assoc] at h1
      have h2 : 152*(c+2^k*3^l*t) < b9 a+294912*d*t := by rw [Nat.mul_add];omega
      unfold rank
      split <;> omega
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
    (paid : Below P (b9 (a+d*t))) (ctx : Knows P t Γ) (h : next a d Γ x o=some y) :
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
    (paid : Below P (b9 (a+d*t))) (ctx : Knows P t Γ) (h : walk a d Γ x ops=some y) :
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

theorem sound {a d t : ℕ} {Γ : Ctx} {x y : Form} {w : Proof}
    (paid : Below P (b9 (a+d*t))) (ctx : Knows P t Γ) (h : verify a d x y Γ w=true) :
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
    (paid : Below P (b9 (p.a+modulus p*t))) : Q P (b9 (p.a+modulus p*t)) := by
  have h := sound inv paid (Γ:=[]) (by simp [Knows]) ok
  rw [nine inv]
  unfold Near modulus
  rw [show 1+(48339+59049*(p.a+2^p.m*3^p.q*t))=
          48340+59049*p.a+2^p.m*(59049*3^p.q)*t by ring,
      show 2+(48339+59049*(p.a+2^p.m*3^p.q*t))=
          48341+59049*p.a+2^p.m*(59049*3^p.q)*t by ring,scale inv p.m,scale inv p.m]
  exact h


def Lower (P : ℕ → Prop) (j : ℕ) : Prop :=
  ∃ c, 0<c ∧ c%9=1 ∧ c<b9 j ∧ rank c<rank (b9 j) ∧ ¬Q P c

omit inv in
theorem descent {j : ℕ} (fail : ¬Q P (b9 j)) (safe : Below P (b9 j) → Q P (b9 j)) :
    Lower P j := by
  by_contra none
  apply fail
  apply safe
  intro c p m e
  have eq : rank (b9 j) = b9 j := low (y:=294912) (x:=241426) j (by decide)
  have q : c≤rank c := by unfold rank;split <;> omega
  exact Classical.byContradiction fun f => none ⟨c,p,m,by omega,e,f⟩

def Fails (t : ℕ) : Prop :=
  ∃ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) ∧ Below P (b9 t) ∧ ¬Q P (b9 t)

def Bound (N a m s : ℕ) : Prop :=
  ∃ E : Finset ℕ, E.card ≤ s ∧
    ∀ i : ℕ, Fails (a+2^m*i) → (a+2^m*i)%2^N ∈ E

omit inv in
theorem divide {N a m l r : ℕ}
    (lo : Bound N a (m+1) l) (hi : Bound N (a+2^m) (m+1) r) :
    Bound N a m (l+r) := by
  obtain ⟨L,b,p⟩ := lo
  obtain ⟨R,c,q⟩ := hi
  refine ⟨L ∪ R, (Finset.card_union_le _ _).trans (Nat.add_le_add b c), ?_⟩
  intro i
  by_cases even : i%2=0
  · rw [show a+2^m*i=a+2^(m+1)*(i/2) from by
          rw [pow_succ, mul_assoc, show 2*(i/2)=i by omega]]
    exact fun h => Finset.mem_union_left _ (p _ h)
  rw [show a+2^m*i=a+2^m+2^(m+1)*(i/2) from by
        rw [pow_succ,mul_assoc,add_assoc,←show 2^m*(1+2*(i/2))=2^m+2^m*(2*(i/2)) by ring,show 1+2*(i/2)=i by omega]]
  exact fun h => Finset.mem_union_right _ (q _ h)

inductive Tree where
  | gap
  | leaf (p : Proof)
  | both (l r : Tree)

def check (N : ℕ) : Tree → ℕ → ℕ → Option ℕ
  | .gap, _, m => if m=N then some 1 else none
  | .leaf p, a, m => if test ⟨a,m,0,p⟩ then some 0 else none
  | .both l r, a, m => do
      let x ← check N l a (m+1)
      let y ← check N r (a+2^m) (m+1)
      return x+y

omit inv in
theorem verifies {N a m s : ℕ} (T : Tree) (ok : check N T a m=some s) :
    Bound N a m s := by
  induction T generalizing a m s with
  | gap =>
    simp only [check] at ok
    split at ok
    · rename_i e
      subst m
      refine ⟨{a%2^N},by simp_all,fun i _ => ?_⟩
      simp
    contradiction
  | leaf p =>
    simp only [check] at ok
    split at ok
    · rename_i h
      refine ⟨∅,by simp,?_⟩
      rintro i ⟨P,inv,paid,bad⟩
      have e : a+2^m*i = a + 2^m*3^0*i := by ring
      rw [e] at paid bad
      exact False.elim (bad (one inv ⟨a,m,0,p⟩ h i paid))
    contradiction
  | both l r il ir =>
    simp only [check] at ok
    cases el : check N l a (m+1) with
    | none => simp [el] at ok
    | some u =>
      cases er : check N r (a+2^m) (m+1) with
      | none => simp [el,er] at ok
      | some v =>
        have eq : u+v=s := by simpa [el,er] using ok
        subst s
        exact divide (il el) (ir er)


omit inv in
theorem universal {N s : ℕ} (bound : Bound N 0 0 s) :
    ∃ E : Finset ℕ, E.card ≤ s ∧ ∀ j, j%2^N ∉ E →
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        ¬Q P (b9 j) → Lower P j := by
  obtain ⟨E,p,h⟩ := bound
  refine ⟨E,p,?_⟩
  intro j out P hp fail
  apply descent fail
  intro below
  by_contra f
  exact out (by simpa using h j (by simpa using (show Fails j from ⟨P,hp,below,f⟩)))

end CollatzConjecture.B09M9Descent
