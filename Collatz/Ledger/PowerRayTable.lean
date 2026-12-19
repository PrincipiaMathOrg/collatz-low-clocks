import Collatz.Ledger.PowerHalfTable

/-!
# Direct transfers on a specified arithmetic progression

Each leaf is an ordinary affine helper chain. In addition to its
endpoints, check the address and price of every single comparison.
-/
namespace CollatzConjecture.PowerRayTable
open ThreeHeightSixGateCertificates (Form value Avoids)
open AffineHelperChain (Chain Hop)
open PowerHalfTable (Tree child path Uses decompose Comparison)
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 450000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 8192

structure Spec where
  clock : ℕ
  modulus : ℕ
  target : ℕ
  factor : ℕ

variable (s : Spec)

def allowed (f x : Form) : Prop :=
  x.constant%s.modulus=s.target ∧ x.slope%s.modulus=0 ∧
  x.constant<s.factor*f.constant ∧ x.slope ≤ s.factor*f.slope ∧
  Avoids x.constant x.slope 147456 65170 ∧
  Avoids x.constant x.slope 21134460321792 5889309568786 ∧
  Avoids x.constant x.slope 95105071448064 94535906117266 ∧
  Avoids x.constant x.slope 427972821516288 425411577527698 ∧
  Avoids x.constant x.slope 760840571584512 756287248938130

instance (f x : Form) : Decidable (allowed s f x) := by unfold allowed; infer_instance

def check (f : Form) : Tree → Bool
  | .done n r =>
    let p:=path f n r
    decide (Chain.Valid ⟨f,s.clock,p,s.clock⟩) && p.all (fun h => decide (allowed s f h.form))
  | .split a b c => check (child f 0) a && check (child f 1) b && check (child f 2) c

def Allowed (v d : ℕ) : Prop :=
  d%s.modulus=s.target ∧ d<s.factor*v ∧ d%147456≠65170 ∧
  d%21134460321792≠5889309568786 ∧
  d%95105071448064≠94535906117266 ∧
  d%427972821516288≠425411577527698 ∧
  d%760840571584512≠756287248938130

variable {s} {v d : ℕ} {f x : Form} {a b c t : Tree} {P : ℕ → Prop}

theorem fork (l : check s (child f 0) a=true) (m : check s (child f 1) b=true)
    (r : check s (child f 2) c=true) : check s f (.split a b c)=true := by
  simp [check,l,m,r]

theorem allow (ok : allowed s f x) (i : ℕ) : Allowed s (value f i) (value x i) := by
  obtain ⟨a,b,p,q,e,g,h,u,j⟩:=ok
  refine ⟨mod_val x i _ _ a b,?_,avoids_at e i,avoids_at g i,avoids_at h i,
    avoids_at u i,avoids_at j i⟩
  unfold value
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le p (Nat.mul_le_mul_right i q)

theorem bounds (ok : check s f t=true) (used : Uses f v d t) : Allowed s v d := by
  induction t generalizing f with
  | done n r =>
    rw [check] at ok
    rw [Uses] at used
    obtain ⟨i,rfl,h,m,rfl⟩:=used
    exact allow (of_decide_eq_true
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 h m)) i
  | split a b c l m r =>
    simp only [check,Bool.and_eq_true_iff] at ok
    rw [Uses] at used
    rcases used with p|p|p
    · exact l ok.1.1 p
    · exact m ok.1.2 p
    exact r ok.2 p

theorem transfer (ok : check s f t=true) (n : ℕ) (inv : ∀ j, P j ↔ P (shortcutStep j))
    (all : ∀ d, Uses f (value f n) d t → Comparison P d) : Comparison P (value f n) := by
  induction t generalizing f n with
  | done k r =>
    rw [check] at ok
    have valid : Chain.Valid ⟨f,s.clock,path f k r,s.clock⟩ :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    apply Chain.sound inv valid n
    intro h m
    apply all
    rw [Uses]
    exact ⟨n,rfl,h,m,rfl⟩
  | split a b c l m r =>
    simp only [check,Bool.and_eq_true_iff] at ok
    have step (i : ℕ) (eq : n=i+3*(n/3)) :
        value f n=value (child f i) (n/3) := by rw [decompose,←eq]
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with e|e|e
    · rw [step 0 (by omega)] at all ⊢
      exact l ok.1.1 (n/3) (fun d z => all d (by rw [Uses];exact .inl z))
    · rw [step 1 (by omega)] at all ⊢
      exact m ok.1.2 (n/3) (fun d z => all d (by rw [Uses];exact .inr (.inl z)))
    rw [step 2 (by omega)] at all ⊢
    exact r ok.2 (n/3) (fun d z => all d (by rw [Uses];exact .inr (.inr z)))

structure Sheet where
  spec : Spec
  initial : ℕ
  codes : Tree
  ok : check spec ⟨initial,spec.modulus⟩ codes=true

namespace Sheet
variable (D : Sheet)

def source (D : Sheet) : Form := ⟨D.initial,D.spec.modulus⟩
def Call (D : Sheet) (v d : ℕ) :=
  v%D.spec.modulus=D.initial ∧ Uses D.source v d D.codes

theorem at_call (hit : D.Call v d) : Allowed D.spec v d :=
  bounds D.ok hit.2

theorem whole (row : v%D.spec.modulus=D.initial)
    (inv : ∀ j, P j ↔ P (shortcutStep j)) (all : ∀ d, D.Call v d → Comparison P d) :
    Comparison P v := by
  have eq : v=value D.source (v/D.spec.modulus) := by
    unfold source value
    dsimp
    rw [←row]
    exact (Nat.mod_add_div _ _).symm
  have p : Comparison P (value D.source (v/D.spec.modulus)) := by
    apply transfer D.ok _ inv
    intro d t
    exact all d ⟨row,by rw [eq];exact t⟩
  exact (congrArg (Comparison P) eq).mpr p

end Sheet
#print axioms fork
#print axioms allow
#print axioms bounds
#print axioms transfer
#print axioms Sheet.at_call
#print axioms Sheet.whole
end CollatzConjecture.PowerRayTable
