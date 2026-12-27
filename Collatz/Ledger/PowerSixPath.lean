import Collatz.Ledger.PowerMidpointWindow

/-!
# Directed walks on odd u and 6u+1

Use v with u=2v+1. The two physical endpoints normalize respectively
to 3v+2 at one step and 27v+17 at two. All further clocks on a link
are the same. A rule records its selected class of v, its bound on
u at the caller, and the maximum displacement of the even neighbor.
-/
namespace CollatzConjecture.PowerSixPath
open Filter PowerWindowFilter
open PowerPairTransfer (Inv atEnd orbit)
open PowerWindowCenter (moved)
open PowerBoundaryQuartet (halves)
open ThreeHeightSixGateCertificates (Form value endpoint)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 75000000
set_option maxRecDepth 56000
set_option exponentiation.threshold 8192

structure Plan where
  modulus : ℕ
  residue : ℕ
  range : ℕ
  price : ℕ
  clock : ℕ

structure Call where
  index : Form
  k : ℕ

abbrev low : Form := ⟨2,3⟩
abbrev high : Form := ⟨17,27⟩

def Step (P : ℕ → Prop) (v : ℕ) := P (2*v+1) → P (12*v+7)
def Index (p : Plan) (v : ℕ) := v%p.modulus=p.residue
def Local (p : Plan) (P : ℕ → Prop) (m : ℕ) :=
  ∀ v, Index p v → 2*v+1 ≤ p.price*m → Step P v
def Close (p : Plan) (m y : ℕ) :=
  0 < y ∧ (1 < m → y < m) ∧ m ≤ 2*y+p.range ∧ 2*y ≤ m+p.range
def Target (p : Plan) (P : ℕ → Prop) (m : ℕ) :=
  ∃ y, Close p m y ∧ (P y → P m)

def Valid (p : Plan) (f : Form) (c : Call) :=
  0<c.index.slope ∧ c.k≤p.clock ∧ 2^c.k ∣ c.index.slope ∧
  c.index.constant%p.modulus=p.residue ∧ p.modulus ∣ c.index.slope ∧
  2*c.index.constant+1≤p.price*f.constant ∧ 2*c.index.slope≤p.price*f.slope
instance (p : Plan) (f : Form) (c : Call) : Decidable (Valid p f c) := by
  unfold Valid
  infer_instance

def path (p : Plan) (f : Form) : Form → List Call → Form → Bool
  | x, [], y => decide (x=y)
  | x, c::cs, y =>
    decide (Valid p f c ∧ x=atEnd high c.index c.k) &&
      path p f (atEnd low c.index c.k) cs y

def Ends (p : Plan) (f : Form) (a z : ℕ) :=
  0 < f.constant ∧ 2 ∣ f.slope ∧ 2^a ∣ f.slope ∧ a ≤ p.clock ∧
  0 < z ∧ z%2=0 ∧ (z < 2*f.constant ∨ (f.constant=1 ∧ z=2)) ∧
  f.constant ≤ z+p.range ∧ z ≤ f.constant+p.range

instance (p : Plan) (f : Form) (a z : ℕ) : Decidable (Ends p f a z) := by
  unfold Ends
  infer_instance

def leaf (p : Plan) (f : Form) (a z : ℕ) (cs : List Call) :=
  decide (Ends p f a z) && path p f (endpoint f a) cs (endpoint ⟨z,f.slope⟩ a)

variable {P : ℕ → Prop} {p : Plan} {x y f : Form} {a z : ℕ}
  {c : Call} {cs : List Call}

theorem normalized (inv : Inv P) (v : ℕ) :
    Step P v ↔ (P (value low v) → P (value high v)) := by
  have lo : shortcutStep (2*v+1)=value low v := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    change _ = 2+3*v
    omega
  have hi : shortcutStep^[2] (12*v+7)=value high v := by
    rw [Function.iterate_succ_apply,shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    rw [Function.iterate_one,shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    change _ = 17+27*v
    omega
  have u:=inv (2*v+1)
  have w:=moved inv (12*v+7) 2
  rw [lo] at u
  change P _ ↔ P (shortcutStep^[2] _) at w
  rw [hi] at w
  unfold Step
  rw [u,w]

theorem use_call (inv : Inv P) (h : Valid p f c) (t : ℕ)
    (s : Step P (value c.index t)) :
    P (value (atEnd low c.index c.k) t) → P (value (atEnd high c.index c.k) t) := by
  intro q
  exact (orbit inv h.2.2.1 high t).mp ((normalized inv _).mp s
    ((orbit inv h.2.2.1 low t).mpr q))

theorem follows (inv : Inv P) (r : path p f x cs y=true) (t : ℕ)
    (ok : Local p P (value f t)) : P (value y t) → P (value x t) := by
  induction cs generalizing x with
  | nil =>
    have e : x=y := of_decide_eq_true r
    exact e ▸ id
  | cons c cs ih =>
    rw [path] at r
    obtain ⟨k,r⟩:=Bool.and_eq_true_iff.mp r
    obtain ⟨h,b⟩:=of_decide_eq_true k
    have addr : Index p (value c.index t) := by
      unfold Index value
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h.2.2.2.2.1 t),
        Nat.add_zero,Nat.mod_mod,h.2.2.2.1]
    have size : 2*value c.index t+1 ≤ p.price*value f t := by
      have base:=h.2.2.2.2.2.1
      have sl:=Nat.mul_le_mul_right t h.2.2.2.2.2.2
      unfold value
      rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc 2,←Nat.mul_assoc p.price f.slope]
      omega
    rw [b]
    exact fun z => use_call inv h t (ok _ addr size) (ih r z)

theorem frequent (inv : Inv P) (r : path p f x cs y=true)
    (ok : ∀ᶠ v in usual, Index p v → Step P v) :
    ∀ᶠ t in usual, P (value y t) → P (value x t) := by
  induction cs generalizing x with
  | nil =>
    have e : x=y := of_decide_eq_true r
    subst x
    exact Eventually.of_forall (fun _ => id)
  | cons c cs ih =>
    rw [path] at r
    obtain ⟨k,r⟩:=Bool.and_eq_true_iff.mp r
    obtain ⟨h,b⟩:=of_decide_eq_true k
    rw [b]
    filter_upwards [affine ok c.index.slope c.index.constant h.1,ih r] with t q j s
    rw [Nat.add_comm] at q
    apply use_call inv h t _ (j s)
    apply q
    unfold Index
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h.2.2.2.2.1 t),
      Nat.add_zero,Nat.mod_mod,h.2.2.2.1]

theorem finish (inv : Inv P) (h : Ends p f a z) (t : ℕ)
    (take : P (value (endpoint ⟨z,f.slope⟩ a) t) → P (value (endpoint f a) t)) :
    Target p P (value f t) := by
  obtain ⟨base,ev,pow,_,pos,even,lt,lo,hi⟩:=h
  let m:=z+f.slope*t
  have two : 2*(m/2)=m := by
    have d : 2 ∣ f.slope*t := dvd_mul_of_dvd_left ev t
    dsimp [m]
    omega
  refine ⟨m/2,?_,?_⟩
  · unfold Close value
    dsimp [m] at *
    omega
  intro v
  have u : P m := by rw [←two]; exact (halves inv _).mpr v
  apply (moved inv _ a).mpr
  change P (shortcutStep^[a] (value f t))
  rw [endpoint_value _ _ _ pow]
  apply take
  have g : 2^a ∣ (⟨z,f.slope⟩ : Form).slope := pow
  rw [←endpoint_value _ _ _ g]
  exact (moved inv _ a).mp u

theorem leaf_pay (inv : Inv P) (r : leaf p f a z cs=true) (t : ℕ)
    (ok : Local p P (value f t)) : Target p P (value f t) := by
  obtain ⟨d,q⟩:=Bool.and_eq_true_iff.mp r
  exact finish inv (of_decide_eq_true d) t (follows inv q t ok)

theorem leaf_often (inv : Inv P) (r : leaf p f a z cs=true)
    (ok : ∀ᶠ v in usual, Index p v → Step P v) :
    ∀ᶠ t in usual, Target p P (value f t) := by
  obtain ⟨d,q⟩:=Bool.and_eq_true_iff.mp r
  exact (frequent inv q ok).mono (fun t u => finish inv (of_decide_eq_true d) t u)

#print axioms normalized
#print axioms use_call
#print axioms follows
#print axioms frequent
#print axioms finish
#print axioms leaf_pay
#print axioms leaf_often
end CollatzConjecture.PowerSixPath
