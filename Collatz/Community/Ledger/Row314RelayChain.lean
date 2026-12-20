import Collatz.Community.Ledger.Row314RelayElevate
import Collatz.Community.Ledger.Row314RelayDrop
import Collatz.Community.Ledger.Row314RelaySwitch

/-!
Directed paths with ordinary clock contacts and a high trit shift.
Before the descending law, jumps in either direction require grade 27.
Afterward, all positive jumps are available and ten levels suffice
in reverse. Every other step uses exactly its specified implication.
-/
namespace CollatzConjecture.Row314RelayChain
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE to_two)
open Row314RelayInterval (Contact contact)
open Row314RelaySwitch (Move)
open Row314RelayElevate (Stable Falling identify lifted)
open Row314RelayDrop (Down)
open Row314RelayPositive (unit_pow double_pow)
open ThreeHeightSixGateCertificates (Form value)

set_option maxRecDepth 52000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8192

structure Hop where
  base : Form
  out : Form
  h : ℕ
  jump : Bool
  rev : Bool
  q : ℕ
  b : ℕ

def linear (f : Form) (a m : ℕ) : Form :=
  ⟨a+m*f.constant,m*f.slope⟩

def src (e : Hop) : Form := if e.jump then e.base else linear e.base 1 177147

def dst (e : Hop) : Form :=
  if e.jump then linear e.base 1 (177147*3^e.q*2^e.b) else linear e.base 2 1594323

def Threshold (late rev : Bool) (q : ℕ) :=
  (late=false → 27≤ q) ∧ (late=true → rev=true → 10≤ q)

def Good (late : Bool) (x : Form) (e : Hop) :=
  (e.jump=true → e.base.constant%3≠0 ∧ e.base.slope%3=0 ∧ Threshold late e.rev e.q) ∧
  Contact (src e) (if e.rev then e.out else x) e.h 0 ∧
  Contact (dst e) (if e.rev then x else e.out) (if e.jump then e.h+e.b else e.h) 0

instance (l : Bool) (x : Form) (e : Hop) : Decidable (Good l x e) := by
  unfold Good Threshold
  infer_instance

def walkOK (l : Bool) (y : Form) : List Hop → Form → Bool
  | [], x => decide (x.constant=y.constant ∧ x.slope=y.slope)
  | e::es, x => decide (Good l x e) && walkOK l y es e.out

abbrev Cell := Form × Bool

def fee (l : Bool) (e : Hop) : Bool := !e.jump && !(l && e.rev)
def bill (l : Bool) (es : List Hop) : List Cell :=
  (es.filter (fee l)).map fun e => (e.base,e.rev)

def Pay (P : ℕ → Prop) (cs : List Cell) :=
  ∀ c ∈ cs, ∀ t, Move c.2 (F P (value c.1 t)) (F P (6*value c.1 t))

variable {P : ℕ → Prop} {x y : Form} {l s : Bool} {p q u : ℕ} {e : Hop} {es : List Hop}

theorem linear_value (f : Form) (a m t : ℕ) :
    value (linear f a m) t=a+m*value f t := by
  simp only [linear,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem split_pay {cs ds : List Cell} :
    Pay P (cs++ds) ↔ Pay P cs ∧ Pay P ds := by
  simp only [Pay,List.mem_append]
  exact ⟨fun f => ⟨fun c h => f c (.inl h),fun c h => f c (.inr h)⟩,
    fun ⟨f,g⟩ c m => m.elim (f c) (g c)⟩

theorem higher (a : Stable P p) (h : p≤ q) : Stable P q :=
  fun _ m => a _ (dvd_trans (pow_dvd_pow 3 h) m)

theorem ten (i : Inv P) (d : Down P) : Stable P 10 := by
  rintro _ ⟨v,rfl⟩
  exact Row314RelayDrop.tail i d v

theorem reach (i : Inv P) (a : Stable P 27) (d : l=true → Down P)
    (m : Threshold l s q) (w : u%3≠0) :
    Move s (P u) (F P (3^q*u)) := by
  cases l with
  | false =>
    have t:=identify i (higher a (m.1 rfl)) w
    cases s
    · exact t.mp
    exact t.mpr
  | true =>
    cases s
    · exact lifted i (show Falling P q from fun v _ => d rfl v) w
    exact (identify i (higher (ten i (d rfl)) (m.2 rfl rfl)) w).mpr

theorem transport {A B C D : Prop} (h : Move s A B) (f : A ↔ C) (g : B ↔ D) :
    Move s C D := by
  cases s
  · exact fun w => g.mp (h (f.mpr w))
  exact fun w => f.mp (h (g.mpr w))

theorem transfer (i : Inv P) (a : Stable P 27) (d : l=true → Down P)
    (t : ℕ) (g : Good l x e)
    (z : fee l e=true → Move e.rev (F P (value e.base t)) (F P (6*value e.base t))) :
    Move e.rev (P (value (src e) t)) (P (value (dst e) t)) := by
  cases h : e.jump with
  | true =>
    obtain ⟨r,b,m⟩:=g.1 h
    have w : value e.base t%3≠0 := by
      unfold value
      rwa [Nat.add_mod,Nat.mul_mod,b,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
    have j:=reach i a d m (unit_pow w e.b)
    simp only [src,dst,h,if_true,linear_value]
    refine transport j (double_pow i e.b _) ?_
    unfold F
    rw [show 177147*(3^e.q*(2^e.b*value e.base t))=
        177147*3^e.q*2^e.b*value e.base t by ring]
  | false =>
    have b : Move e.rev (F P (value e.base t)) (F P (6*value e.base t)) := by
      by_cases k : l=true ∧ e.rev=true
      · rw [k.2]
        exact d k.1 _
      apply z
      rw [fee,h]
      cases l <;> cases r : e.rev <;> first | rfl | exact False.elim (k ⟨rfl,r⟩)
    have f:=to_two i (3*value e.base t)
    rw [show 2*(3*value e.base t)=6*value e.base t by omega,
        show 531441*(3*value e.base t)=1594323*value e.base t by omega] at f
    simp only [src,dst,h,Bool.false_eq_true,if_false,linear_value]
    exact transport b Iff.rfl f

theorem hop (i : Inv P) (a : Stable P 27) (d : l=true → Down P)
    (t : ℕ) (g : Good l x e)
    (z : fee l e=true → Move e.rev (F P (value e.base t)) (F P (6*value e.base t))) :
    P (value x t) → P (value e.out t) := by
  have p:=transfer i a d t g z
  have b:=contact i g.2.1 t
  have c:=contact i g.2.2 t
  cases r : e.rev with
  | false =>
    rw [r] at p
    simp only [r,Bool.false_eq_true,if_false] at b c
    exact transport (s:=false) p b c
  | true =>
    rw [r] at p
    simp only [r,if_true] at b c
    exact transport (s:=true) p b c

theorem path (i : Inv P) (a : Stable P 27) (d : l=true → Down P)
    (t : ℕ) (g : walkOK l y es x=true) (h : Pay P (bill l es)) :
    P (value x t) → P (value y t) := by
  induction es generalizing x with
  | nil =>
    simp only [walkOK,decide_eq_true_eq] at g
    rw [show value x t=value y t by unfold value;rw [g.1,g.2]]
    exact fun p => p
  | cons e es ih =>
    simp only [walkOK,Bool.and_eq_true,decide_eq_true_eq] at g
    have p:=hop i a d t g.1 (fun j => h (e.base,e.rev) (by
      apply List.mem_map.mpr
      exact ⟨e,List.mem_filter.mpr ⟨by simp,j⟩,rfl⟩) t)
    have w : Pay P (bill l es) := by
      intro c m
      obtain ⟨f,b,rfl⟩:=List.mem_map.mp m
      obtain ⟨k,r⟩:=List.mem_filter.mp b
      exact h _ (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ k,r⟩,rfl⟩)
    exact fun u => ih g.2 w (p u)

#print axioms linear_value
#print axioms split_pay
#print axioms higher
#print axioms ten
#print axioms reach
#print axioms transport
#print axioms transfer
#print axioms hop
#print axioms path
end CollatzConjecture.Row314RelayChain
