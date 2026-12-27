import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-!
# Transfers between two families of affine comparisons

The comparison at index n in one family follows from comparisons
at actual positive indices in the second. Each index is strictly below
a specified affine bound evaluated at n. In particular the same rule
checks strong induction steps within one family by taking the bound n.
-/
namespace CollatzConjecture.PowerPairTransfer
open ThreeHeightSixGateCertificates (Form value endpoint)
open private label endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 65000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 8192

abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)

structure Pair where
  left : Form
  right : Form

def Test (A : Pair) (P : ℕ → Prop) (n : ℕ) := P (value A.left n) ↔ P (value A.right n)

def substitute (b f : Form) : Form := ⟨value b f.constant,b.slope*f.slope⟩

structure Call where
  index : Form
  clock : ℕ
  reverse : Bool

def atEnd (b f : Form) (k : ℕ) := endpoint (substitute b f) k

def startAt (A : Pair) (c : Call) :=
  atEnd (if c.reverse then A.right else A.left) c.index c.clock

def stopAt (A : Pair) (c : Call) :=
  atEnd (if c.reverse then A.left else A.right) c.index c.clock

def fits (b : Form) (c : Call) :=
  0<c.index.constant ∧ c.index.constant<b.constant ∧ c.index.slope≤b.slope ∧
    2^c.clock ∣ c.index.slope

instance (b : Form) (c : Call) : Decidable (fits b c) := by unfold fits;infer_instance

def walk (A : Pair) (b : Form) : Form → List Call → Form → Bool
  | x, [], y => decide (x=y)
  | x, c::cs, y => decide (fits b c) && decide (x=startAt A c) &&
      walk A b (stopAt A c) cs y

structure Plan where
  source : Pair
  target : Pair
  bound : Form

def success (S : Plan) (f : Form) (k : ℕ) (cs : List Call) :=
  decide (2^k ∣ f.slope) &&
    walk S.target (substitute S.bound f) (atEnd S.source.left f k) cs
      (atEnd S.source.right f k)

variable {P : ℕ → Prop} {f b x y : Form} {A : Pair} {c : Call}
  {cs : List Call} {S : Plan} {k : ℕ}

theorem sub_value (b f : Form) (n : ℕ) :
    value (substitute b f) n = value b (value f n) := by
  change b.constant + b.slope*f.constant + b.slope*f.slope*n =
    b.constant + b.slope*(f.constant+f.slope*n)
  ring

theorem orbit (inv : Inv P) (ok : 2^k ∣ f.slope) (b : Form) (n : ℕ) :
    P (value b (value f n)) ↔ P (value (atEnd b f k) n) := by
  have p:=label inv k (value (substitute b f) n)
  have good : 2^k ∣ (substitute b f).slope := dvd_mul_of_dvd_right ok _
  rw [endpoint_value _ _ _ good,sub_value] at p
  exact p

theorem price (h : fits b c) (n : ℕ) :
    0<value c.index n ∧ value c.index n < value b n := by
  have l : 0<c.index.constant := h.1
  exact ⟨Nat.add_pos_left l _,Nat.add_lt_add_of_lt_of_le h.2.1 (Nat.mul_le_mul_right n h.2.2.1)⟩

theorem bridge (inv : Inv P) (n : ℕ) (ok : fits b c)
    (t : Test A P (value c.index n)) :
    P (value (startAt A c) n) ↔ P (value (stopAt A c) n) := by
  have l:=orbit inv ok.2.2.2 A.left n
  have r:=orbit inv ok.2.2.2 A.right n
  cases e : c.reverse
  · simp only [startAt,stopAt,e]
    exact l.symm.trans (t.trans r)
  simp only [startAt,stopAt,e]
  exact r.symm.trans (t.symm.trans l)

theorem connected (inv : Inv P) (n : ℕ) (ok : walk A b x cs y=true)
    (below : ∀ d, 0<d → d<value b n → Test A P d) :
    P (value x n) ↔ P (value y n) := by
  induction cs generalizing x with
  | nil =>
    have e : x=y := of_decide_eq_true ok
    rw [e]
  | cons h tail ih =>
    rw [walk] at ok
    obtain ⟨l,tailok⟩:=Bool.and_eq_true_iff.mp ok
    have valid : fits b h := of_decide_eq_true (Bool.and_eq_true_iff.mp l).1
    have same : x=startAt A h := of_decide_eq_true (Bool.and_eq_true_iff.mp l).2
    rw [same]
    have a:=price valid n
    exact (bridge inv n valid (below _ a.1 a.2)).trans (ih tailok)

def Paid (S : Plan) (P : ℕ → Prop) (n : ℕ) :=
  (∀ d, 0<d → d<value S.bound n → Test S.target P d) → Test S.source P n

theorem pay (inv : Inv P) (n : ℕ) (ok : success S f k cs=true) :
    Paid S P (value f n) := by
  intro below
  have pr : 2^k ∣ f.slope := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have p:=connected inv n (Bool.and_eq_true_iff.mp ok).2
  rw [sub_value] at p
  exact (orbit inv pr S.source.left n).trans ((p below).trans (orbit inv pr S.source.right n).symm)

def child (f : Form) (r : ℕ) : Form := ⟨value f r,3*f.slope⟩

inductive Tree where
  | leaf (clock : ℕ) (calls : List Call)
  | node (a b c : Tree)

def check (S : Plan) (f : Form) : Tree → Bool
  | .leaf j l => success S f j l
  | .node p q r => check S (child f 0) p && check S (child f 1) q && check S (child f 2) r

variable {t p q r : Tree}

theorem fork (a : check S (child f 0) p=true) (b : check S (child f 1) q=true)
    (c : check S (child f 2) r=true) : check S f (.node p q r)=true := by
  simp [check,a,b,c]

theorem decompose (f : Form) (r n : ℕ) : value (child f r) n=value f (r+3*n) := by
  change f.constant+f.slope*r+3*f.slope*n=f.constant+f.slope*(r+3*n)
  ring

theorem transfer (inv : Inv P) (ok : check S f t=true) (n : ℕ) : Paid S P (value f n) := by
  induction t generalizing n f with
  | leaf j l => exact pay inv n (k:=j) (cs:=l) ok
  | node a b c la lb lc =>
    simp only [check,Bool.and_eq_true_iff] at ok
    have move (r : ℕ) (e : n=r+3*(n/3)) : value f n=value (child f r) (n/3) := by
      rw [decompose,←e]
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with e|e|e
    · rw [move 0 (by omega)]
      exact la ok.1.1 (n/3)
    · rw [move 1 (by omega)]
      exact lb ok.1.2 (n/3)
    rw [move 2 (by omega)]
    exact lc ok.2 (n/3)

def Natural (A : Pair) : Plan := ⟨A,A,⟨0,1⟩⟩

theorem strong (each : ∀ n, 0<n → Paid (Natural A) P n) :
    ∀ n, 0<n → Test A P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos
    apply each n pos
    intro d dp lt
    change d<0+1*n at lt
    exact ih d (by omega) dp

#print axioms sub_value
#print axioms orbit
#print axioms price
#print axioms bridge
#print axioms connected
#print axioms pay
#print axioms fork
#print axioms decompose
#print axioms transfer
#print axioms strong
end CollatzConjecture.PowerPairTransfer
