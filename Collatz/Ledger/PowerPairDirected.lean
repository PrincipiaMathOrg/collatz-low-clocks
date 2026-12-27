import Collatz.Ledger.PowerPairTrace

/-!
# Directed affine implications for invariant labels

Every helper is used from left to right. Failure propagates to a
failed implication on the selected leaf, with its actual price.
The Call reverse flag is ignored by both the directed checker and proof.
-/
namespace CollatzConjecture.PowerPairDirected
open PowerPairTransfer
open PowerPairTrace (Uses)
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 95000
set_option maxHeartbeats 84000000
set_option exponentiation.threshold 8192

def Run (A : Pair) (P : ℕ → Prop) (n : ℕ) :=
  P (value A.left n) → P (value A.right n)

def path (A : Pair) (b : Form) : Form → List Call → Form → Bool
  | x, [], y => decide (x=y)
  | x, c::cs, y => decide (fits b c) && decide (x=atEnd A.left c.index c.clock) &&
      path A b (atEnd A.right c.index c.clock) cs y

def pass (S : Plan) (f : Form) (k : ℕ) (cs : List Call) :=
  decide (2^k ∣ f.slope) &&
    path S.target (substitute S.bound f) (atEnd S.source.left f k) cs
      (atEnd S.source.right f k)

def verify (S : Plan) (f : Form) : Tree → Bool
  | .leaf j l => pass S f j l
  | .node p q r => verify S (child f 0) p && verify S (child f 1) q && verify S (child f 2) r

theorem branch {S : Plan} {f : Form} {p q r : Tree}
    (a : verify S (child f 0) p=true) (b : verify S (child f 1) q=true)
    (c : verify S (child f 2) r=true) : verify S f (.node p q r)=true := by
  simp [verify,a,b,c]

theorem flow {P : ℕ → Prop} {A : Pair} {b : Form} {c : Call}
    (inv : Inv P) (n : ℕ) (ok : fits b c)
    (t : Run A P (value c.index n)) :
    P (value (atEnd A.left c.index c.clock) n) → P (value (atEnd A.right c.index c.clock) n) :=
  fun h => (orbit inv ok.2.2.2 A.right n).mp (t ((orbit inv ok.2.2.2 A.left n).mpr h))

variable {P : ℕ → Prop} {f b x y : Form} {A : Pair} {cs : List Call}
  {S : Plan} {t : Tree} {k : ℕ}

theorem walk_failure (inv : Inv P) (n : ℕ) (ok : path A b x cs y=true)
    (miss : ¬ (P (value x n) → P (value y n))) :
    ∃ c∈cs, fits b c ∧ ¬Run A P (value c.index n) := by
  induction cs generalizing x with
  | nil =>
    have e : x=y := of_decide_eq_true ok
    exact (miss (fun a => by rwa [←e])).elim
  | cons h tail ih =>
    rw [path] at ok
    obtain ⟨l,tailok⟩:=Bool.and_eq_true_iff.mp ok
    have valid : fits b h := of_decide_eq_true (Bool.and_eq_true_iff.mp l).1
    have same : x=atEnd A.left h.index h.clock := of_decide_eq_true (Bool.and_eq_true_iff.mp l).2
    rw [same] at miss
    by_cases v : Run A P (value h.index n)
    · obtain ⟨c,m,r⟩:=ih tailok (fun g => miss (fun a => g (flow inv n valid v a)))
      exact ⟨c,List.mem_cons_of_mem _ m,r⟩
    exact ⟨h,List.mem_cons_self ..,valid,v⟩

theorem leaf_failure (inv : Inv P) (ok : pass S f k cs=true) (n : ℕ)
    (miss : ¬Run S.source P (value f n)) :
    ∃ d, Uses f (value f n) d (.leaf k cs) ∧ 0<d ∧ d<value S.bound (value f n) ∧
      ¬Run S.target P d := by
  have div : 2^k ∣ f.slope := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have lo:=orbit inv div S.source.left n
  have hi:=orbit inv div S.source.right n
  obtain ⟨c,m,h,p⟩:=walk_failure inv n (Bool.and_eq_true_iff.mp ok).2
    (fun g => miss (fun a => hi.mpr (g (lo.mp a))))
  have fee:=price h n
  rw [sub_value] at fee
  exact ⟨_,⟨n,rfl,c,m,rfl⟩,fee.1,fee.2,p⟩

theorem failure (inv : Inv P) (ok : verify S f t=true) (n : ℕ)
    (miss : ¬Run S.source P (value f n)) :
    ∃ d, Uses f (value f n) d t ∧ 0<d ∧ d<value S.bound (value f n) ∧
      ¬Run S.target P d := by
  induction t generalizing n f with
  | leaf j l => exact leaf_failure inv ok n miss
  | node a b c la lb lc =>
    simp only [verify,Bool.and_eq_true_iff] at ok
    have move (r : ℕ) (e : n=r+3*(n/3)) : value f n=value (child f r) (n/3) := by
      rw [decompose,←e]
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with e|e|e
    · rw [move 0 (by omega)] at miss ⊢
      obtain ⟨x,m,p⟩:=la ok.1.1 (n/3) miss
      exact ⟨x,by rw [Uses];exact .inl m,p⟩
    · rw [move 1 (by omega)] at miss ⊢
      obtain ⟨x,m,p⟩:=lb ok.1.2 (n/3) miss
      exact ⟨x,by rw [Uses];exact .inr (.inl m),p⟩
    rw [move 2 (by omega)] at miss ⊢
    obtain ⟨x,m,p⟩:=lc ok.2 (n/3) miss
    exact ⟨x,by rw [Uses];exact .inr (.inr m),p⟩

#print axioms branch
#print axioms flow
#print axioms walk_failure
#print axioms leaf_failure
#print axioms failure
end CollatzConjecture.PowerPairDirected
