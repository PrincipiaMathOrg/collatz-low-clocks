import Collatz.Ledger.PowerPairTransfer

/-!
# Follow a failed transfer to an actual failed comparison

Walk and split choices retain one common parameter. No comparison may
be charged to the caller merely by satisfying a numerical bound.
-/
namespace CollatzConjecture.PowerPairTrace
open ThreeHeightSixGateCertificates (Form value)
open PowerPairTransfer
set_option maxHeartbeats 58000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 8192

def Uses (f : Form) (v d : ℕ) : Tree → Prop
  | .leaf _ cs => ∃ i, v=value f i ∧ ∃ c∈cs, d=value c.index i
  | .node a b c => Uses (child f 0) v d a ∨ Uses (child f 1) v d b ∨ Uses (child f 2) v d c

variable {P : ℕ → Prop} {f b x y : Form} {A : Pair} {cs : List Call}
  {S : Plan} {t : Tree} {k : ℕ}

theorem walk_failure (inv : Inv P) (n : ℕ) (ok : walk A b x cs y=true)
    (miss : ¬ (P (value x n) ↔ P (value y n))) :
    ∃ c∈cs, fits b c ∧ ¬Test A P (value c.index n) := by
  induction cs generalizing x with
  | nil =>
    have e : x=y := of_decide_eq_true ok
    exact (miss (by rw [e])).elim
  | cons h tail ih =>
    rw [walk] at ok
    obtain ⟨l,tailok⟩:=Bool.and_eq_true_iff.mp ok
    have valid : fits b h := of_decide_eq_true (Bool.and_eq_true_iff.mp l).1
    have same : x=startAt A h := of_decide_eq_true (Bool.and_eq_true_iff.mp l).2
    rw [same] at miss
    by_cases v : Test A P (value h.index n)
    · obtain ⟨c,m,r⟩:=ih tailok (fun g => miss ((bridge inv n valid v).trans g))
      exact ⟨c,List.mem_cons_of_mem _ m,r⟩
    exact ⟨h,List.mem_cons_self ..,valid,v⟩

theorem leaf_failure (inv : Inv P) (ok : success S f k cs=true) (n : ℕ)
    (miss : ¬Test S.source P (value f n)) :
    ∃ d, Uses f (value f n) d (.leaf k cs) ∧ 0<d ∧ d<value S.bound (value f n) ∧
      ¬Test S.target P d := by
  have div : 2^k ∣ f.slope := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have lo:=orbit inv div S.source.left n
  have hi:=orbit inv div S.source.right n
  obtain ⟨c,m,h,p⟩:=walk_failure inv n (Bool.and_eq_true_iff.mp ok).2
    (fun g => miss (lo.trans (g.trans hi.symm)))
  have fee:=price h n
  rw [sub_value] at fee
  exact ⟨_,⟨n,rfl,c,m,rfl⟩,fee.1,fee.2,p⟩

theorem failure (inv : Inv P) (ok : check S f t=true) (n : ℕ)
    (miss : ¬Test S.source P (value f n)) :
    ∃ d, Uses f (value f n) d t ∧ 0<d ∧ d<value S.bound (value f n) ∧
      ¬Test S.target P d := by
  induction t generalizing n f with
  | leaf j l => exact leaf_failure inv ok n miss
  | node a b c la lb lc =>
    simp only [check,Bool.and_eq_true_iff] at ok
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

#print axioms walk_failure
#print axioms leaf_failure
#print axioms failure
end CollatzConjecture.PowerPairTrace
