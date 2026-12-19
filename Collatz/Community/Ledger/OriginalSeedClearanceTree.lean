import Collatz.Community.Ledger.OriginalPrimitiveTwoCenter

/-! # A finite tree proving an all-clock bound on a range of ordinary seeds

At a node the source is r+d*t and its current iterate is c+p*t. The tree
tests whether an entire congruence class drops, or divides it into its two
binary children. A singleton may continue for the specified number of
additional steps. -/
namespace CollatzConjecture.OriginalSeedClearanceTree

open Function
open private two from Collatz.Community.Ledger.OriginalPrimitiveTwoCenter
local notation "T" => shortcutStep
set_option Elab.async false

private def hop (x : ℕ) := if x%2=0 then x/2 else (3*x+1)/2
private def rate (x : ℕ) := if x%2=0 then 1 else 3

private theorem step (x : ℕ) : T x=hop x := by simp only [shortcutStep,hop,Nat.even_iff]

private theorem pair (x t : ℕ) : T (x+2*t)=hop x+rate x*t := by
  have id:=shortcutIterate_add_pow 1 x t
  have slope : shortcutSlope 1 x=rate x := by
    by_cases parity : Even x <;> simp [shortcutSlope,rate,←Nat.even_iff,parity]
  simpa only [pow_one,iterate_one,slope,step] using id

private def descent (ceiling b : ℕ) : ℕ→ℕ→Bool
  | 0,x => decide (x<b)
  | k+1,x => if x<b then true else decide (x<ceiling) && descent ceiling b k (hop x)

private theorem descent_sound {ceiling b : ℕ} (old : ∀ a<b, ∀ i, T^[i] a<ceiling)
    {k x : ℕ} (check : descent ceiling b k x=true) (i : ℕ) : T^[i] x<ceiling := by
  induction k generalizing x i with
  | zero => exact old x (of_decide_eq_true check) i
  | succ k ih =>
    by_cases cheaper : x<b
    · exact old x cheaper i
    · simp only [descent,ite_eq_right cheaper,Bool.and_eq_true,decide_eq_true_eq] at check
      cases i with
      | zero => exact check.1
      | succ i => rw [iterate_succ_apply,step];exact ih check.2 i

private def cheap (bound r d c p : ℕ) : Bool :=
  decide (bound<r ∨ (p≤d ∧ (c<r ∨ (r<2 ∧ c+p<r+d))))

def tree (bound ceiling fuel : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,r,d,c,p => if cheap bound r d c p then true else
      decide (bound<d) && (if r<2 then true else descent ceiling r fuel c)
  | k+1,r,d,c,p => if cheap bound r d c p then true else
      decide (c+p*(bound/d)<ceiling) &&
      (tree bound ceiling fuel k r (2*d) (hop c) (rate c*p) &&
        tree bound ceiling fuel k (r+d) (2*d) (hop (c+p)) (rate (c+p)*p))

private theorem cheap_sound {bound r d c p t : ℕ} (check : cheap bound r d c p=true)
    (start : 2≤r+d*t) (cap : r+d*t≤bound) : c+p*t<r+d*t := by
  change decide _ = true at check
  rcases of_decide_eq_true check with large | ⟨small,drop | ⟨lo,drop⟩⟩
  · omega
  · exact Nat.add_lt_add_of_lt_of_le drop (Nat.mul_le_mul_right _ small)
  · have tp : 0<t := by
      by_contra! h
      have z : t=0 := by omega
      simp [z] at start;omega
    have split : t=(t-1)+1 := by omega
    have coeff:=Nat.mul_le_mul_right (t-1) small
    rw [split,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one]
    omega

private theorem tree_sound (k : ℕ) {bound ceiling fuel r d c p : ℕ} (dp : 0<d) (check : tree bound ceiling fuel k r d c p=true)
    (t : ℕ) (start : 2≤r+d*t) (cap : r+d*t≤bound)
    (old : ∀ a<r+d*t, ∀ i, T^[i] a<ceiling) (i : ℕ) : T^[i] (c+p*t)<ceiling := by
  induction k generalizing r d c p t i with
  | zero =>
    by_cases quick : cheap bound r d c p=true
    · exact old _ (cheap_sound quick start cap) i
    · simp only [tree,ite_eq_right quick,Bool.and_eq_true,decide_eq_true_eq] at check
      have zero : t=0 := by
        by_contra! h
        have ad:=Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero h)
        omega
      subst t
      simp only [Nat.mul_zero,Nat.add_zero] at *
      rw [ite_eq_right (by omega)] at check
      exact descent_sound old check.2 i
  | succ k ih =>
    by_cases quick : cheap bound r d c p=true
    · exact old _ (cheap_sound quick start cap) i
    · simp only [tree,ite_eq_right quick,Bool.and_eq_true,decide_eq_true_eq] at check
      cases i with
      | zero =>
        have le : t≤bound/d := (Nat.le_div_iff_mul_le dp).mpr (by rw [Nat.mul_comm];omega)
        exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left p le) c) check.1
      | succ i =>
        have child (e u : ℕ) (split : t=e+2*u) (ok :
            tree bound ceiling fuel k (r+d*e) (2*d) (hop (c+p*e)) (rate (c+p*e)*p)=true) :
            T^[i+1] (c+p*t)<ceiling := by
          have source : r+d*t=(r+d*e)+(2*d)*u := by rw [split];ring
          have val : c+p*t=(c+p*e)+2*(p*u) := by rw [split];ring
          rw [iterate_succ_apply,val,pair,←Nat.mul_assoc]
          exact ih (by omega) ok u (source ▸ start) (source ▸ cap) (source ▸ old) i
        by_cases e : t%2=0
        · exact child 0 (t/2) (by omega) (by simpa using check.2.1)
        · exact child 1 (t/2) (by omega) (by simpa using check.2.2)

theorem fork {bound ceiling fuel k r d c p : ℕ} (safe : c+p*(bound/d)<ceiling)
    (left : tree bound ceiling fuel k r (2*d) (hop c) (rate c*p)=true)
    (right : tree bound ceiling fuel k (r+d) (2*d) (hop (c+p)) (rate (c+p)*p)=true) :
    tree bound ceiling fuel (k+1) r d c p=true := by
  by_cases cut : cheap bound r d c p=true <;> simp [tree,cut,safe,left,right]

/-- Any certificate bounds the complete forward orbits of all seeds up to
the indicated limit. -/
theorem bounded {bound ceiling fuel depth : ℕ} (hc : 2<ceiling)
    (cert : tree bound ceiling fuel depth 0 1 0 1=true) {s : ℕ} (cap : s≤bound) :
    ∀ j, T^[j] s<ceiling := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases base : s≤2
    · exact fun j=>(two base j).trans_lt hc
    · have old : ∀ a<s, ∀ i, T^[i] a<ceiling := fun a ha=>ih a ha (ha.le.trans cap)
      intro j
      have start : 2 ≤ s := by omega
      simpa using tree_sound depth (by decide) cert s (by simpa using start)
        (by simpa using cap) (by simpa using old) j

#print axioms bounded
end CollatzConjecture.OriginalSeedClearanceTree
