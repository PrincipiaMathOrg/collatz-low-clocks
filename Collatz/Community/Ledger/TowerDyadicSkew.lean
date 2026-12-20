import Collatz.Community.Ledger.TowerMeetingOffsets

namespace CollatzConjecture.TowerDyadicSkew
open Function TowerMeetingOffsets
open private split_time before from Collatz.Community.Ledger.TowerMeetingOffsets

def exponent (m : ℕ) := 2*m+1
def crest (m : ℕ) := 2^(exponent m)+1
def target (m : ℕ) := 3^(m+1)+1

private theorem pow_first (a : ℕ) : First (2^a) a := by
  apply checked
  induction a with
  | zero => decide
  | succ a ih =>
    have pos:=Nat.two_pow_pos a
    have no : 2^(a+1) ≠ 1 := by rw [pow_succ];omega
    have step : shortcutStep (2^(a+1))=2^a := by rw [pow_succ,Nat.mul_comm];simp [shortcutStep]
    simpa [checks,no,step] using ih

private theorem price (m : ℕ) : shortcutStep^[2*m] 2=2 ∧ shortcutSlope (2*m) 2=3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.mul_succ,split_time,shortcutSlope_add,ih.1,ih.2,pow_succ]
    exact ⟨by decide,by rw [show shortcutSlope 2 2=3 by decide]⟩

theorem arm_prefix (m : ℕ) : First (crest m-1) (exponent m) ∧
    shortcutStep^[exponent m] (3*crest m-1)=target m := by
  have low : crest m-1=2^(exponent m) := by simp [crest]
  have form : 3*crest m-1=2+2^(exponent m)*3 := by unfold crest;omega
  have base : shortcutStep^[exponent m] 2=1 := by
    rw [exponent,iterate_succ_apply',(price m).1];decide
  have sl : shortcutSlope (exponent m) 2=3^m := by
    rw [exponent,shortcutSlope_add,(price m).1,(price m).2,show shortcutSlope 1 2=1 by decide,Nat.mul_one]
  refine ⟨low ▸ pow_first _,?_⟩
  rw [form,shortcutIterate_add_pow,base,sl,target,pow_succ];omega

theorem upper_pair (m : ℕ) (pos : 0 < m) : shortcutStep^[2] (3*crest m-1)=shortcutStep^[2] (9*crest m-1) := by
  have two : 2≤exponent m := by unfold exponent;omega
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le two
  let q:=2^k
  have form : crest m=4*q+1 := by rw [crest,eq,pow_add];rfl
  rw [form]
  have low : 3*(4*q+1)-1=2+2^2*(3*q) := by omega
  have high : 9*(4*q+1)-1=8+2^2*(9*q) := by omega
  rw [low,high,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[2] 2=2 by decide,show shortcutStep^[2] 8=2 by decide,
    show shortcutSlope 2 2=3 by decide,show shortcutSlope 2 8=1 by decide];ring

theorem top_prefix (m : ℕ) (pos : 0 < m) :
    shortcutStep^[exponent m] (9*crest m-1)=target m := by
  obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le (show 2≤exponent m by unfold exponent;omega)
  have p:=(arm_prefix m).2
  rw [e,split_time] at p ⊢
  rwa [←upper_pair m pos]

private theorem floor_bound (z k : ℕ) : z≤2^k*shortcutStep^[k] z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have lower : z≤2*shortcutStep z := by simp only [shortcutStep,Nat.even_iff];split <;> omega
    have next:=Nat.mul_le_mul_left 2 (ih (shortcutStep z))
    rw [pow_succ,iterate_succ_apply]
    exact lower.trans (next.trans_eq (by ring))

/-- A lower arm which is a pure power of two can meet the upper arm above
the terminal cycle only with a strictly positive, linearly growing skew. -/
theorem forced {x y m i j : ℕ} (hx : First x (exponent m))
    (hy : shortcutStep^[exponent m] y=target m)
    (eq : shortcutStep^[i] x=shortcutStep^[j] y) (above : 2<shortcutStep^[i] x) :
    i+m<j := by
  have bi:=before hx above
  have residual:=(remaining hx bi.le).1
  rw [eq] at residual
  have ends : ∃ n : ℕ, shortcutStep^[n] y=1 :=
    ⟨j+(exponent m-i),(split_time y j _).trans residual⟩
  let b:=Nat.find ends
  have first : First y b := ⟨Nat.find_spec ends,fun k lt => Nat.find_min ends lt⟩
  have delta:=offset_forced hx first eq above
  have floor:=floor_bound (target m) m
  have lower : 2 < shortcutStep^[m] (target m) := by
    have comp:=Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) m
    by_contra! small
    have cap:=Nat.mul_le_mul_left (2^m) small
    have combined:=floor.trans cap
    unfold target at combined
    rw [pow_succ] at combined
    omega
  have out : 2 < shortcutStep^[exponent m+m] y := by rw [split_time,hy];exact lower
  have late:=before first out
  omega

theorem both (m i j : ℕ) (pos : 0 < m) (above : 2<shortcutStep^[i] (crest m-1))
    (hit : shortcutStep^[i] (crest m-1)=shortcutStep^[j] (3*crest m-1) ∨
           shortcutStep^[i] (crest m-1)=shortcutStep^[j] (9*crest m-1)) : i+m<j := by
  rcases hit with h|h
  · exact forced (arm_prefix m).1 (arm_prefix m).2 h above
  · exact forced (arm_prefix m).1 (top_prefix m pos) h above

/-- The original invariant-label question on this family is exactly the
label of the exponential target against 1. -/
theorem labels (m : ℕ) (P : ℕ→Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (P (crest m-1) ↔ P (3*crest m-1)) ↔ (P 1 ↔ P (target m)) := by
  have chain (z k : ℕ) : P z ↔ P (shortcutStep^[k] z) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have lo:=chain (crest m-1) (exponent m)
  have hi:=chain (3*crest m-1) (exponent m)
  rw [(arm_prefix m).1.1] at lo
  rw [(arm_prefix m).2] at hi
  rw [lo,hi]

#print axioms arm_prefix
#print axioms top_prefix
#print axioms both
#print axioms labels
end CollatzConjecture.TowerDyadicSkew
