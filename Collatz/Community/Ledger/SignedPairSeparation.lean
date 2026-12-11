import Collatz.Community.Ledger.PositiveShadowLift
import Collatz.Community.Ledger.ExactGateReflection
namespace CollatzConjecture.SignedPairSeparation
open Function SignedOrbitRatio

private theorem power (k n : ℕ) : ∃ e,shortcutSlope k n=3^e := by
  induction k generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨e,eq⟩:=ih (shortcutStep n)
    rw [shortcutSlope,eq]
    split
    · exact ⟨e,by simp⟩
    exact ⟨e+1,by rw [pow_succ];ring⟩

private theorem distinct {x u v p q limit : ℕ} (large : limit<x) (left : u≤limit) (right : v≤limit)
    (a : x+u=3^p) (b : x+v=3^q) : u=v := by
  rcases lt_trichotomy p q with h|h|h
  · have gap:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show p+1≤q by omega)
    rw [pow_succ,←a,←b] at gap;omega
  · rw [h,←b] at a;omega
  have gap:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show q+1≤p by omega)
  rw [pow_succ,←b,←a] at gap;omega

/-- A gap between the two signed centres at the last precision clock rules
out all earlier equal-clock meetings on the positive lifts. -/
theorem apart {n s a j M : ℕ} (pos : 0<s) (shape : n+s=2^a) (room : s*M<n)
    (lc : neg^[a] s≤M) (hc : neg^[a] (9*s+1)≤M)
    (ne : neg^[a] s≠neg^[a] (9*s+1)) (clock : j≤a) :
    shortcutStep^[j] n≠shortcutStep^[j] (9*n-1) := by
  have np : 0<n := by omega
  have small:=ExactGateReflection.bound pos (show 2^a∣n+s by rw [shape])
  have large : M<shortcutStep^[a] n := by
    by_contra! bad
    exact (Nat.not_lt_of_ge (small.trans (Nat.mul_le_mul_left s bad))) room
  have right : 9*n-1+(9*s+1)=2^a*9 := by omega
  have lo:=PositiveShadowLift.sum (p:=a) pos (show n+s=2^a*1 by omega)
  have hi:=PositiveShadowLift.sum (p:=a) (by omega : 0<9*s+1) right
  obtain ⟨p,ep⟩:=power a n
  obtain ⟨q,eq⟩:=power a (9*n-1)
  rw [Nat.mul_one,ep] at lo
  rw [eq,show (3:ℕ)^q*9=3^(q+2) by rw [pow_add];rfl] at hi
  intro joined
  have late : shortcutStep^[a] n=shortcutStep^[a] (9*n-1) := by
    rw [show a=(a-j)+j by omega,iterate_add_apply _ _ _ n,iterate_add_apply _ _ _ (9*n-1),joined]
  rw [←late] at hi
  exact ne (distinct large lc hc lo hi)

/-- A finite invariant set on signed pairs verifies both the last-clock
gap and both magnitude bounds for every precision. -/
def verify (M : ℕ) (book : List (ℕ×ℕ)) := book.all fun p =>
  decide (p.1≤M ∧ p.2≤M ∧ p.1≠p.2) && book.contains (neg p.1,neg p.2)

theorem orbit {M : ℕ} {book : List (ℕ×ℕ)} (ok : verify M book=true)
    {s z : ℕ} (hit : (s,z)∈book) (j : ℕ) :
    neg^[j] s≤M ∧ neg^[j] z≤M ∧ neg^[j] s≠neg^[j] z := by
  induction j generalizing s z with
  | zero => exact (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ok) _ hit)).1 |> of_decide_eq_true
  | succ j ih =>
    have step : (neg s,neg z)∈book := by
      simpa using (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ok) _ hit)).2
    rw [iterate_succ_apply,iterate_succ_apply]
    exact ih step

#print axioms apart
#print axioms orbit
end CollatzConjecture.SignedPairSeparation
