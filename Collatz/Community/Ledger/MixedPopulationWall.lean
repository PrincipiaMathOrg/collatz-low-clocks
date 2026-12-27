import Collatz.Community.Ledger.ExactGateReflection
import Collatz.Community.Ledger.CommonRankIndependentWall
namespace CollatzConjecture.MixedPopulationWall
open Function
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall

/-- Uniform post-precision comparison for a variable positive multiplier. -/
theorem suffix {b a d v p q c h e : ℕ} (dv : 0 < v) (pos : 3 ≤ c)
    (origin : b+d=2^a*v) (endLo : shortcutStep^[a] b+1=3^p*v)
    (endHi : shortcutStep^[a] (9*b-1)+c=3^q*v)
    (gap : q+e ≤ p) (scale : 2^(a+e)<3^p) (lim : h ≤ e) :
    b ≤ shortcutStep^[a+h] b ∧ shortcutStep^[a+h] (9*b-1)+1 < shortcutStep^[a+h] b := by
  let lo:=shortcutStep^[a] b
  let hi:=shortcutStep^[a] (9*b-1)
  change lo+1=3^p*v at endLo;change hi+c=3^q*v at endHi
  have pm:=Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : h+q≤p))
  rw [pow_add,Nat.mul_assoc,←endHi,←endLo,Nat.mul_add] at pm
  have pc:=Nat.mul_le_mul_left (3^h) pos
  have ph : 0<(3:ℕ)^h := by positivity
  have less : 3^h*(hi+1)<lo := by rw [Nat.mul_add,Nat.mul_one];omega
  have order:=(upper_bound hi h).trans_lt (less.trans_le (minimum lo h))
  have bound:=Nat.mul_le_mul_left (2^h) (by omega : b≤2^a*v)
  rw [←Nat.mul_assoc,←pow_add] at bound
  have big:=(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : h+a≤a+e)).trans_lt scale
  have strong:=bound.trans_lt (Nat.mul_lt_mul_of_pos_right big dv)
  have next : 2^h*b≤lo := by omega
  rw [Nat.add_comm a h,iterate_add_apply,iterate_add_apply]
  exact ⟨Nat.le_of_mul_le_mul_left (next.trans (minimum lo h)) (Nat.two_pow_pos _),Nat.lt_of_mul_lt_mul_left order⟩

theorem wall {b a d v p q c e : ℕ} (dv : 0 < v) (small : v≤2^e) (pos : 3 ≤ c)
    (budget : 768 ≤ a) (dpos : 0 < d) (size : 2*d < b) (origin : b+d=2^a*v)
    (endLo : shortcutStep^[a] b+1=3^p*v) (endHi : shortcutStep^[a] (9*b-1)+c=3^q*v)
    (gap : q+e≤p) (scale : 2^(a+e)<3^p) :
    b<2^(a+e) ∧ ∀ j ≤ max 768 b.log2, b≤d*shortcutStep^[j] b ∧ shortcutStep^[j] b≠shortcutStep^[j] (9*b-1) := by
  have pcap:=Nat.mul_le_mul_left (2^a) small
  rw [←pow_add,←origin] at pcap
  have bound : b<2^(a+e) := by omega
  have log:=(Nat.log2_lt (by omega : b≠0)).mpr bound
  refine ⟨bound,?_⟩
  intro j lim
  by_cases early : j≤a
  · have floor:=ExactGateReflection.bound (n:=b) (d:=d) (j:=j) dpos
      (by rw [origin];exact (pow_dvd_pow 2 early).trans (dvd_mul_right ..))
    have sep:=(suffix dv pos origin endLo endHi gap scale (Nat.zero_le e)).2
    simp only [Nat.add_zero] at sep
    refine ⟨floor,?_⟩;intro joined
    have same : shortcutStep^[a] b=shortcutStep^[a] (9*b-1) := by
      rw [show a=(a-j)+j by omega,iterate_add_apply _ _ _ b,iterate_add_apply _ _ _ (9*b-1),joined]
    omega
  have h : j-a≤e := by omega
  obtain ⟨floor,sep⟩:=suffix dv pos origin endLo endHi gap scale h
  rw [show a+(j-a)=j by omega] at floor sep
  exact ⟨floor.trans (Nat.le_mul_of_pos_left _ dpos),by omega⟩

theorem geometric (a b r s t : ℕ) (base : (2:ℕ)^a<3^b) (step : (2:ℕ)^r < 3^s) :
    (2:ℕ)^(a+r*t)<3^(b+s*t) := by
  induction t with
  | zero => simpa using base
  | succ t ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,pow_add (2:ℕ) (a+r*t) r,pow_add (3:ℕ) (b+s*t) s]
    exact Nat.mul_lt_mul_of_lt_of_lt ih step

#print axioms suffix
#print axioms wall
#print axioms geometric
end CollatzConjecture.MixedPopulationWall
