import Collatz.Community.Ledger.MersenneSharpMeeting

/-!
# Early meetings of actual repunits and full affine progressions

Up to time m-2 there are no isolated coincidences. Even with independent
clocks, contact between X j and X (j+r) forces equality on every lift of
the corresponding residue of X j. This permits a direct count using low
bits of the index, for individual gaps or consecutive blocks.
-/
namespace CollatzConjecture.MersenneResidues
open Function
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
/-- The endpoint and total odd count on a complete input progression. -/
theorem translate (n x t : ℕ) :
    T^[n] (x+2^n*t) = T^[n] x + 3^(sharpOdds n x)*t ∧
    sharpOdds n (x+2^n*t) = sharpOdds n x := by
  induction n generalizing x t with
  | zero => simp [sharpOdds]
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply T n x,sharpOdds,sharpOdds]
    have ev : Even (x+2^(n+1)*t) ↔ Even x := by
      rw [pow_succ',mul_assoc,Nat.even_iff,Nat.even_iff]
      omega
    by_cases h : Even x
    · have step : T (x+2^(n+1)*t)=T x+2^n*t := by
        rw [pow_succ',mul_assoc]
        rw [Nat.even_iff] at h
        unfold shortcutStep
        simp only [Nat.even_iff]
        split_ifs <;> omega
      rw [ite_eq_left (ev.mpr h),ite_eq_left h,step]
      exact ih _ _
    · have step : T (x+2^(n+1)*t)=T x+2^n*(3*t) := by
        have e : 2^n*(3*t)=3*(2^n*t) := by ring
        rw [pow_succ',mul_assoc,e]
        rw [Nat.even_iff] at h
        unfold shortcutStep
        simp only [Nat.even_iff]
        split_ifs <;> omega
      rw [ite_eq_right (mt ev.mp h),ite_eq_right h,step]
      obtain ⟨a,b⟩ := ih (T x) (3*t)
      rw [a,b,pow_succ,mul_assoc]
      exact ⟨rfl,rfl⟩

private theorem leading_identity {m j L p q c d : ℕ}
    (big : L+2 ≤ m) (lt : j < m)
    (pL : p ≤ 3^L) (qL : q ≤ 3^L) (cL : c ≤ 3^L) (dL : d ≤ 3^L) (pos : 0 < q)
    (eq : p*X j+c=q*X m+d) : p*9^j=q*9^m := by
  have scaled : p*9^j+(8*c+q)=q*9^m+(8*d+p) := by
    rw [X_eq,X_eq]
    linarith only [eq]
  have large : 9*3^L < (9:ℕ)^j := by
    by_contra! le
    have u := Nat.mul_le_mul pL le
    have v : 3^L*(9*3^L) = 9*(9:ℕ)^L := by
      rw [mul_left_comm (3^L) 9,← Nat.mul_pow]
    rw [v] at u
    have w := Nat.pow_le_pow_right (by decide : 0 < 9) big
    rw [pow_add] at w
    have t := Nat.le_mul_of_pos_left ((9:ℕ)^m) pos
    have s := Nat.pow_le_pow_left (by decide : 3 ≤ 9) L
    have r : 0 < (9:ℕ)^L := by positivity
    omega
  have front : 8*c+q < 9^j := by omega
  have back : 8*d+p < 9^j := by omega
  have mod := congrArg (· % 9^j) scaled
  have jf : 9^m = 9^(m-j)*9^j := by rw [← pow_add,Nat.sub_add_cancel lt.le]
  rw [jf,← mul_assoc q,Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt front,Nat.mod_eq_of_lt back] at mod
  omega

theorem meeting_slope {j r n : ℕ} (pr : 0 < r) (big : n+2 ≤ j+r)
    (hit : T^[n] (X j) = T^[n] (X (j+r))) :
    3^(sharpOdds n (X j)) = 3^(sharpOdds n (X (j+r))) * 9^r := by
  obtain ⟨c,u,p⟩ := sharp_affine n (X j)
  obtain ⟨d,v,q⟩ := sharp_affine n (X (j+r))
  rw [hit,v] at u
  have pos : 0 < (2:ℕ)^n := by positivity
  have e := leading_identity big (Nat.lt_add_of_pos_right pr)
    (Nat.pow_le_pow_right (by decide : 0 < 3) (sharp_le n (X j)))
    (Nat.pow_le_pow_right (by decide : 0 < 3) (sharp_le n (X (j+r))))
    (by omega : c ≤ 3^n) (by omega : d ≤ 3^n) (by positivity) u.symm
  rw [add_comm j r,pow_add,← mul_assoc] at e
  rw [add_comm j r]
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (9:ℕ)^j) e

def WholeLink (r n x : ℕ) : Prop :=
  ∀ t : ℕ, T^[n] (x+2^n*t) = T^[n] (9^r*(x+2^n*t)+X r)

theorem lift_index (j r : ℕ) : X (j+r) = 9^r*X j+X r := by
  rw [add_comm j r,X_add,X_eq,add_comm (X r)]

/-- A sufficiently early scalar contact is equivalent to equality
    on the entire dyadic progression of the earlier start. -/
theorem whole_link_iff {j r n : ℕ} (pr : 0 < r) (big : n+2 ≤ j+r) :
    T^[n] (X j) = T^[n] (X (j+r)) ↔ WholeLink r n (X j%2^n) := by
  let x := X j%2^n
  let u := X j/2^n
  have e : X j=x+2^n*u := (Nat.mod_add_div _ _).symm
  have form (v : ℕ) : 9^r*(x+2^n*v)+X r=9^r*x+X r+2^n*(9^r*v) := by ring
  constructor
  · intro h
    have b := meeting_slope pr big h
    rw [lift_index,e,form,(translate n x u).2,(translate n _ _).2] at b
    rw [lift_index,e,form,(translate n x u).1,(translate n _ _).1,b,mul_assoc] at h
    have core := Nat.add_right_cancel h
    intro v
    change T^[n] (x+2^n*v) = T^[n] (9^r*(x+2^n*v)+X r)
    rw [form,(translate n x v).1,(translate n _ _).1,core,b,mul_assoc]
  · intro h
    rw [lift_index,e]
    exact h u

def BothClocks (j r n : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ T^[a] (X j) = T^[b] (X (j+r))

theorem both_clocks_iff {j r n : ℕ} (pr : 0 < r) (big : n+2 ≤ j+r) :
    BothClocks j r n ↔ WholeLink r n (X j%2^n) := by
  rw [← whole_link_iff pr big]
  constructor
  · rintro ⟨a,b,ha,hb,eq⟩
    have h := short_synchrony (Nat.lt_add_of_pos_right pr)
      (by omega : max a b+2 ≤ j+r) eq
    subst b
    rw [← Nat.sub_add_cancel ha,iterate_add_apply,iterate_add_apply,eq]
  · exact fun h => ⟨n,n,le_rfl,le_rfl,h⟩

theorem index_periodic {i j r n : ℕ} (pr : 0 < r) (bi : n+2 ≤ i+r) (bj : n+2 ≤ j+r)
    (mod : i%2^n=j%2^n) : BothClocks i r n ↔ BothClocks j r n := by
  rw [both_clocks_iff pr bi,both_clocks_iff pr bj,(X_mod_iff n i j).mpr mod]

#print axioms meeting_slope
#print axioms whole_link_iff
#print axioms both_clocks_iff
#print axioms index_periodic

/-- Over a block ending at m, pairwise meetings between neighbors
    suffice for every earlier member to meet the final repunit. -/
theorem consecutive_iff {m R n : ℕ} (hr : R < m) (big : n+2 ≤ m) :
    (∀ r : ℕ, 0 < r → r ≤ R → BothClocks (m-r) r n) ↔
    (∀ r : ℕ, 0 < r → r ≤ R → T^[n] (X (m-r)) = T^[n] (X (m-r+1))) := by
  have aux (r : ℕ) (p : 0 < r) (b : r ≤ R) :
      BothClocks (m-r) r n ↔ T^[n] (X (m-r)) = T^[n] (X m) := by
    rw [both_clocks_iff p (by omega),← whole_link_iff p (by omega),Nat.sub_add_cancel (by omega : r ≤ m)]
  constructor
  · intro h
    have f (r : ℕ) (b : r ≤ R) : T^[n] (X (m-r)) = T^[n] (X m) := by
      by_cases p : 0 < r
      · exact (aux r p b).mp (h r p b)
      · rw [show r=0 by omega,Nat.sub_zero]
    intro r p b
    rw [show m-r+1=m-(r-1) by omega,f r b,f (r-1) (by omega)]
  · intro h r p b
    apply (aux r p b).mpr
    clear p
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [h (r+1) (by omega) b,show m-(r+1)+1=m-r by omega]
      exact ih (by omega)

#print axioms consecutive_iff
end CollatzConjecture.MersenneResidues
