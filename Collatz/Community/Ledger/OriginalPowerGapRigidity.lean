import Collatz.Community.Ledger.OriginalHighPathDistortion

/-! # Distinct products of powers are incompatible with two high observed paths

The separation estimate needs only the relative gap between the nearest
powers of two and three. A single numerical bound then applies to all
observed odd counts and both orientations.
-/
namespace CollatzConjecture.OriginalPowerGapRigidity

open OriginalHighPathDistortion
set_option Elab.async false
set_option maxHeartbeats 270000

def Away (R x y : ℕ) := x=y ∨ R*min x y ≤ (R-1)*max x y

private theorem flip {R x y : ℕ} (h : Away R x y) : Away R y x := by
  rcases h with same|far
  · exact Or.inl same.symm
  · exact Or.inr (by rwa [min_comm,max_comm])

private theorem scaled {R x y : ℕ} (h : Away R x y) (k : ℕ) : Away R (k*x) (k*y) := by
  rcases h with rfl|far
  · exact Or.inl rfl
  · apply Or.inr
    rcases Nat.le_total x y with order|order
    · rw [min_eq_left order,max_eq_right order] at far
      rw [min_eq_left (Nat.mul_le_mul_left k order),max_eq_right (Nat.mul_le_mul_left k order)]
      simpa only [Nat.mul_left_comm R k,Nat.mul_left_comm (R-1) k] using Nat.mul_le_mul_left k far
    · rw [min_eq_right order,max_eq_left order] at far
      rw [min_eq_right (Nat.mul_le_mul_left k order),max_eq_left (Nat.mul_le_mul_left k order)]
      simpa only [Nat.mul_left_comm R k,Nat.mul_left_comm (R-1) k] using Nat.mul_le_mul_left k far

private theorem unit {R z : ℕ} (big : 2 ≤ R) (positive : 0 < z) : Away R 1 z := by
  by_cases eqn : z=1
  · exact Or.inl eqn.symm
  · apply Or.inr
    rw [min_eq_left positive,max_eq_right positive,Nat.mul_one]
    exact (show R ≤ (R-1)*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))

private theorem ordered {R H p q a b : ℕ} (two : 2 ≤ R)
    (small : ∀ e ≤ H, ∀ f, Away R (2^e) (3^f)) (ord : p ≤ q) (hq : q ≤ H) :
    Away R (2^p*3^a) (2^q*3^b) := by
  obtain ⟨e,rfl⟩:=Nat.exists_eq_add_of_le ord
  rcases Nat.le_total a b with low|high
  · obtain ⟨f,rfl⟩:=Nat.exists_eq_add_of_le low
    have h:=scaled (unit two (by positivity : 0 < 2^e*3^f)) (2^p*3^a)
    rw [Nat.mul_one] at h
    convert h using 1; rw [pow_add,pow_add]; ring
  · obtain ⟨f,rfl⟩:=Nat.exists_eq_add_of_le high
    have h:=scaled (flip (small e (by omega) f)) (2^p*3^b)
    convert h using 1 <;> rw [pow_add] <;> ring

theorem products {R H p q a b : ℕ} (two : 2 ≤ R)
    (small : ∀ e ≤ H, ∀ f, Away R (2^e) (3^f)) (hp : p ≤ H) (hq : q ≤ H) :
    Away R (2^p*3^a) (2^q*3^b) := by
  rcases Nat.le_total p q with pq|qp
  · exact ordered two small pq hq
  · exact flip (ordered two small qp hp)

theorem separation {K L R x y : ℕ} {u v : ℚ} (rp : 0 < R) (xp : 0 < x) (yp : 0 < y)
    (large : L*R < K) (hu : Loss K L u) (hv : Loss K L v) (apart : Away R x y)
    (eqn : u*(y:ℚ)=v*(x:ℚ)) : x=y := by
  have price : (L:ℚ)*R < K := by exact_mod_cast large
  have posK : (0:ℚ) < K := by exact_mod_cast (show 0 < K by omega)
  have posR : (0:ℚ) ≤ R := by positivity
  have rcast : ((R-1:ℕ):ℚ)=(R:ℚ)-1 := by rw [Nat.cast_sub rp,Nat.cast_one]
  have close {z : ℚ} (h : Loss K L z) : (R:ℚ)-1 < R*z := by
    have a:=(mul_le_mul_of_nonneg_right h.error posR).trans_lt price
    apply lt_of_mul_lt_mul_left (a:=(K:ℚ))
    · nlinarith only [a]
    · exact posK.le
  have impossible {a b : ℕ} {p q : ℚ} (bp : 0 < b) (hp : Loss K L p) (hq : Loss K L q)
      (bound : R*a ≤ (R-1)*b) (join : p*(b:ℚ)=q*(a:ℚ)) : False := by
    have up : (R:ℚ)*a ≤ ((R-1:ℕ):ℚ)*b := by exact_mod_cast bound
    rw [rcast] at up
    have qcap:=mul_le_mul_of_nonneg_right hq.upper (show (0:ℚ) ≤ a by positivity)
    have reached : (p:ℚ)*b ≤ a := join.le.trans (by simpa only [one_mul] using qcap)
    have tighter:=mul_lt_mul_of_pos_right (close hp) (show (0:ℚ) < b by exact_mod_cast bp)
    have weak:=mul_le_mul_of_nonneg_left reached posR
    nlinarith only [up,tighter,weak]
  rcases apart with h|h
  · exact h
  · rcases lt_trichotomy x y with less|rfl|more
    · rw [min_eq_left less.le,max_eq_right less.le] at h
      exact (impossible yp hu hv h eqn).elim
    · rfl
    · rw [min_eq_right more.le,max_eq_left more.le] at h
      exact (impossible xp hv hu h eqn.symm).elim

#print axioms products
#print axioms separation
end CollatzConjecture.OriginalPowerGapRigidity
