import Collatz.Community.Ledger.OriginalSignedWallIterationTariff

/-! # Exact joint tariff for the two kinds of original-pair descent

For the tariff 1769481 the two contraction factors give one integer
boundary: n steps with factor 2^38/3^24 and m with factor 2^30/3^19
afford a full-price endpoint exactly when 13n+38m is at least 6901.
The thirteen boundary residues leave enough room for the affine constants.
-/
namespace CollatzConjecture.OriginalSignedWallMixedPrice

open OriginalSignedWallIteration (A Q centered)
abbrev E : ℕ := 2^30
abbrev L : ℕ := 3^19
private abbrev tariff : ℕ := 1769481
private abbrev guard : ℕ := 1768500
private def f : ℚ := (Q:ℚ)/A
private def g : ℚ := (L:ℚ)/E

private theorem to_rate (n m : ℕ) : f^n*g^m=((Q^n*L^m:ℕ):ℚ)/((A^n*E^m:ℕ):ℚ) := by
  simp only [f,g,Nat.cast_mul,Nat.cast_pow,div_pow,div_mul_div_comm]

private theorem rate_le {n m c : ℕ} : f^n*g^m≤(c:ℚ) ↔ Q^n*L^m≤c*(A^n*E^m) := by
  rw [to_rate,div_le_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

private theorem le_rate {n m c : ℕ} : (c:ℚ)≤f^n*g^m ↔ c*(A^n*E^m)≤Q^n*L^m := by
  rw [to_rate,le_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

private theorem one_f : 1≤f := by norm_num [f,A,Q]
private theorem one_g : 1≤g := by norm_num [g,E,L]
private theorem exchange : g^13≤f^38 := by
  change (1162261467/1073741824 : ℚ)^13≤(282429536481/274877906944 : ℚ)^38
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

private def lastEarly (r : ℕ) := (6900-38*r)/13
private def firstLate (r : ℕ) := (6900-38*(169+r))/13+1

set_option maxRecDepth 12000 in
private theorem early_table (r : Fin 13) :
    Q^(lastEarly r)*L^r.val≤guard*(A^(lastEarly r)*E^r.val) := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem late_table (r : Fin 13) :
    tariff*(A^(firstLate r)*E^(169+r.val))≤Q^(firstLate r)*L^(169+r.val) := by
  fin_cases r <;> decide +kernel

private theorem swap_blocks (n r v : ℕ) : f^n*g^(13*v+r)≤f^(n+38*v)*g^r := by
  rw [pow_add g,pow_add f,pow_mul,pow_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans one_g) 13) exchange v)
    (pow_nonneg (zero_le_one.trans one_f) n)) (pow_nonneg (zero_le_one.trans one_g) r)

/-- On the expensive side the two exact rational rates stay below a
strictly smaller integer than the full tariff. -/
theorem expensive_rate {n m : ℕ} (small : 13*n+38*m<6901) :
    Q^n*L^m≤1768500*(A^n*E^m) := by
  let v:=m/13
  let r:=m%13
  have rem : r<13 := Nat.mod_lt _ (by decide)
  have form : m=13*v+r := by dsimp only [r,v];omega
  have hi : n+38*v≤lastEarly r := by unfold lastEarly;omega
  apply rate_le.mp
  calc f^n*g^m = f^n*g^(13*v+r) := by rw [←form]
       _ ≤ f^(n+38*v)*g^r := swap_blocks ..
       _ ≤ f^(lastEarly r)*g^r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_f hi)
           (pow_nonneg (zero_le_one.trans one_g) r)
       _ ≤ (guard:ℚ) := rate_le.mpr (early_table ⟨r,rem⟩)

theorem affordable_rate {n m : ℕ} (large : 6901≤13*n+38*m) :
    1769481*(A^n*E^m)≤Q^n*L^m := by
  apply le_rate.mp
  by_cases many : 182 ≤ m
  · have start : (tariff:ℚ)≤f^0*g^182 := le_rate.mpr (by decide +kernel)
    rw [pow_zero,one_mul] at start
    exact start.trans ((pow_le_pow_right₀ one_g many).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans one_g) _) (one_le_pow₀ one_f)))
  let v:=m/13
  let r:=m%13
  have rem : r<13 := Nat.mod_lt _ (by decide)
  have form : m=13*v+r := by dsimp only [v,r];omega
  let w:=13-v
  let j:=n-38*w
  have nv : n=j+38*w := by dsimp only [j,w];omega
  have mv : 169+r=13*w+m := by dsimp only [w];omega
  have above : firstLate r≤j := by unfold firstLate;omega
  calc (tariff:ℚ) ≤ f^(firstLate r)*g^(169+r) := le_rate.mpr (late_table ⟨r,rem⟩)
       _ ≤ f^j*g^(169+r) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_f above)
         (pow_nonneg (zero_le_one.trans one_g) _)
       _ ≤ f^n*g^m := by rw [mv,nv];exact swap_blocks j m w

/-- The affine comparison and a lower bound on the positive endpoint rule
out borderline exceptions to the integer cutoff. -/
theorem threshold {n m X Y : ℕ} (lower : 328092159≤Y)
    (geom : (Q^n*L^m)*Y<(A^n*E^m)*X)
    (affine : (A^n*E^m)*centered X≤(Q^n*L^m)*centered Y) :
    (1769481*Y<X ↔ 6901≤13*n+38*m) := by
  constructor
  · intro fits
    by_contra! early
    have scaled : (A^n*E^m)*centered X≤(A^n*E^m)*(1768500*centered Y) := calc
      _≤(Q^n*L^m)*centered Y := affine
      _≤(1768500*(A^n*E^m))*centered Y := Nat.mul_le_mul_right _ (expensive_rate early)
      _=_ := by ring
    have bound:=Nat.le_of_mul_le_mul_left scaled (by positivity)
    unfold centered at bound
    omega
  · intro large
    apply Nat.lt_of_mul_lt_mul_left (a:=A^n*E^m)
    calc (A^n*E^m)*(1769481*Y)=(1769481*(A^n*E^m))*Y := by ring
         _≤(Q^n*L^m)*Y := Nat.mul_le_mul_right _ (affordable_rate large)
         _<_ := geom

#print axioms threshold
end CollatzConjecture.OriginalSignedWallMixedPrice
