import Collatz.Community.Ledger.OneFamilyUniformBlockReturn
import Collatz.Ledger.TriplingRevisedRank

/-! Dependency-bound paid-return applications. This file excludes the unfinished M9-tail proof. -/

/-! Arithmetic at the actual one-family outside price 1769481.
This file has no Collatz API replacements and assumes only the two exact
natural-number coordinate identities supplied by the ordinary-block proof.
Source only until a separate local/native compilation receipt says otherwise.
-/
namespace CollatzConjecture.OneFamilyUniformBlockBudget

private theorem three_pow_le_sixteen_pow (n : ℕ) :
    (3:ℕ)^n ≤ 16^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,pow_succ]
    omega

/-- An all-r coefficient margin, proved by exponent comparison rather than
testing finitely many loop counts. -/
theorem coefficient_margin (r : ℕ) (hr : 6 ≤ r) :
    143327961*3^r+445269730319 ≤ 32768*16^r := by
  let n := r-6
  have rr : r=6+n := by dsimp [n]; omega
  have hp := three_pow_le_sixteen_pow n
  have pos : 0 < (3:ℕ)^n := pow_pos (by decide) n
  rw [rr,pow_add,pow_add]
  norm_num
  nlinarith

/-- Full one-family payment on every loop count and every positive cofactor.
Both B and c are in the retained 214 class in the application. -/
theorem retained_price {r m B c : ℕ} (hm : 0 < m)
    (hB : 13*B=512*16^r*m+2)
    (hc : 832*c=81*3^r*m+139) : c < B := by
  have hp := three_pow_le_sixteen_pow r
  have pos : 0 < (3:ℕ)^r := pow_pos (by decide) r
  have coefficient : 81*3^r+32687 ≤ 32768*16^r := by nlinarith
  have scaled := Nat.mul_le_mul_right m coefficient
  rw [Nat.add_mul] at scaled
  have margin : 32687≤32687*m := by omega
  have hb : 832*B=32768*16^r*m+128 := by nlinarith [hB]
  nlinarith [hc]

/-- For r at least six the unchanged external parent pays even the full
outside price of c, so membership of c in the sparse set is unnecessary. -/
theorem outside_price {r m B c : ℕ} (hr : 6 ≤ r) (hm : 0 < m)
    (hB : 13*B=512*16^r*m+2)
    (hc : 832*c=81*3^r*m+139) : 1769481*c < B := by
  have coefficient := coefficient_margin r hr
  have scaled := Nat.mul_le_mul_right m coefficient
  rw [Nat.add_mul] at scaled
  have margin : 445269730319≤445269730319*m := by omega
  have hb : 832*B=32768*16^r*m+128 := by nlinarith [hB]
  have price : 832*(1769481*c)=143327961*3^r*m+245957859 := by
    nlinarith [hc]
  nlinarith

/-- Exact signed margin, with no natural subtraction hidden in the formula. -/
theorem scaled_margin_identity {r m B c : ℕ}
    (hB : 13*B=512*16^r*m+2)
    (hc : 832*c=81*3^r*m+139) :
    832*((B:ℤ)-1769481*(c:ℤ)) =
      (32768*(16:ℤ)^r-143327961*(3:ℤ)^r)*(m:ℤ)-245957731 := by
  have hb : 13*(B:ℤ)=512*(16:ℤ)^r*(m:ℤ)+2 := by exact_mod_cast hB
  have price : 832*(c:ℤ)=81*(3:ℤ)^r*(m:ℤ)+139 := by exact_mod_cast hc
  nlinarith

/-- The second exit has a smaller full-outside-price threshold. -/
theorem second_coefficient_margin (r : ℕ) (hr : 4 ≤ r) :
    (729*1769481)*3^r+32952869903 ≤ 2097152*16^r := by
  let n := r-4
  have rr : r=4+n := by dsimp [n]; omega
  have hp := three_pow_le_sixteen_pow n
  have pos : 0 < (3:ℕ)^n := pow_pos (by decide) n
  rw [rr,pow_add,pow_add]
  norm_num
  nlinarith

/-- Every positive cofactor of the second exit is funded at the retained
214 price, at every loop count. -/
theorem second_retained_price {r m B c : ℕ}
    (hB : 13*B=512*16^r*m+2)
    (hc : 53248*c=729*3^r*m+6295) : c < B := by
  have hp := three_pow_le_sixteen_pow r
  have coefficient : 729*3^r ≤ 2097152*16^r :=
    (Nat.mul_le_mul_left 729 hp).trans
      (Nat.mul_le_mul_right (16^r) (by decide : 729≤2097152))
  have scaled := Nat.mul_le_mul_right m coefficient
  have hb : 53248*B=2097152*16^r*m+8192 := by nlinarith [hB]
  nlinarith [hc]

/-- The second exit is paid even outside the sparse set for all r at least
four. There is no replacement parent or cofactor-size assumption. -/
theorem second_outside_price {r m B c : ℕ} (hr : 4 ≤ r) (hm : 0 < m)
    (hB : 13*B=512*16^r*m+2)
    (hc : 53248*c=729*3^r*m+6295) : 1769481*c < B := by
  have coefficient := second_coefficient_margin r hr
  have scaled := Nat.mul_le_mul_right m coefficient
  rw [Nat.add_mul] at scaled
  have margin : 32952869903 ≤ 32952869903*m := by omega
  have hb : 53248*B=2097152*16^r*m+8192 := by nlinarith [hB]
  have price : 53248*(1769481*c)=(729*1769481)*3^r*m+6295*1769481 := by
    nlinarith [hc]
  nlinarith

#print axioms coefficient_margin
#print axioms retained_price
#print axioms outside_price
#print axioms scaled_margin_identity
#print axioms second_coefficient_margin
#print axioms second_retained_price
#print axioms second_outside_price
end CollatzConjecture.OneFamilyUniformBlockBudget


/-! A second fixed exit from the arbitrary-length ordinary block.
The only purchased comparison remains strictly smaller and in profile214.
-/
namespace CollatzConjecture.OneFamilyUniformSecondReturn

open Function OneFamilyUniformBlockReturn
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem iterate_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (n r : ℕ) :
    P n ↔ P (shortcutStep^[r] n) := by
  induction r generalizing n with
  | zero => exact Iff.rfl
  | succ r ih =>
    simpa only [Function.iterate_succ_apply] using (hp n).trans (ih (shortcutStep n))

private theorem affine_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {r a b s : ℕ}
    (base : shortcutStep^[r] a=b) (slope : shortcutSlope r a=s) (t : ℕ) :
    P (a+2^r*t) ↔ P (b+s*t) := by
  have h := iterate_label hp (a+2^r*t) r
  rw [shortcutIterate_add_pow,base,slope] at h
  exact h

private theorem lower_data :
    shortcutStep^[12] 189826=3754 ∧ shortcutSlope 12 189826=81 := by decide +kernel
private theorem upper_data :
    shortcutStep^[12] 5125300=33785 ∧ shortcutSlope 12 5125300=27 := by decide +kernel

/-- Fixed exits HOHOHOHHOHHH and HHOHHOHOHHHH following arbitrarily
many common OHHH blocks identify two physical214 comparisons. -/
theorem return_iff {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m s k : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=274193+851968*s) :
    Comparison P (10+144*k) ↔ Comparison P (3754+11664*s) := by
  let z := 189826+589824*s
  let c := 3754+11664*s
  have final : 13*z=1+3^r*(9*m) := by
    rw [show 3^r*(9*m)=9*(3^r*m) by ring,phase]
    dsimp [z]
    omega
  obtain ⟨lo,up⟩ := endpoint_labels hp r m k z source final
  have lexit := affine_label hp lower_data.1 lower_data.2 (144*s)
  have lshape : 189826+2^12*(144*s)=z := by dsimp [z]; norm_num <;> omega
  have cshape : 3754+81*(144*s)=c := by dsimp [c]; omega
  rw [lshape,cshape] at lexit
  have uexit := affine_label hp upper_data.1 upper_data.2 (3888*s)
  have ushape : 5125300+2^12*(3888*s)=27*z-2 := by
    dsimp [z]
    norm_num <;> omega
  have ucshape : 33785+27*(3888*s)=9*c-1 := by dsimp [c]; omega
  rw [ushape,ucshape] at uexit
  have l := lo.trans lexit
  have u := up.trans uexit
  change (P (10+144*k) ↔ P (9*(10+144*k)-1)) ↔ (P c ↔ P (9*c-1))
  constructor
  · intro h
    exact l.symm.trans (h.trans u)
  · intro h
    exact l.trans (h.trans u.symm)

theorem smaller (r m s k : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=274193+851968*s) :
    3754+11664*s < 10+144*k := by
  have src : 117*k+8=32*(16^r*m) := by
    rw [power_coordinate,Nat.mul_assoc] at source
    exact source
  have parent : 53248*(10+144*k)=2097152*(16^r*m)+8192 := by omega
  have target : 53248*(3754+11664*s)=729*(3^r*m)+6295 := by omega
  have powers : 3^r≤16^r := by gcongr <;> norm_num
  have ordered := Nat.mul_le_mul_right m powers
  omega

/-- Original same-family Below at B buys only the smaller target c. -/
theorem comparison_of_below {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m s k : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=274193+851968*s)
    (below : ProfileBelow P (10+144*k)) : Comparison P (10+144*k) := by
  apply (return_iff hp r m s k source phase).mpr
  exact below (3754+11664*s) (by omega) (by omega)
    (smaller r m s k source phase)

#print axioms return_iff
#print axioms smaller
#print axioms comparison_of_below
end CollatzConjecture.OneFamilyUniformSecondReturn


/-! Exact binding to the one-family rank in the current paper.
This is the literal stated price function, not a newly designed rank.
It imports the actual canonical Below definition, with no replacement API.
Source only until a separate dependency-bound compilation receipt passes.
-/
namespace CollatzConjecture.OneFamilyUniformBlockAtRank

open OneFamilyUniformBlockReturn

/-- The paper's full-profile rank: retained 214 parents have their numeric
price; every other parent has the outside price 1769481 times its value. -/
def oneFamilyRank (n : ℕ) : ℕ :=
  if n%144=10 then n else 1769481*n

theorem rank_on_target {n : ℕ} (phase : n%144=10) : oneFamilyRank n=n := by
  simp only [oneFamilyRank,if_pos phase]

/-- The actual original Below supplies every strictly smaller 214 parent,
for any weight which agrees with numeric size on that class. -/
theorem profileBelow_of_below {W : ℕ → ℕ} {P : ℕ → Prop} {B : ℕ}
    (parent : B%144=10)
    (on_target : ∀ n : ℕ, n%144=10 → W n=n)
    (below : TriplingAgreementBelowWith W P B) : ProfileBelow P B := by
  intro c positive phase earlier
  apply below c positive (by omega)
  rw [on_target c phase,on_target B parent]
  exact earlier

/-- The uniform all-block-count comparison at any retained-class weight. -/
theorem comparison_at_weight {W : ℕ → ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (on_target : ∀ n : ℕ, n%144=10 → W n=n)
    (r m s k : ℕ) (positive : 0 < m)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=101+13312*s)
    (below : TriplingAgreementBelowWith W P (10+144*k)) :
    Comparison P (10+144*k) :=
  comparison_of_below hp r m s k positive source phase
    (profileBelow_of_below (by omega) on_target below)

/-- The actual full one-family-rank input discharges the uniform family at
its unchanged original parent; no interval or foreign comparison is used. -/
theorem comparison_at_oneFamilyRank {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (r m s k : ℕ) (positive : 0 < m)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=101+13312*s)
    (below : TriplingAgreementBelowWith oneFamilyRank P (10+144*k)) :
    Comparison P (10+144*k) :=
  comparison_at_weight hp (fun _ h => rank_on_target h)
    r m s k positive source phase below

#print axioms profileBelow_of_below
#print axioms comparison_at_weight
#print axioms comparison_at_oneFamilyRank

end CollatzConjecture.OneFamilyUniformBlockAtRank
