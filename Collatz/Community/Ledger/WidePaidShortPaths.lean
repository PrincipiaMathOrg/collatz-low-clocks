import Mathlib
import Collatz.Ledger.ShortcutOddCountMoment

/-! Pull a short physical suffix back to the positive reference center at its exact ternary depth. -/
namespace CollatzConjecture.WidePaidShortPaths
open Finset Function

/-- A path to a shifted center with just the prescribed number of odds pulls back exactly. -/
theorem lift_from_center {s x C R u : ℕ} (cp : 0 < C)
    (odds : shortcutOddCount s x = R) (hit : shortcutStep^[s] x = C+3^R*u) :
    ∃ z, 0 < z ∧ shortcutStep^[s] z = C ∧ x = z+2^s*u ∧
      shortcutOddCount s z = R ∧ (C+3^R*u)*z ≤ C*x := by
  have slope : shortcutSlope s x = 3^R := (shortcutSlope_eq_three_pow ..).trans (congrArg (fun b : ℕ => 3^b) odds)
  have room : shortcutSlope s x * u ≤ shortcutStep^[s] x := by rw [slope,hit]; omega
  obtain ⟨ss,hh⟩ := shortcutIterate_sub_pow_block s x u room
  let z := x-2^s*u
  have source : 2^s*u ≤ x := Nat.le_of_not_gt fun small => (Nat.not_lt_of_ge room) ((shortcutIterate_lt_slope_mul_iff s x u).mpr small)
  have xeq : x = z+2^s*u := (Nat.sub_add_cancel source).symm
  have hz : shortcutStep^[s] z = C := by simpa only [z,hit,slope,Nat.add_sub_cancel] using hh
  have zp : 0 < z := by
    by_contra! h
    have eqz : z = 0 := by omega
    have zero : ∀ i, shortcutStep^[i] 0 = 0 := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply',ih]; decide
    rw [eqz,zero] at hz
    omega
  have zs : shortcutSlope s z = 3^R := ss.trans slope
  have count : shortcutOddCount s z = R := Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ)) ((shortcutSlope_eq_three_pow s z).symm.trans zs)
  have bound := shortcutSlope_mul_le_shortcutIterate s z
  rw [hz,zs] at bound
  refine ⟨z,zp,hz,xeq,count,?_⟩
  calc
    (C+3^R*u)*z = C*z+(3^R*z)*u := by ring
    _ ≤ C*z+(2^s*C)*u := Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _
    _ = C*x := by rw [xeq]; ring

private theorem take_suffix (R n y : ℕ) (enough : R ≤ shortcutOddCount n y) :
    ∃ e s, e+s = n ∧ shortcutOddCount s (shortcutStep^[e] y) = R := by
  induction n generalizing y
  case zero => exact ⟨0,0,rfl,(show R = 0 by simpa [shortcutOddCount] using enough).symm⟩
  case succ n ih =>
    by_cases he : shortcutOddCount (n+1) y = R
    · exact ⟨0,n+1,Nat.zero_add _,he⟩
    · have dec : R ≤ shortcutOddCount n (shortcutStep y) := by
        rw [shortcutOddCount] at he enough
        split_ifs at he enough <;> omega
      obtain ⟨e,s,ns,h⟩ := ih _ dec
      exact ⟨e+1,s,by omega,by rw [iterate_succ_apply]; exact h⟩

/-- An affordable start below the center ratio forces a suffix with exactly R odd inputs. -/
theorem split_at_center {n y C R u : ℕ} (cp : 0 < C)
    (cheap : C*y < C+3^R*u) (hit : shortcutStep^[n] y = C+3^R*u) :
    ∃ e s z, e+s = n ∧ 0 < z ∧ shortcutStep^[s] z = C ∧
      shortcutStep^[e] y = z+2^s*u ∧ shortcutOddCount s z = R ∧
      (C+3^R*u)*z ≤ C*shortcutStep^[e] y := by
  have many : R < shortcutOddCount n y := by
    by_contra! small
    let b := shortcutOddCount n y
    have split : 3^R*u = 3^b*(3^(R-b)*u) := by rw [←Nat.mul_assoc, ←pow_add, Nat.add_sub_of_le small]
    rw [split] at hit cheap
    obtain ⟨z,zp,_,_,_,cmp⟩ := lift_from_center cp (show shortcutOddCount n y = b from rfl) hit
    exact (Nat.not_lt_of_ge ((Nat.le_mul_of_pos_right _ zp).trans cmp)) cheap
  obtain ⟨e,s,es,count⟩ := take_suffix R n y many.le
  have last : shortcutStep^[s] (shortcutStep^[e] y) = C+3^R*u := by rw [←iterate_add_apply, Nat.add_comm s e,es,hit]
  obtain ⟨z,zp,arrive,shift,reference,ratio⟩ := lift_from_center cp count last
  exact ⟨e,s,z,es,zp,arrive,shift,reference,ratio⟩

/-- The terminal residue of an actual prefix depends only on the dyadic input residue. -/
theorem prefix_residue (e y : ℕ) : let r := y % 2^e
    shortcutStep^[e] y ≡ shortcutStep^[e] r [MOD 3^shortcutOddCount e r] := by
  intro r
  have h := shortcutIterate_add_pow e r (y/2^e)
  rw [show r + 2^e*(y/2^e) = y from Nat.mod_add_div .., shortcutSlope_eq_three_pow] at h
  rw [h]; simp [Nat.ModEq]

/-- The original wallet and a positive reference lift force the physical prefix to grow. -/
theorem prefix_growth {B y z e : ℕ} (yp : 0 < y) (paid : 196609*y ≤ B)
    (large : 3^e ≤ y) (lifted : B*z ≤ 6*shortcutStep^[e] y) :
    10000*z*2^e ≤ 3^shortcutOddCount e (y%2^e) := by
  rw [shortcutOddCount_mod_pow]
  let b := shortcutOddCount e y
  let x := shortcutStep^[e] y
  have high := (shortcutIterate_add_one_bounds e y).2
  rw [shortcutSlope_eq_three_pow] at high
  change 2^e*(x+1) ≤ 3^b*y+3^e at high
  have cap := large.trans (Nat.le_mul_of_pos_left y (by positivity : 0 < 3^b))
  have correction : 2^e*x ≤ 2*(3^b*y) := calc
    2^e*x ≤ 2^e*(x+1) := Nat.mul_le_mul_left _ (Nat.le_succ x)
    _ ≤ 3^b*y+3^e := high
    _ ≤ 3^b*y+3^b*y := Nat.add_le_add_left cap _
    _ = 2*(3^b*y) := (two_mul _).symm
  have price : 120000*y ≤ B := (Nat.mul_le_mul_right _ (by decide : 120000 ≤ 196609)).trans paid
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 12*y)
  calc
    10000*z*2^e*(12*y) = (120000*y*z)*2^e := by ring
    _ ≤ (B*z)*2^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right z price)
    _ ≤ (6*x)*2^e := Nat.mul_le_mul_right _ lifted
    _ = 6*(2^e*x) := by ring
    _ ≤ 6*(2*(3^b*y)) := Nat.mul_le_mul_left 6 correction
    _ = 3^b*(12*y) := by ring

/-- Once the center and odd count are fixed, a positive reference start has only one length. -/
private theorem no_second {s t z C R : ℕ} (cp : 0 < C) (lt : s < t)
    (first : shortcutStep^[s] z = C) (second : shortcutStep^[t] z = C)
    (os : shortcutOddCount s z = R) (ot : shortcutOddCount t z = R) : False := by
  have times : s+(t-s) = t := by omega
  have prod := shortcutSlope_add s (t-s) z
  rw [times,first,shortcutSlope_eq_three_pow t,shortcutSlope_eq_three_pow s,os,ot] at prod
  have unit : shortcutSlope (t-s) C = 1 := by
    apply Nat.le_antisymm _ (shortcutSlope_pos ..)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^R)
    rw [←prod,Nat.mul_one]
  have returned : shortcutStep^[t-s] C = C := by rw [←first,←iterate_add_apply,Nat.add_comm (t-s) s,times,second,first]
  have fixed := shortcutIterate_div_slope (t-s) C
  rw [unit,returned,Nat.div_one] at fixed
  have big : 1 < (2:ℕ)^(t-s) := Nat.one_lt_pow (by omega) (by decide)
  exact (Nat.div_lt_self cp big).ne' fixed

/-- The reference suffix length for counting one class per reference start. -/
noncomputable def suffixLength (C R z : ℕ) : ℕ := by
  classical
  exact if h : ∃ s, shortcutStep^[s] z = C ∧ shortcutOddCount s z = R then Nat.find h else 0

theorem suffixLength_eq {s z C R : ℕ} (cp : 0 < C)
    (hit : shortcutStep^[s] z = C) (odds : shortcutOddCount s z = R) :
    suffixLength C R z = s := by
  classical
  have exists_s : ∃ i, shortcutStep^[i] z = C ∧ shortcutOddCount i z = R := ⟨s,hit,odds⟩
  unfold suffixLength
  rw [dif_pos exists_s]
  have spec := Nat.find_spec exists_s
  apply Nat.le_antisymm (Nat.find_min' exists_s ⟨hit,odds⟩)
  exact Nat.le_of_not_gt fun lt => no_second cp lt spec.1 hit spec.2 odds

/-- A target above the short-clock threshold forces the source size used in the prefix bound. -/
theorem source_size {y j : ℕ} (big : 2^(3*j) ≤ shortcutStep^[j] y) : 3^j ≤ y := by
  have step (x : ℕ) : shortcutStep x ≤ 2*x := by unfold shortcutStep; split <;> omega
  have iter (n : ℕ) : shortcutStep^[n] y ≤ 2^n*y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',pow_succ]
      exact (step _).trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))
  have power : 2^j*3^j ≤ 2^(3*j) := by rw [←mul_pow,pow_mul]; exact Nat.pow_le_pow_left (by decide) j
  exact Nat.le_of_mul_le_mul_left (power.trans (big.trans (iter j))) (by positivity)

/-- Index one actual short path by a positive reference start, prefix length and dyadic residue. -/
theorem short_key {B C R w y n F : ℕ} (cp : 0 < C) (cmax : C ≤ 97)
    (yp : 0 < y) (paid : 196609*y ≤ B) (cheap : C*y < C+3^R*w)
    (scale : C*B ≤ 6*(C+3^R*w)) (large : 3^n ≤ y) (clock : n ≤ F)
    (hit : shortcutStep^[n] y = C+3^R*w) :
    ∃ z e r, 0 < z ∧ z ≤ 97*2^F ∧ e ≤ F ∧ r < 2^e ∧
      10000*z*2^e ≤ 3^shortcutOddCount e r ∧
      z+2^(suffixLength C R z)*w ≡ shortcutStep^[e] r [MOD 3^shortcutOddCount e r] := by
  obtain ⟨e,s,z,es,zp,arrive,shift,odds,ratio⟩ := split_at_center cp cheap hit
  have length := suffixLength_eq cp arrive odds
  have ref_bound := shortcutSlope_mul_le_shortcutIterate s z
  rw [arrive] at ref_bound
  have zcap : z ≤ 97*2^F := calc
    z ≤ shortcutSlope s z*z := Nat.le_mul_of_pos_left _ (shortcutSlope_pos ..)
    _ ≤ 2^s*C := ref_bound
    _ ≤ 2^F*97 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) cmax
    _ = 97*2^F := Nat.mul_comm ..
  have lifted : B*z ≤ 6*shortcutStep^[e] y := by
    apply Nat.le_of_mul_le_mul_left _ cp
    calc
      C*(B*z) = (C*B)*z := (Nat.mul_assoc ..).symm
      _ ≤ (6*(C+3^R*w))*z := Nat.mul_le_mul_right _ scale
      _ = 6*((C+3^R*w)*z) := Nat.mul_assoc ..
      _ ≤ 6*(C*shortcutStep^[e] y) := Nat.mul_le_mul_left _ ratio
      _ = C*(6*shortcutStep^[e] y) := by ring
  have growth := prefix_growth yp paid ((Nat.pow_le_pow_right (by decide : 0 < 3) (show e ≤ n by omega)).trans large) lifted
  refine ⟨z,e,y%2^e,zp,zcap,by omega,Nat.mod_lt _ (by positivity),growth,?_⟩
  rw [length,←shift]; exact prefix_residue e y

#print axioms lift_from_center
#print axioms split_at_center
#print axioms prefix_residue
#print axioms prefix_growth
#print axioms suffixLength_eq
#print axioms source_size
#print axioms short_key

end CollatzConjecture.WidePaidShortPaths
