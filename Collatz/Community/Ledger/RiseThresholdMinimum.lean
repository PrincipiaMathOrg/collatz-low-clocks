import Mathlib
import Collatz.Community.Ledger.TwoRiseCertificateCore

/-!
Finite threshold minima, dual to universal rise-table upper bounds.
The quotient arithmetic and cylinder approach are prior project work,
especially ThreeRiseSoundness/TwoRiseCertificateCore/RunCylinderCoverage.
This module organizes the bound by the rise threshold, independently of N.
-/
namespace CollatzConjecture.RiseThresholdMinimum

def invThree (k : ℕ) : ZMod (2^k) :=
  ↑((ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right k))⁻¹)

theorem invThree_mul (k : ℕ) : invThree k * 3 = 1 := by
  unfold invThree
  simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
    (Units.inv_mul (ZMod.unitOfCoprime 3
      ((by decide : Nat.Coprime 3 2).pow_right k)))

def precision (T a e : ℕ) : ℕ := e + max 1 (T-a)

def coefficient (T a e : ℕ) : ℕ :=
  let k := precision T a e
  ((1-(2 : ZMod (2^k))^e)*(invThree k)^a).val

def candidates (T : ℕ) : List ℕ :=
  (List.range' 1 (T-1)).flatMap fun a =>
    (List.range' 1 (2*(T-1))).map fun e => 2^a*coefficient T a e

/-- Minimum SHIFTED source. The corresponding ordinary source is one less. -/
def minimumTwo (T : ℕ) : ℕ :=
  (candidates T).foldr min (2^(T-1))

theorem fold_min_le_seed (xs : List ℕ) (c : ℕ) : xs.foldr min c ≤ c := by
  induction xs with
  | nil => simp
  | cons a xs ih => exact (Nat.min_le_right _ _).trans ih

theorem fold_min_le_member (xs : List ℕ) (c u : ℕ) (hu : u ∈ xs) :
    xs.foldr min c ≤ u := by
  induction xs with
  | nil => simp at hu
  | cons a xs ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (ih hu)

theorem minimum_le_seed (T : ℕ) : minimumTwo T ≤ 2^(T-1) :=
  fold_min_le_seed _ _

theorem minimum_le_candidate {T a e : ℕ}
    (ha : 1 ≤ a) (hau : a ≤ T-1)
    (he : 1 ≤ e) (heu : e ≤ 2*(T-1)) :
    minimumTwo T ≤ 2^a*coefficient T a e := by
  apply fold_min_le_member
  apply List.mem_flatMap.mpr
  refine ⟨a, ?_, ?_⟩
  · simp only [List.mem_range'_1]; omega
  · apply List.mem_map.mpr
    refine ⟨e, ?_, rfl⟩
    simp only [List.mem_range'_1]; omega

/-- Two compatible actual runs force one exact inverse-three residue. -/
theorem threshold_residue {T a e b t y : ℕ}
    (_he : 1 ≤ e) (hb : 1 ≤ b) (hscore : T ≤ a+b)
    (hfirst : 3^a*t=2^e*y+1) (hsecond : 2^b ∣ y+1) :
    t % 2^(precision T a e) = coefficient T a e := by
  let h := max 1 (T-a)
  let k := e+h
  have hh : h ≤ b := by dsimp [h]; omega
  obtain ⟨v,hv⟩ := dvd_trans (pow_dvd_pow 2 hh) hsecond
  have hid : 3^a*t+2^e=2^k*v+1 := by
    dsimp [k]
    rw [pow_add]
    calc
      _=2^e*(y+1)+1 := by nlinarith [hfirst]
      _=2^e*(2^h*v)+1 := by rw [hv]
      _=_ := by ring
  let R := ZMod (2^k)
  have hz : (2 : R)^k=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^k))
  have hc := congrArg (fun n : ℕ => (n : R)) hid
  push_cast at hc
  rw [hz,zero_mul,zero_add] at hc
  have hp : (invThree k)^a*(3 : R)^a=1 := by
    rw [←mul_pow,invThree_mul,one_pow]
  have ht : (t : R)=(1-(2 : R)^e)*(invThree k)^a := by
    calc
      (t : R)=((invThree k)^a*(3 : R)^a)*(t : R) := by rw [hp,one_mul]
      _=(invThree k)^a*((3 : R)^a*(t : R)) := by ring
      _=(invThree k)^a*(1-(2 : R)^e) := by rw [eq_sub_of_add_eq hc]
      _=_ := by ring
  have hv := congrArg ZMod.val ht
  change t % 2^k = ((1-(2 : R)^e)*(invThree k)^a).val
  have hval : (t : R).val=t % 2^k := ZMod.val_natCast (2^k) t
  exact hval.symm.trans hv

/-- Every positive integral two-run source crossing T is at least the
finite minimum. No table, growth, or convergence hypothesis is used. -/
theorem minimum_le_source {T a e b t z y : ℕ}
    (hT : 2 ≤ T) (ha : 1 ≤ a) (he : 1 ≤ e) (hb : 1 ≤ b)
    (ht : 0<t) (hy : 0<y) (hz : z=2^a*t)
    (hfirst : 3^a*t=2^e*y+1) (hsecond : 2^b ∣ y+1)
    (hscore : T ≤ a+b) : minimumTwo T ≤ z := by
  by_cases hlarge : 2^(T-1) ≤ z
  · exact (minimum_le_seed T).trans hlarge
  have hsmall : z<2^(T-1) := by omega
  have hapos : 0<(2 : ℕ)^a := by positivity
  have hpa : 2^a ≤ z := by rw [hz]; nlinarith
  have hau : a ≤ T-1 := by
    by_contra! hn
    have hp : (2 : ℕ)^(T-1)<2^a := by gcongr; omega
    omega
  have htmax : t ≤ 2^((T-1)-a) := by
    have hp : (2 : ℕ)^(T-1)=2^a*2^((T-1)-a) := by
      rw [←pow_add]; congr 1; omega
    have hzle : 2^a*t ≤ 2^a*2^((T-1)-a) := by omega
    exact Nat.le_of_mul_le_mul_left hzle hapos
  have hscaled : 3^a*t ≤ (3 : ℕ)^(T-1) := by
    calc
      _ ≤ 3^a*2^((T-1)-a) := Nat.mul_le_mul_left _ htmax
      _ ≤ 3^a*3^((T-1)-a) := by gcongr; norm_num
      _ = _ := by rw [←pow_add]; congr 1; omega
  have hnum : (3 : ℕ)^(T-1)<2^(2*(T-1)) := by
    calc
      _ < (4 : ℕ)^(T-1) := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  have hpe : (2 : ℕ)^e<2^(2*(T-1)) := by
    have : 2^e ≤ 2^e*y := by nlinarith [show 0<(2 : ℕ)^e by positivity]
    omega
  have heu : e ≤ 2*(T-1) := by
    by_contra! hn
    have hp : (2 : ℕ)^(2*(T-1)) ≤ 2^e := by gcongr
    omega
  have hr := threshold_residue he hb hscore hfirst hsecond
  have hcoeff : coefficient T a e ≤ t := hr ▸ Nat.mod_le t _
  calc
    minimumTwo T ≤ 2^a*coefficient T a e := minimum_le_candidate ha hau he heu
    _ ≤ 2^a*t := Nat.mul_le_mul_left _ hcoeff
    _ = z := hz.symm

theorem row_of_minimum {N T a e b t z y : ℕ}
    (hT : 2 ≤ T) (ha : 1 ≤ a) (he : 1 ≤ e) (hb : 1 ≤ b)
    (ht : 0<t) (hy : 0<y) (hz : z=2^a*t)
    (hfirst : 3^a*t=2^e*y+1) (hsecond : 2^b ∣ y+1)
    (hsource : z ≤ 2^N) (hminimum : 2^N < minimumTwo T) : a+b<T := by
  by_contra! hscore
  exact Nat.not_lt_of_le ((minimum_le_source hT ha he hb ht hy hz hfirst hsecond hscore).trans hsource) hminimum

/-- Parameter residue for a general odd-affine source family. -/
def residueIndex (A c k : ℕ) : ℕ :=
  ((-(c : ZMod (2^k)))*(invThree k)^A).val

theorem parameter_residue {A c k u : ℕ} (hd : 2^k ∣ c+3^A*u) :
    u % 2^k = residueIndex A c k := by
  let R := ZMod (2^k)
  obtain ⟨v,hv⟩ := hd
  have hz : (2 : R)^k=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^k))
  have hc := congrArg (fun n : ℕ => (n : R)) hv
  push_cast at hc
  rw [hz,zero_mul] at hc
  have hlin : (3 : R)^A*(u : R)=-(c : R) := by linear_combination hc
  have hp : (invThree k)^A*(3 : R)^A=1 := by
    rw [←mul_pow,invThree_mul,one_pow]
  have hu : (u : R)=(-(c : R))*(invThree k)^A := by
    calc
      _=((invThree k)^A*(3 : R)^A)*(u : R) := by rw [hp,one_mul]
      _=(invThree k)^A*((3 : R)^A*(u : R)) := by ring
      _=_ := by rw [hlin]; ring
  have hh := congrArg ZMod.val hu
  change u % 2^k = ((-(c : R))*(invThree k)^A).val
  have hval : (u : R).val=u % 2^k := ZMod.val_natCast (2^k) u
  exact hval.symm.trans hh

theorem residue_rejects_interval {A c k J u : ℕ}
    (hbad : J < residueIndex A c k) (hu : u ≤ J) :
    ¬ 2^k ∣ c+3^A*u := by
  intro hd
  have hh := parameter_residue hd
  have hle : residueIndex A c k ≤ u := hh ▸ Nat.mod_le u _
  omega

/-- All longer falls are excluded once a low residue prefix misses J. -/
theorem residue_rejects_long_fall {A p k J u e y : ℕ}
    (hbad : J < residueIndex A p k) (hu : u ≤ J) (he : k+1 ≤ e)
    (hfall : p+3^A*u=2^(e-1)*y) : False := by
  apply residue_rejects_interval hbad hu
  rw [hfall]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : k ≤ e-1)) y

/-- The last fall and the remaining rise threshold require just ONE
congruence, rather than materializing the intermediate source class. -/
theorem fused_terminal_residue {A p u e b y : ℕ}
    (he : 1 ≤ e) (hfall : p+3^A*u=2^(e-1)*y)
    (hnext : 2^b ∣ y+1) :
    u % 2^(e+b-1) = residueIndex A (p+2^(e-1)) (e+b-1) := by
  apply parameter_residue
  obtain ⟨v,hv⟩ := hnext
  refine ⟨v, ?_⟩
  calc
    p+2^(e-1)+3^A*u=(p+3^A*u)+2^(e-1) := by ring
    _=2^(e-1)*(y+1) := by rw [hfall]; ring
    _=2^(e-1)*(2^b*v) := by rw [hv]
    _=2^((e-1)+b)*v := by rw [pow_add]; ring
    _=2^(e+b-1)*v := by congr 2; omega

theorem fused_terminal_reject {A p J u e b y : ℕ}
    (he : 1 ≤ e) (hu : u ≤ J)
    (hbad : J < residueIndex A (p+2^(e-1)) (e+b-1))
    (hfall : p+3^A*u=2^(e-1)*y) (hnext : 2^b ∣ y+1) : False := by
  have hr := fused_terminal_residue he hfall hnext
  have hh : residueIndex A (p+2^(e-1)) (e+b-1) ≤ u := hr ▸ Nat.mod_le u _
  omega

/-- A valid minimum for the tail removes an entire range of fall sizes. -/
theorem tail_minimum_bounds_fall {e L y P Pmax : ℕ}
    (hL : L ≤ y) (hfall : P=2^e*y) (hP : P ≤ Pmax) :
    2^e*L ≤ Pmax := by
  calc
    _ ≤ 2^e*y := Nat.mul_le_mul_left _ hL
    _ = P := hfall.symm
    _ ≤ Pmax := hP

theorem parameter_decomposition {m u r : ℕ} (hr : u%m=r) :
    u=r+m*(u/m) := by
  have hh := Nat.mod_add_div u m
  omega

/-- The original source remains in the SAME arithmetic progression
when the next rise and fall classes are selected. -/
theorem affine_source_step (s ell a e alpha beta v : ℕ) :
    s+2^ell*(alpha+2^a*(beta+2^e*v)) =
      (s+2^ell*alpha+2^(ell+a)*beta)+2^(ell+a+e)*v := by
  simp only [pow_add]
  ring

/-- Exact run transfer on an arbitrary compatible source progression.
The two displayed small-parameter equations are the quotient checks
for the selected rise and fall. No height-only relaxation occurs. -/
theorem affine_quotient_step {A a e q c alpha beta y0 : ℕ}
    (hs : q+1+2*3^A*alpha=2^a*c)
    (ht : 3^a*c+2*3^(A+a)*beta=2^e*y0+1) (v : ℕ) :
    ∃ t,
      (q+2*3^A*(alpha+2^a*(beta+2^e*v)))+1=2^a*t ∧
      3^a*t=2^e*(y0+2*3^(A+a)*v)+1 := by
  refine ⟨c+2*3^A*(beta+2^e*v), ?_, ?_⟩
  · calc
      _=(q+1+2*3^A*alpha)+2^a*(2*3^A*(beta+2^e*v)) := by ring
      _=2^a*c+2^a*(2*3^A*(beta+2^e*v)) := by rw [hs]
      _=_ := by ring
  · have ht' : 3^a*c+2*(3^A*3^a)*beta=2^e*y0+1 := by
      simpa only [pow_add] using ht
    simp only [pow_add]
    linear_combination ht'

end CollatzConjecture.RiseThresholdMinimum

#print axioms CollatzConjecture.RiseThresholdMinimum.minimum_le_source
#print axioms CollatzConjecture.RiseThresholdMinimum.row_of_minimum
#print axioms CollatzConjecture.RiseThresholdMinimum.fused_terminal_residue
#print axioms CollatzConjecture.RiseThresholdMinimum.residue_rejects_long_fall
#print axioms CollatzConjecture.RiseThresholdMinimum.affine_quotient_step

namespace CollatzConjecture.RiseThresholdMinimum
open ThreeRiseArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

/-- The threshold minimum applies to the canonical actual-run predicate. -/
theorem actual_pair_minimum {T a e b f x y z : ℕ} (hT : 2 ≤ T)
    (r₁ : Run a e x y) (r₂ : Run b f y z) (hscore : T ≤ a+b) :
    minimumTwo T ≤ x+1 := by
  obtain ⟨t,ht,_,hx,hy⟩ := run_quotient r₁
  obtain ⟨u,_,_,hy₂,_⟩ := run_quotient r₂
  have hypos : 0<y := by obtain ⟨j,hj⟩ := r₁.yodd; omega
  exact minimum_le_source hT r₁.apos r₁.epos r₂.apos ht hypos hx hy ⟨u,hy₂⟩ hscore

/-- Existing canonical checker, specialized to a consequence of the new
threshold-minimum calculation. The checker and its author are imported. -/
theorem two_rise_80_checked : TwoRiseCertificate.checkRow 80 84=true := by
  decide +kernel

theorem actual_two_rise_80 {a e b f x y z : ℕ}
    (r₁ : Run a e x y) (r₂ : Run b f y z) (hx : x+1 ≤ 2^80) :
    a+b ≤ 84 :=
  TwoRiseCertificate.sound (by norm_num) two_rise_80_checked r₁ r₂ hx

/-- This illustrates sharpness of the two-rise consequence; it is a
positive integral path, not a claimed nontrivial cycle. -/
theorem two_rise_84_witness :
    ∃ x y z : ℕ, x+1 ≤ 2^80 ∧ Run 56 1 x y ∧ Run 28 2 y z := by
  refine ⟨3603960565806965719039,
    13087615932931718634366889361407,
    278840468663647500670964849384630093, by decide, ?_, ?_⟩
  · exact ⟨by decide,by decide,by decide,⟨50015,by decide,by decide⟩⟩
  · exact ⟨by decide,by decide,by decide,⟨48755168664946103969093,by decide,by decide⟩⟩

#print axioms actual_pair_minimum
#print axioms actual_two_rise_80
#print axioms two_rise_84_witness
end CollatzConjecture.RiseThresholdMinimum
