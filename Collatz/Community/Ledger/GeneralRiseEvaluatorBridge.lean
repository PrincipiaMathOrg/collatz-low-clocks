import Collatz.Community.Ledger.RiseThresholdMinimum

/-!
General arbitrary-length rise evaluator and complete initial-source/actual-cycle
bridge. GPT-6.1-Sol. This combines the checked own general modules without
changing their bodies; own imports are replaced by this single canonical
parent. Original RiseThresholdMinimum, Alick/Marshall Run/cylinder, physical
actual-cycle, height, MITM, cache and Mathlib authors retain full credit.
No Growth, F71 or finite-row truth is assumed by the universal core.
Evaluated numerical instances are required. Explicit finite exceptions
remain excluded explicitly by clients. No unconditional170/global claim.
-/


-- Combined unchanged own module: GeneralRisePartition
/-!
Source-compatible affine partition for the general rise evaluator.
Reuses the author's accepted RiseThresholdMinimum arithmetic, original
Run/cylinder methods and Mathlib. All those authors retain full credit.
This module supplies the missing exact residue/decomposition interface;
it assumes no numerical rise row. GPT-6.1-Sol.
-/
namespace CollatzConjecture.GeneralRisePartition
open ThreeRiseArithmetic RiseThresholdMinimum
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

inductive Path : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Path 0 x 0
  | cons {r a e x y score : ℕ} (step : Run a e x y)
      (tail : Path r y score) : Path (r+1) x (a+score)

def family (A q u : ℕ) : ℕ := q+2*3^A*u

def exactResidue (A p k : ℕ) : ℕ :=
  (((2 : ZMod (2^k))^(k-1)-(p : ZMod (2^k)))*(invThree k)^A).val

theorem two_pred {k : ℕ} (hk : 1≤k) : 2*(2 : ℕ)^(k-1)=2^k := by
  calc
    _=2^(k-1+1) := by rw [pow_succ];ring
    _=2^k := by congr 1;omega

theorem half_eq {k p t : ℕ} (hk : 1≤k) (h : 2*p=2^k*t) :
    p=2^(k-1)*t := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2 : ℕ))
  rw [h,←two_pred hk]
  ring

theorem family_half {A q u : ℕ} (hq : q%2=1) :
    family A q u+1=2*((q+1)/2+3^A*u) := by
  have hh : q+1=2*((q+1)/2) := by omega
  dsimp [family]
  nlinarith

/-- Exact valuation k is one residue class modulo2^k in the SAME parameter. -/
theorem exact_residue {A p k u t : ℕ} (hk : 1≤k) (ht : t%2=1)
    (h : p+3^A*u=2^(k-1)*t) : u%2^k=exactResidue A p k := by
  obtain ⟨v,hv⟩ : ∃v,t=2*v+1 := ⟨t/2,by omega⟩
  have hh : p+3^A*u=2^k*v+2^(k-1) := by
    rw [h,hv,←two_pred hk]
    ring
  let R := ZMod (2^k)
  have hz : (2 : R)^k=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^k)
  have hc := congrArg (fun n : ℕ => (n : R)) hh
  push_cast at hc
  rw [hz,zero_mul,zero_add] at hc
  have hp : (invThree k)^A*(3 : R)^A=1 := by
    rw [←mul_pow,invThree_mul,one_pow]
  have hlin : (3 : R)^A*(u : R)=(2 : R)^(k-1)-(p : R) := by linear_combination hc
  have hu : (u : R)=((2 : R)^(k-1)-(p : R))*(invThree k)^A := by
    calc
      _=((invThree k)^A*(3 : R)^A)*(u : R) := by rw [hp,one_mul]
      _=(invThree k)^A*((3 : R)^A*(u : R)) := by ring
      _=(invThree k)^A*((2 : R)^(k-1)-(p : R)) := by rw [hlin]
      _=_ := by ring
  have hh := congrArg ZMod.val hu
  have hval : (u : R).val=u%2^k := ZMod.val_natCast (2^k) u
  exact hval.symm.trans hh

/-- Bound on the new quotient retains both endpoints of the inclusive interval. -/
theorem quotient_bound {u J k alpha : ℕ} (hu : u≤J) (hr : u%2^k=alpha) :
    u=alpha+2^k*(u/2^k) ∧ alpha≤J ∧ u/2^k≤(J-alpha)/2^k := by
  have hd : u=alpha+2^k*(u/2^k) := parameter_decomposition hr
  refine ⟨hd,by omega,?_⟩
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
  have hm : 2^k*(u/2^k)≤J-alpha := by omega
  simpa only [Nat.mul_comm] using hm

/-- The actual first rise selects exactly its own parameter class. -/
theorem run_rise_residue {A q u a e y : ℕ} (hq : q%2=1)
    (hr : Run a e (family A q u) y) :
    u%2^a=exactResidue A ((q+1)/2) a := by
  obtain ⟨t,_,hto,hx,_⟩ := run_quotient hr
  have heq : 2*((q+1)/2+3^A*u)=2^a*t := (family_half hq).symm.trans hx
  exact exact_residue hr.apos hto (half_eq hr.apos heq)

/-- All larger first rises are excluded by one low-residue rejection. -/
theorem run_rise_lt {A q u a e y b J : ℕ} (hq : q%2=1)
    (hr : Run a e (family A q u) y) (hu : u≤J) (hb : 1≤b)
    (hmiss : J<residueIndex A ((q+1)/2) (b-1)) : a<b := by
  by_contra! hab
  obtain ⟨t,_,_,hx,_⟩ := run_quotient hr
  have heq : (q+1)/2+3^A*u=2^(a-1)*t :=
    half_eq hr.apos ((family_half hq).symm.trans hx)
  apply residue_rejects_interval hmiss hu
  rw [heq]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : b-1≤a-1)) t

/-- Exact odd-affine peak after selecting the first rise class. -/
theorem peak_transfer {A q u a e y alpha c P v : ℕ}
    (hr : Run a e (family A q u) y) (hu : u=alpha+2^a*v)
    (hc : q+1+2*3^A*alpha=2^a*c) (hP : 3^a*c=P+1) :
    P+2*3^(A+a)*v=2^e*y := by
  obtain ⟨t,_,_,hx,hy⟩ := run_quotient hr
  have ht : t=c+2*3^A*v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
    rw [←hx,hu]
    dsimp [family]
    nlinarith [hc]
  rw [ht] at hy
  rw [pow_add]
  nlinarith [hy,hP]

theorem fall_bound {A P v J e y : ℕ} (hv : v≤J) (hy : 0<y)
    (hpeak : P+2*3^A*v=2^e*y) : e≤Nat.log 2 (P+2*3^A*J) := by
  apply Nat.le_log_of_pow_le (by decide : 1<(2 : ℕ))
  calc
    _≤2^e*y := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^e) (by omega : 1≤y)
    _=P+2*3^A*v := hpeak.symm
    _≤P+2*3^A*J := Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _

theorem run_fall_residue {A P v e y : ℕ} (hP : P%2=0) (he : 1≤e)
    (hy : Odd y) (hpeak : P+2*3^A*v=2^e*y) :
    v%2^e=exactResidue A (P/2) e := by
  have hh : P=2*(P/2) := by omega
  have hb : 2*(P/2+3^A*v)=2^e*y := by nlinarith [hpeak]
  have hyo : y%2=1 := by obtain ⟨j,hj⟩:=hy;omega
  exact exact_residue he hyo (half_eq he hb)

/-- The next endpoint retains the SAME quotient parameter. -/
theorem next_family {A P v e y beta q' w : ℕ}
    (hpeak : P+2*3^A*v=2^e*y) (hv : v=beta+2^e*w)
    (hq : P+2*3^A*beta=2^e*q') : y=family A q' w := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e)
  dsimp [family]
  rw [←hpeak,hv]
  nlinarith [hq]

#print axioms exact_residue
#print axioms quotient_bound
#print axioms run_rise_lt
#print axioms peak_transfer
#print axioms run_fall_residue
#print axioms next_family
end CollatzConjecture.GeneralRisePartition


-- Combined unchanged own module: GeneralRiseEvaluator
/-!
A recursive arbitrary-rise evaluator with proved shared-parameter coverage.
Original threshold/minimum/cylinder/Run authors retain all credits. This
uses the actual accepted RiseThresholdMinimum API. The evaluator has no
row-specific theorem premise; numerical instances must still be checked.
-/
namespace CollatzConjecture.GeneralRiseEvaluator
open ThreeRiseArithmetic RiseThresholdMinimum GeneralRisePartition
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

structure RiseData where
  alpha : ℕ
  cofactor : ℕ
  peak : ℕ
  capacity : ℕ

def riseData (A q J a : ℕ) : RiseData :=
  let alpha := exactResidue A ((q+1)/2) a
  let c := (q+1+2*3^A*alpha)/2^a
  ⟨alpha,c,3^a*c-1,(J-alpha)/2^a⟩

structure FallData where
  beta : ℕ
  base : ℕ
  capacity : ℕ

def fallData (A P J e : ℕ) : FallData :=
  let beta := exactResidue A (P/2) e
  ⟨beta,(P+2*3^A*beta)/2^e,(J-beta)/2^e⟩

/-- Both interval endpoints are retained; all recursive calls preserve the
same source parameter by exact quotient decomposition. -/
def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,T,_,_,_ => decide (0<T)
  | r+1,T,A,q,J =>
    decide (q%2=1 ∧ 0<q ∧ r+1<T) &&
    decide (J<residueIndex A ((q+1)/2) (T-r-1)) &&
    (if r=0 then true else (List.range' 1 (T-r-1)).all (fun a =>
      let d := riseData A q J a
      if J<d.alpha then true else
        decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
          3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
        (List.range' 1 (Nat.log 2 (d.peak+2*3^(A+a)*d.capacity))).all (fun e =>
          let f := fallData (A+a) d.peak d.capacity e
          if d.capacity<f.beta then true else
            decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
            check r (T-a) (A+a) f.base f.capacity)))

/-- Full soundness, uniform in r, threshold, affine class and interval. -/
theorem check_sound (r : ℕ) : ∀ T A q J : ℕ,check r T A q J=true →
    ∀ u score : ℕ,u≤J → Path r (family A q u) score → score<T := by
  induction r with
  | zero =>
    intro T A q J hc u score hu hp
    cases hp
    exact of_decide_eq_true hc
  | succ r ih =>
    intro T A q J hc u score hu hp
    have hparts : (q%2=1 ∧ 0<q ∧ r+1<T) ∧
        J<residueIndex A ((q+1)/2) (T-r-1) ∧
        (if r=0 then true else (List.range' 1 (T-r-1)).all (fun a =>
          let d := riseData A q J a
          if J<d.alpha then true else
            decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
              3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
            (List.range' 1 (Nat.log 2 (d.peak+2*3^(A+a)*d.capacity))).all (fun e =>
              let f := fallData (A+a) d.peak d.capacity e
              if d.capacity<f.beta then true else
                decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
                check r (T-a) (A+a) f.base f.capacity)))=true := by
      simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    cases hp with
    | @cons _ a e _ y tailScore hr ht =>
      have ha := run_rise_lt hparts.1.1 hr hu
        (by omega : 1≤T-r) (by simpa only [Nat.sub_sub] using hparts.2.1)
      by_cases hz : r=0
      · subst r
        cases ht
        simpa only [Nat.sub_zero,Nat.add_zero] using ha
      have hall := hparts.2.2
      rw [ite_eq_right hz] at hall
      have hamem : a∈List.range' 1 (T-r-1) := by
        simp only [List.mem_range'_1]
        have := hr.apos
        omega
      have hcase := (List.all_eq_true.mp hall) a hamem
      let d := riseData A q J a
      have hres : u%2^a=d.alpha := run_rise_residue hparts.1.1 hr
      obtain ⟨hdec,haj,hvj⟩ := quotient_bound hu hres
      change (if J<d.alpha then true else _)=true at hcase
      rw [ite_eq_right (Nat.not_lt_of_ge haj)] at hcase
      have hcase' : (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
          3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) ∧
          (List.range' 1 (Nat.log 2 (d.peak+2*3^(A+a)*d.capacity))).all (fun e =>
            let f := fallData (A+a) d.peak d.capacity e
            if d.capacity<f.beta then true else
              decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
              check r (T-a) (A+a) f.base f.capacity)=true := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using hcase
      let v := u/2^a
      have hv : v≤d.capacity := hvj
      have hpeak := peak_transfer hr hdec hcase'.1.1 hcase'.1.2.1
      have hypos : 0<y := by obtain ⟨k,hk⟩:=hr.yodd;omega
      have he := fall_bound hv hypos hpeak
      have hemem : e∈List.range' 1 (Nat.log 2 (d.peak+2*3^(A+a)*d.capacity)) := by
        simp only [List.mem_range'_1]
        have := hr.epos
        omega
      have hfall := (List.all_eq_true.mp hcase'.2) e hemem
      let f := fallData (A+a) d.peak d.capacity e
      have hfres : v%2^e=f.beta := run_fall_residue hcase'.1.2.2 hr.epos hr.yodd hpeak
      obtain ⟨hvdec,hbj,hwj⟩ := quotient_bound hv hfres
      change (if d.capacity<f.beta then true else _)=true at hfall
      rw [ite_eq_right (Nat.not_lt_of_ge hbj)] at hfall
      have hfall' : d.peak+2*3^(A+a)*f.beta=2^e*f.base ∧
          check r (T-a) (A+a) f.base f.capacity=true := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using hfall
      have hnext := next_family hpeak hvdec hfall'.1
      have hnextPath : Path r (family (A+a) f.base (v/2^e)) tailScore := by
        simpa only [hnext] using ht
      have htail := ih (T-a) (A+a) f.base f.capacity hfall'.2 (v/2^e) tailScore hwj hnextPath
      omega

#print axioms check_sound
end CollatzConjecture.GeneralRiseEvaluator


-- Combined unchanged own module: GeneralRiseRows
/-! Initial-source and all-r Run-array clients of the general evaluator.
Original Run/threshold/cylinder/Mathlib authors retain their credits. -/
namespace CollatzConjecture.GeneralRiseRows
open ThreeRiseArithmetic GeneralRisePartition GeneralRiseEvaluator
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- A universal row check; no caller supplies a numerical row theorem. -/
def rowCheck (r N B : ℕ) : Bool :=
  decide (0<N) && check r (B+1) 0 1 (2^(N-1)-1)

theorem path_source_odd {r x score : ℕ} (hr : 0<r) (hp : Path r x score) : x%2=1 := by
  cases hp with
  | nil => omega
  | cons hstep _ =>
    obtain ⟨t,_,_,hx,_⟩ := run_quotient hstep
    have hd : 2∣x+1 := by
      rw [hx]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by have:=hstep.apos;omega : 1≤_)) t
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega

/-- Every positive odd source at the inclusive2^N shifted cutoff is in
one initial family, with the inclusive upper parameter checked exactly. -/
theorem initial_family {N x : ℕ} (hN : 0<N) (hxodd : x%2=1) (hx : x+1≤2^N) :
    x=family 0 1 (x/2) ∧ x/2≤2^(N-1)-1 := by
  have hp : 2*(2 : ℕ)^(N-1)=2^N := two_pred hN
  constructor
  · simp only [family,pow_zero,mul_one]
    omega
  · have hx' : x=1+2*(x/2) := by omega
    rw [hx'] at hx
    omega

theorem row_sound {r N B x score : ℕ} (hc : rowCheck r N B=true)
    (hp : Path r x score) (hx : x+1≤2^N) : score≤B := by
  have hs : 0<N ∧ check r (B+1) 0 1 (2^(N-1)-1)=true := by
    simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
  by_cases hz : r=0
  · subst r
    cases hp
    omega
  · have hodd := path_source_odd (by omega : 0<r) hp
    obtain ⟨he,hu⟩ := initial_family hs.1 hodd hx
    have hpath : Path r (family 0 1 (x/2)) score := by exact he ▸ hp
    exact Nat.le_of_lt_succ (check_sound r (B+1) 0 1 (2^(N-1)-1) hs.2 (x/2) score hu hpath)

def riseSum (a : ℕ → ℕ) (r : ℕ) : ℕ := ∑ i∈Finset.range r,a i

theorem path_of_runs (r : ℕ) : ∀ a e x : ℕ → ℕ,
    (∀ i<r,Run (a i) (e i) (x i) (x (i+1))) → Path r (x 0) (riseSum a r) := by
  induction r with
  | zero => intro a e x h;simpa [riseSum] using Path.nil (x 0)
  | succ r ih =>
    intro a e x h
    have ht := ih (fun i=>a (i+1)) (fun i=>e (i+1)) (fun i=>x (i+1))
      (fun i hi=>h (i+1) (by omega))
    have hp := Path.cons (h 0 (by omega)) ht
    have hs : riseSum a (r+1)=a 0+riseSum (fun i=>a (i+1)) r := by
      simp only [riseSum,Finset.sum_range_succ',Nat.add_comm]
    simpa only [hs] using hp

/-- Generic array-of-Runs bridge for every row and window length. -/
theorem universal {r N B : ℕ} (hc : rowCheck r N B=true)
    (a e x : ℕ → ℕ) (hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)))
    (hx : x 0+1≤2^N) : riseSum a r≤B :=
  row_sound hc (path_of_runs r a e x hr) hx

#print axioms initial_family
#print axioms row_sound
#print axioms path_of_runs
#print axioms universal
end CollatzConjecture.GeneralRiseRows


-- Combined unchanged own module: GeneralRisePruning
/-! Validated pruning of whole fall ranges, reusing the accepted author's
residue_rejects_long_fall. The candidate cut may be heuristic; the checked
residue guard makes its mathematical use exact. All prior authors credited. -/
namespace CollatzConjecture.GeneralRisePruning
open ThreeRiseArithmetic RiseThresholdMinimum GeneralRisePartition
set_option autoImplicit false
set_option maxHeartbeats 3000000

def fallCap (A P J : ℕ) : ℕ :=
  let E := Nat.log 2 (P+2*3^A*J)
  let K := min E (Nat.log 2 (J+1)+8)
  if J<residueIndex A (P/2) K then K else E

theorem peak_half {A P v e y : ℕ} (hP : P%2=0) (he : 1≤e)
    (hpeak : P+2*3^A*v=2^e*y) :
    P/2+3^A*v=2^(e-1)*y := by
  have hh : P=2*(P/2) := by omega
  apply half_eq he
  nlinarith [hpeak]

/-- A validated missed low residue excludes ALL longer falls. -/
theorem fallCap_sound {A P v J e y : ℕ} (hv : v≤J) (hy : 0<y)
    (hP : P%2=0) (he : 1≤e) (hpeak : P+2*3^A*v=2^e*y) :
    e≤fallCap A P J := by
  dsimp only [fallCap]
  split_ifs with hmiss
  · by_contra! hlarge
    exact residue_rejects_long_fall hmiss hv (by omega) (peak_half hP he hpeak)
  · exact fall_bound hv hy hpeak

#print axioms fallCap_sound
end CollatzConjecture.GeneralRisePruning


-- Combined unchanged own module: GeneralRiseFastEvaluator
/-! Proved whole-fall pruning and fused final-pair evaluation. The fused
arithmetic is the accepted original author's theorem, reused unchanged.
This is an arbitrary-r evaluator, not an assumed numerical table. -/
namespace CollatzConjecture.GeneralRiseFastEvaluator
open ThreeRiseArithmetic RiseThresholdMinimum GeneralRisePartition
open GeneralRisePruning GeneralRiseEvaluator
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def descend (next : ℕ → ℕ → ℕ → ℕ → Bool) (r T A a : ℕ) (d : RiseData) (e : ℕ) : Bool :=
  if r=1 then
    decide (d.capacity<residueIndex (A+a) (d.peak/2+2^(e-1)) (e+(T-a)-1))
  else
    let f := fallData (A+a) d.peak d.capacity e
    if d.capacity<f.beta then true else
      decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
      next (T-a) (A+a) f.base f.capacity

def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,T,_,_,_ => decide (0<T)
  | r+1,T,A,q,J =>
    decide (q%2=1 ∧ 0<q ∧ r+1<T) &&
    decide (J<residueIndex A ((q+1)/2) (T-r-1)) &&
    (if r=0 then true else
      (List.range' 1 (T-r-1)).all (fun a =>
        let d := riseData A q J a
        if J<d.alpha then true else
          decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
            3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
          (List.range' 1 (fallCap (A+a) d.peak d.capacity)).all
            (descend (fun T A q J =>check r T A q J) r T A a d)))

theorem check_sound (r : ℕ) : ∀ T A q J : ℕ,check r T A q J=true →
    ∀ u score : ℕ,u≤J → Path r (family A q u) score → score<T := by
  induction r with
  | zero =>
    intro T A q J hc u score hu hp
    cases hp
    exact of_decide_eq_true hc
  | succ r ih =>
    intro T A q J hc u score hu hp
    have hparts : (q%2=1 ∧ 0<q ∧ r+1<T) ∧
        J<residueIndex A ((q+1)/2) (T-r-1) ∧
        (if r=0 then true else
          (List.range' 1 (T-r-1)).all (fun a =>
            let d := riseData A q J a
            if J<d.alpha then true else
              decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
                3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
              (List.range' 1 (fallCap (A+a) d.peak d.capacity)).all
                (descend (fun T A q J =>check r T A q J) r T A a d)))=true := by
      simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    cases hp with
    | @cons _ a e _ y tailScore hr ht =>
      have ha := run_rise_lt hparts.1.1 hr hu
        (by omega : 1≤T-r) (by simpa only [Nat.sub_sub] using hparts.2.1)
      by_cases hz : r=0
      · subst r
        cases ht
        simpa only [Nat.sub_zero,Nat.add_zero] using ha
      have hall := hparts.2.2
      rw [ite_eq_right hz] at hall
      have hamem : a∈List.range' 1 (T-r-1) := by
        simp only [List.mem_range'_1]
        have := hr.apos
        omega
      have hcase := (List.all_eq_true.mp hall) a hamem
      let d := riseData A q J a
      have hres : u%2^a=d.alpha := run_rise_residue hparts.1.1 hr
      obtain ⟨hdec,haj,hvj⟩ := quotient_bound hu hres
      change (if J<d.alpha then true else _)=true at hcase
      rw [ite_eq_right (Nat.not_lt_of_ge haj)] at hcase
      have hcase' : (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
          3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) ∧
          (List.range' 1 (fallCap (A+a) d.peak d.capacity)).all
            (descend (fun T A q J =>check r T A q J) r T A a d)=true := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using hcase
      let v := u/2^a
      have hv : v≤d.capacity := hvj
      have hpeak := peak_transfer hr hdec hcase'.1.1 hcase'.1.2.1
      have hypos : 0<y := by obtain ⟨k,hk⟩:=hr.yodd;omega
      have he := fallCap_sound hv hypos hcase'.1.2.2 hr.epos hpeak
      have hemem : e∈List.range' 1 (fallCap (A+a) d.peak d.capacity) := by
        simp only [List.mem_range'_1]
        have := hr.epos
        omega
      have hfall := (List.all_eq_true.mp hcase'.2) e hemem
      by_cases htwo : r=1
      · subst r
        have hmiss : d.capacity<residueIndex (A+a) (d.peak/2+2^(e-1)) (e+(T-a)-1) := by
          simpa [descend] using hfall
        by_contra! hbad
        cases ht with
        | @cons _ b f _ z lastScore lastStep lastTail =>
          cases lastTail
          obtain ⟨t,hyq,_⟩ := lastStep.quotient
          have hd : 2^(T-a)∣y+1 := by
            rw [hyq]
            exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : T-a≤b)) t
          exact fused_terminal_reject hr.epos hv hmiss
            (peak_half hcase'.1.2.2 hr.epos hpeak) hd
      · let f := fallData (A+a) d.peak d.capacity e
        have hfres : v%2^e=f.beta := run_fall_residue hcase'.1.2.2 hr.epos hr.yodd hpeak
        obtain ⟨hvdec,hbj,hwj⟩ := quotient_bound hv hfres
        have hfall' : d.peak+2*3^(A+a)*f.beta=2^e*f.base ∧
            check r (T-a) (A+a) f.base f.capacity=true := by
          change (if r=1 then _ else (if d.capacity<f.beta then true else
            decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
              check r (T-a) (A+a) f.base f.capacity))=true at hfall
          rw [ite_eq_right htwo,ite_eq_right (Nat.not_lt_of_ge hbj)] at hfall
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using hfall
        have hnext := next_family hpeak hvdec hfall'.1
        have hnextPath : Path r (family (A+a) f.base (v/2^e)) tailScore := by
          simpa only [hnext] using ht
        have htail := ih (T-a) (A+a) f.base f.capacity hfall'.2 (v/2^e) tailScore hwj hnextPath
        omega

#print axioms check_sound
end CollatzConjecture.GeneralRiseFastEvaluator


-- Combined unchanged own module: GeneralRiseFastRows
/-! Uniform fast-evaluator row and actual-cycle adapters. Original Run,
threshold, physical and Mathlib proof authors retain all credit. -/
namespace CollatzConjecture.GeneralRiseFastRows
open ThreeRiseArithmetic GeneralRisePartition GeneralRiseRows
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def rowCheck (r N B : ℕ) : Bool :=
  decide (0<N) && GeneralRiseFastEvaluator.check r (B+1) 0 1 (2^(N-1)-1)

theorem row_sound {r N B x score : ℕ} (hc : rowCheck r N B=true)
    (hp : Path r x score) (hx : x+1≤2^N) : score≤B := by
  have hs : 0<N ∧ GeneralRiseFastEvaluator.check r (B+1) 0 1 (2^(N-1)-1)=true := by
    simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
  by_cases hz : r=0
  · subst r
    cases hp
    omega
  · have hodd := path_source_odd (by omega : 0<r) hp
    obtain ⟨he,hu⟩ := initial_family hs.1 hodd hx
    have hpath : Path r (family 0 1 (x/2)) score := he ▸ hp
    exact Nat.le_of_lt_succ (GeneralRiseFastEvaluator.check_sound r
      (B+1) 0 1 (2^(N-1)-1) hs.2 (x/2) score hu hpath)

theorem universal {r N B : ℕ} (hc : rowCheck r N B=true)
    (a e x : ℕ → ℕ) (hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)))
    (hx : x 0+1≤2^N) : riseSum a r≤B :=
  row_sound hc (path_of_runs r a e x hr) hx

#print axioms universal
end CollatzConjecture.GeneralRiseFastRows


-- Combined unchanged own module: GeneralRiseActual
/-! Arbitrary-r actual integral-cycle adapter, using the existing canonical
Run and height definitions. Original actual-cycle/height/threshold authors
retain all credit. No F71, Growth or supplied row premise beyond the
explicit Boolean which is discharged in numerical clients. -/
namespace CollatzConjecture.GeneralRiseActual
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
open GeneralRiseRows
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Existing log-height to shifted-source conversion, as in the canonical
TwoRiseCertificate.of_height; reproduced here only as a uniform helper. -/
theorem source_of_height (w : List ℕ) [NeZero (heavy w).card]
    (s : Fin (heavy w).card) (j N : ℕ) (hh : height w s j≤(N:ℝ)) :
    endpoint w (phase w s j)+1≤2^N := by
  have hp : 0<((endpoint w (phase w s j):ℝ)+1) := by positivity
  have hl : Real.logb 2 ((endpoint w (phase w s j):ℝ)+1)≤
      Real.logb 2 ((2:ℝ)^N) := by
    change Real.logb 2 ((endpoint w (phase w s j):ℝ)+1)≤(N:ℝ) at hh
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
    exact hh
  exact_mod_cast (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp (by positivity)).mp hl

/-- One checked evaluator instance supplies EVERY phase of the actual cycle. -/
theorem actual {r N B : ℕ} (hc : GeneralRiseFastRows.rowCheck r N B=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤(N:ℝ)) :
    (∑ i∈range r,rise w s (j+i))≤B := by
  let a := fun i=>rise w s (j+i)
  let e := fun i=>exponent w (phase w s (j+(i+1)))-1
  let x := fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)) := by
    intro i _
    have h:=actual_run w ha hd hi (phase w s (j+i))
    rw [←at_succ w s (j+i)] at h
    simpa only [a,e,x,rise,Nat.add_assoc] using h
  exact GeneralRiseFastRows.universal hc a e x hr (source_of_height w s j N hh)

abbrev Row := ℕ × ℕ × ℕ

def gridCheck (grid : List Row) : Bool :=
  grid.all (fun R=>GeneralRiseFastRows.rowCheck R.1 R.2.1 R.2.2)

/-- A SINGLE generic consumer for an entire table of arbitrary rise lengths. -/
theorem natural_rows {grid : List Row} (hc : gridCheck grid=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) :
    ∀ R∈grid,∀ j,height w s j≤(R.2.1:ℝ) →
      (∑ i∈range R.1,rise w s (j+i))≤R.2.2 := by
  intro R hR j hh
  exact actual ((List.all_eq_true.mp hc) R hR) w ha hd hi s j hh

#print axioms actual
#print axioms natural_rows
end CollatzConjecture.GeneralRiseActual


-- Combined unchanged own module: GeneralRiseTailBounds
/-! Previously PROVED rows become lower source bounds for any violating
tail. This enables compositional reuse across the batch; concrete clients
must discharge SoundCaps using completed row proofs, never open inputs. -/
namespace CollatzConjecture.GeneralRiseTailBounds
open ThreeRiseArithmetic RiseThresholdMinimum GeneralRisePartition GeneralRisePruning
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev Cap := ℕ × ℕ × ℕ

def CapSound (R : Cap) : Prop := ∀ x score : ℕ,
  Path R.1 x score → x+1 ≤ 2^R.2.1 → score ≤ R.2.2

def SoundCaps (caps : List Cap) : Prop := ∀ R∈caps,CapSound R

def lower : List Cap → ℕ → ℕ → ℕ
  | [],r,T => if r=1 then max 1 (2^T-1) else 1
  | R::caps,r,T =>
    if R.1=r ∧ R.2.2<T then max (2^R.2.1) (lower caps r T) else lower caps r T

theorem lower_pos (caps : List Cap) (r T : ℕ) : 0<lower caps r T := by
  induction caps with
  | nil => simp only [lower];split_ifs <;> omega
  | cons R caps ih =>
    simp only [lower]
    split_ifs <;> omega

theorem lower_sound (caps : List Cap) (hs : SoundCaps caps)
    {r T x score : ℕ} (hp : Path r x score) (hy : 0<x) (hscore : T ≤ score) :
    lower caps r T ≤ x := by
  induction caps with
  | nil =>
    simp only [lower]
    split_ifs with hr
    · subst r
      cases hp with
      | @cons _ a e _ y lastScore hstep htail =>
        cases htail
        obtain ⟨t,ht,_,hx,_⟩:=run_quotient hstep
        have hp : (2 : ℕ)^T ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega : T ≤ a)
        have hxt : 2^a*t ≤ x+1 := by omega
        have htone : 2^a ≤ 2^a*t := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^a) (by omega : 1 ≤ t)
        omega
    · omega
  | cons R caps ih =>
    have hrest : SoundCaps caps := fun Q hQ=>hs Q (List.mem_cons_of_mem R hQ)
    have hlow := ih hrest
    simp only [lower]
    split_ifs with hR
    · have hb : 2^R.2.1 ≤ x := by
        by_contra! hsmall
        have hpath : Path R.1 x score := hR.1.symm ▸ hp
        have := hs R (by simp) x score hpath (by omega : x+1 ≤ 2^R.2.1)
        omega
      exact max_le hb hlow
    · exact hlow

def tailFallCap (caps : List Cap) (r T A P J : ℕ) : ℕ :=
  min (fallCap A P J) (Nat.log 2 ((P+2*3^A*J)/lower caps r T))

theorem tailFallCap_sound {caps : List Cap} (hs : SoundCaps caps)
    {r T A P v J e y score : ℕ}
    (hv : v ≤ J) (hy : 0<y) (hP : P%2=0) (he : 1 ≤ e)
    (hpeak : P+2*3^A*v=2^e*y) (hp : Path r y score) (hscore : T ≤ score) :
    e ≤ tailFallCap caps r T A P J := by
  apply le_min (fallCap_sound hv hy hP he hpeak)
  apply Nat.le_log_of_pow_le (by decide : 1<(2 : ℕ))
  apply (Nat.le_div_iff_mul_le (lower_pos caps r T)).mpr
  have hl := lower_sound caps hs hp hy hscore
  have hm := Nat.mul_le_mul_left (2^e) hl
  have hmax := Nat.add_le_add_left (Nat.mul_le_mul_left (2*3^A) hv) P
  nlinarith

#print axioms lower_sound
#print axioms tailFallCap_sound
end CollatzConjecture.GeneralRiseTailBounds


-- Combined unchanged own module: GeneralRisePoint
/-! Direct finite point evaluation agrees with EVERY canonical Run path.
This reuses the original author's peel_eq theorem and does not assume
convergence or a finite-row bound. Original authors retain full credit. -/
namespace CollatzConjecture.GeneralRisePoint
open ThreeRiseArithmetic GeneralRisePartition
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 1000000

def pointStep (x : ℕ) : ℕ × ℕ :=
  let first := peel (Nat.log 2 (x+1)+1) (x+1)
  let peak := 3^first.1*first.2-1
  (first.1,(peel (Nat.log 2 peak+1) peak).2)

theorem pointStep_of_run {a e x y : ℕ} (hr : Run a e x y) : pointStep x=(a,y) := by
  obtain ⟨t,ht,hto,hx,hy⟩:=run_quotient hr
  have haPow : 2^a ≤ x+1 := by
    rw [hx]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^a) (by omega : 1≤t)
  have haf : a≤Nat.log 2 (x+1)+1 := (Nat.le_log_of_pow_le (by decide : 1<(2 : ℕ)) haPow).trans (Nat.le_add_right _ _)
  have hfirst : peel (Nat.log 2 (x+1)+1) (x+1)=(a,t) := by
    calc
      _=peel (Nat.log 2 (x+1)+1) (2^a*t) := congrArg (peel (Nat.log 2 (x+1)+1)) hx
      _=(a,t) := peel_eq haf hto
  have hpeak : 3^a*t-1=2^e*y := by omega
  have hypos : 0<y := by obtain ⟨k,hk⟩:=hr.yodd;omega
  have hyo : y%2=1 := by obtain ⟨k,hk⟩:=hr.yodd;omega
  have hePow : 2^e ≤ 3^a*t-1 := by
    rw [hpeak]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^e) (by omega : 1≤y)
  have hef : e≤Nat.log 2 (3^a*t-1)+1 := (Nat.le_log_of_pow_le (by decide : 1<(2 : ℕ)) hePow).trans (Nat.le_add_right _ _)
  have hsecond : peel (Nat.log 2 (3^a*t-1)+1) (3^a*t-1)=(e,y) := by
    calc
      _=peel (Nat.log 2 (3^a*t-1)+1) (2^e*y) := congrArg (peel (Nat.log 2 (3^a*t-1)+1)) hpeak
      _=(e,y) := peel_eq hef hyo
  simpa only [pointStep,hfirst,Prod.fst,Prod.snd,hsecond]

def pointScore : ℕ → ℕ → ℕ
  | 0,_ => 0
  | r+1,x => let step:=pointStep x;step.1+pointScore r step.2

theorem pointScore_agrees {r x score : ℕ} (hp : Path r x score) : pointScore r x=score := by
  induction hp with
  | nil => rfl
  | cons step tail ih =>
    simpa only [pointScore,pointStep_of_run step,Prod.fst,Prod.snd] using congrArg (fun n=>_+n) ih

def pointBatch (r A q J T : ℕ) : Bool :=
  (List.range (J+1)).all (fun u=>decide (pointScore r (family A q u)<T))

theorem pointBatch_sound {r A q J T u score : ℕ}
    (hc : pointBatch r A q J T=true) (hu : u≤J)
    (hp : Path r (family A q u) score) : score<T := by
  have hm : u∈List.range (J+1) := List.mem_range.mpr (by omega)
  have hv := of_decide_eq_true ((List.all_eq_true.mp hc) u hm)
  simpa only [pointScore_agrees hp] using hv

#print axioms pointStep_of_run
#print axioms pointScore_agrees
end CollatzConjecture.GeneralRisePoint


-- Combined unchanged own module: GeneralRiseTailEvaluator
/-! Proved whole-fall pruning and fused final-pair evaluation. The fused
arithmetic is the accepted original author's theorem, reused unchanged.
This is an arbitrary-r evaluator, not an assumed numerical table. -/
namespace CollatzConjecture.GeneralRiseTailEvaluator
open ThreeRiseArithmetic RiseThresholdMinimum GeneralRisePartition
open GeneralRisePruning GeneralRiseEvaluator GeneralRiseTailBounds GeneralRisePoint
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def descend (next : ℕ → ℕ → ℕ → ℕ → Bool) (r T A a : ℕ) (d : RiseData) (e : ℕ) : Bool :=
  if r=1 then
    decide (d.capacity<residueIndex (A+a) (d.peak/2+2^(e-1)) (e+(T-a)-1))
  else
    let f := fallData (A+a) d.peak d.capacity e
    if d.capacity<f.beta then true else
      decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
      next (T-a) (A+a) f.base f.capacity

def check (caps : List Cap) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,T,_,_,_ => decide (0<T)
  | r+1,T,A,q,J =>
    if J<limit then pointBatch (r+1) A q J T else
    if q+2*3^A*J<lower caps (r+1) T then true else
    decide (q%2=1 ∧ 0<q ∧ r+1<T) &&
    decide (J<residueIndex A ((q+1)/2) (T-r-1)) &&
    (if r=0 then true else
      (List.range' 1 (T-r-1)).all (fun a =>
        let d := riseData A q J a
        if J<d.alpha then true else
          decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
            3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
          (List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity)).all
            (descend (fun T A q J =>check caps limit r T A q J) r T A a d)))

theorem check_sound (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps) (r : ℕ) : ∀ T A q J : ℕ,check caps limit r T A q J=true →
    ∀ u score : ℕ,u≤J → Path r (family A q u) score → score<T := by
  induction r with
  | zero =>
    intro T A q J hc u score hu hp
    cases hp
    exact of_decide_eq_true hc
  | succ r ih =>
    intro T A q J hc u score hu hp
    by_cases hsmall : J<limit
    · have hpoint : pointBatch (r+1) A q J T=true := by
        simpa only [check,ite_eq_left hsmall] using hc
      exact pointBatch_sound hpoint hu hp
    by_cases hlow : q+2*3^A*J<lower caps (r+1) T
    · by_contra! hbad
      have hpos : 0<family A q u := by
        have hodd := GeneralRiseRows.path_source_odd (by omega : 0<r+1) hp
        omega
      have hl := lower_sound caps hs hp hpos hbad
      dsimp only [family] at hl
      have hm := Nat.mul_le_mul_left (2*3^A) hu
      omega
    have hparts : (q%2=1 ∧ 0<q ∧ r+1<T) ∧
        J<residueIndex A ((q+1)/2) (T-r-1) ∧
        (if r=0 then true else
          (List.range' 1 (T-r-1)).all (fun a =>
            let d := riseData A q J a
            if J<d.alpha then true else
              decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
                3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
              (List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity)).all
                (descend (fun T A q J =>check caps limit r T A q J) r T A a d)))=true := by
      simpa only [check,ite_eq_right hsmall,ite_eq_right hlow,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    cases hp with
    | @cons _ a e _ y tailScore hr ht =>
      have ha := run_rise_lt hparts.1.1 hr hu
        (by omega : 1≤T-r) (by simpa only [Nat.sub_sub] using hparts.2.1)
      by_contra! hbad
      by_cases hz : r=0
      · subst r
        cases ht
        omega
      have hall := hparts.2.2
      rw [ite_eq_right hz] at hall
      have hamem : a∈List.range' 1 (T-r-1) := by
        simp only [List.mem_range'_1]
        have := hr.apos
        omega
      have hcase := (List.all_eq_true.mp hall) a hamem
      let d := riseData A q J a
      have hres : u%2^a=d.alpha := run_rise_residue hparts.1.1 hr
      obtain ⟨hdec,haj,hvj⟩ := quotient_bound hu hres
      change (if J<d.alpha then true else _)=true at hcase
      rw [ite_eq_right (Nat.not_lt_of_ge haj)] at hcase
      have hcase' : (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
          3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) ∧
          (List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity)).all
            (descend (fun T A q J =>check caps limit r T A q J) r T A a d)=true := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using hcase
      let v := u/2^a
      have hv : v≤d.capacity := hvj
      have hpeak := peak_transfer hr hdec hcase'.1.1 hcase'.1.2.1
      have hypos : 0<y := by obtain ⟨k,hk⟩:=hr.yodd;omega
      have he := tailFallCap_sound hs hv hypos hcase'.1.2.2 hr.epos hpeak ht
        (by omega : T-a ≤ tailScore)
      have hemem : e∈List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity) := by
        simp only [List.mem_range'_1]
        have := hr.epos
        omega
      have hfall := (List.all_eq_true.mp hcase'.2) e hemem
      by_cases htwo : r=1
      · subst r
        have hmiss : d.capacity<residueIndex (A+a) (d.peak/2+2^(e-1)) (e+(T-a)-1) := by
          simpa [descend] using hfall
        cases ht with
        | @cons _ b f _ z lastScore lastStep lastTail =>
          cases lastTail
          obtain ⟨t,hyq,_⟩ := lastStep.quotient
          have hd : 2^(T-a)∣y+1 := by
            rw [hyq]
            exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : T-a≤b)) t
          exact fused_terminal_reject hr.epos hv hmiss
            (peak_half hcase'.1.2.2 hr.epos hpeak) hd
      · let f := fallData (A+a) d.peak d.capacity e
        have hfres : v%2^e=f.beta := run_fall_residue hcase'.1.2.2 hr.epos hr.yodd hpeak
        obtain ⟨hvdec,hbj,hwj⟩ := quotient_bound hv hfres
        have hfall' : d.peak+2*3^(A+a)*f.beta=2^e*f.base ∧
            check caps limit r (T-a) (A+a) f.base f.capacity=true := by
          change (if r=1 then _ else (if d.capacity<f.beta then true else
            decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
              check caps limit r (T-a) (A+a) f.base f.capacity))=true at hfall
          rw [ite_eq_right htwo,ite_eq_right (Nat.not_lt_of_ge hbj)] at hfall
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using hfall
        have hnext := next_family hpeak hvdec hfall'.1
        have hnextPath : Path r (family (A+a) f.base (v/2^e)) tailScore := by
          simpa only [hnext] using ht
        have htail := ih (T-a) (A+a) f.base f.capacity hfall'.2 (v/2^e) tailScore hwj hnextPath
        omega

#print axioms check_sound
end CollatzConjecture.GeneralRiseTailEvaluator


-- Combined unchanged own module: GeneralRiseTailRows
/-! Uniform tail-pruned evaluator row adapter. Caps have explicit proved soundness. Original Run,
threshold, physical and Mathlib proof authors retain all credit. -/
namespace CollatzConjecture.GeneralRiseTailRows
open ThreeRiseArithmetic GeneralRisePartition GeneralRiseRows GeneralRiseTailBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def rowCheck (caps : List Cap) (limit r N B : ℕ) : Bool :=
  decide (0<N) && GeneralRiseTailEvaluator.check caps limit r (B+1) 0 1 (2^(N-1)-1)

theorem row_sound (caps : List Cap) (limit : ℕ) (hcap : SoundCaps caps)
    {r N B x score : ℕ} (hc : rowCheck caps limit r N B=true)
    (hp : Path r x score) (hx : x+1≤2^N) : score≤B := by
  have hs : 0<N ∧ GeneralRiseTailEvaluator.check caps limit r (B+1) 0 1 (2^(N-1)-1)=true := by
    simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
  by_cases hz : r=0
  · subst r
    cases hp
    omega
  · have hodd := path_source_odd (by omega : 0<r) hp
    obtain ⟨he,hu⟩ := initial_family hs.1 hodd hx
    have hpath : Path r (family 0 1 (x/2)) score := he ▸ hp
    exact Nat.le_of_lt_succ (GeneralRiseTailEvaluator.check_sound caps limit hcap r
      (B+1) 0 1 (2^(N-1)-1) hs.2 (x/2) score hu hpath)

theorem universal (caps : List Cap) (limit : ℕ) (hcap : SoundCaps caps)
    {r N B : ℕ} (hc : rowCheck caps limit r N B=true)
    (a e x : ℕ → ℕ) (hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)))
    (hx : x 0+1≤2^N) : riseSum a r≤B :=
  row_sound caps limit hcap hc (path_of_runs r a e x hr) hx

#print axioms universal
end CollatzConjecture.GeneralRiseTailRows


-- Combined unchanged own module: GeneralRiseTailActual
/-! Arbitrary-r actual integral-cycle adapter, using the existing canonical
Run and height definitions. Original actual-cycle/height/threshold authors
retain all credit. No F71, Growth or supplied row premise beyond the
explicit Boolean which is discharged in numerical clients. -/
namespace CollatzConjecture.GeneralRiseTailActual
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
open GeneralRiseRows GeneralRiseTailBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- One checked evaluator instance supplies EVERY phase of the actual cycle. -/
theorem actual (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {r N B : ℕ} (hc : GeneralRiseTailRows.rowCheck caps limit r N B=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤(N:ℝ)) :
    (∑ i∈range r,rise w s (j+i))≤B := by
  let a := fun i=>rise w s (j+i)
  let e := fun i=>exponent w (phase w s (j+(i+1)))-1
  let x := fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)) := by
    intro i _
    have h:=actual_run w ha hd hi (phase w s (j+i))
    rw [←at_succ w s (j+i)] at h
    simpa only [a,e,x,rise,Nat.add_assoc] using h
  exact GeneralRiseTailRows.universal caps limit hs hc a e x hr (GeneralRiseActual.source_of_height w s j N hh)

abbrev Row := ℕ × ℕ × ℕ

def gridCheck (caps : List Cap) (limit : ℕ) (grid : List Row) : Bool :=
  grid.all (fun R=>GeneralRiseTailRows.rowCheck caps limit R.1 R.2.1 R.2.2)

/-- A SINGLE generic consumer for an entire table of arbitrary rise lengths. -/
theorem natural_rows (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {grid : List Row} (hc : gridCheck caps limit grid=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) :
    ∀ R∈grid,∀ j,height w s j≤(R.2.1:ℝ) →
      (∑ i∈range R.1,rise w s (j+i))≤R.2.2 := by
  intro R hR j hh
  exact actual caps limit hs ((List.all_eq_true.mp hc) R hR) w ha hd hi s j hh

#print axioms actual
#print axioms natural_rows
end CollatzConjecture.GeneralRiseTailActual


-- Combined unchanged own module: GeneralRiseCachedArithmetic
/-! Precision-sharing identities for inverse-three residues. An inverse
computed at a larger binary precision is valid at every lower precision.
Original inverse/cylinder/Run and Mathlib authors retain all credit. -/
namespace CollatzConjecture.GeneralRiseCachedArithmetic
open RiseThresholdMinimum GeneralRisePartition
set_option autoImplicit false
set_option maxHeartbeats 5000000

def inverseValue (A K : ℕ) : ℕ := ((invThree K)^A).val

theorem inverseValue_cast (A K k : ℕ) (hk : k≤K) :
    (inverseValue A K : ZMod (2^k))=(invThree k)^A := by
  letI : NeZero (2^K) := ⟨by positivity⟩
  let f : ZMod (2^K) →+* ZMod (2^k) :=
    ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2^k))
  have hg : (invThree K)^A*(3:ZMod (2^K))^A=1 := by
    rw [←mul_pow,invThree_mul,one_pow]
  have hh := congrArg f hg
  have hval : f ((invThree K)^A)=(inverseValue A K : ZMod (2^k)) := by
    dsimp only [f,inverseValue]
    rw [ZMod.castHom_apply,ZMod.cast_eq_val]
  have hm : (inverseValue A K : ZMod (2^k))*(3:ZMod (2^k))^A=1 := by
    simpa only [map_mul,map_pow,map_ofNat,map_one,hval] using hh
  have hl : (3:ZMod (2^k))^A*(invThree k)^A=1 := by
    rw [←mul_pow,mul_comm (3:ZMod (2^k)),invThree_mul,one_pow]
  calc
    (inverseValue A K : ZMod (2^k))
        = (inverseValue A K : ZMod (2^k))*((3:ZMod (2^k))^A*(invThree k)^A) := by rw [hl,mul_one]
    _ = (invThree k)^A := by rw [←mul_assoc,hm,one_mul]

def negativeRoot (I p k : ℕ) : ℕ :=
  ((-(p:ZMod (2^k)))*(I:ZMod (2^k))).val

def exactRoot (I p k : ℕ) : ℕ :=
  (((2:ZMod (2^k))^(k-1)-p)*(I:ZMod (2^k))).val

theorem negativeRoot_eq (A K p k : ℕ) (hk : k≤K) :
    negativeRoot (inverseValue A K) p k=residueIndex A p k := by
  change ((-(p:ZMod (2^k)))*(inverseValue A K:ZMod (2^k))).val=
    ((-(p:ZMod (2^k)))*(invThree k)^A).val
  rw [inverseValue_cast A K k hk]

theorem exactRoot_eq (A K p k : ℕ) (hk : k≤K) :
    exactRoot (inverseValue A K) p k=exactResidue A p k := by
  simp only [exactRoot,exactResidue,inverseValue_cast A K k hk]

#print axioms inverseValue_cast
#print axioms negativeRoot_eq
#print axioms exactRoot_eq
end CollatzConjecture.GeneralRiseCachedArithmetic


-- Combined unchanged own module: GeneralRiseCachedEvaluator
/-! Proved whole-fall pruning and fused final-pair evaluation. The fused
arithmetic is the accepted original author's theorem, reused unchanged.
This is an arbitrary-r evaluator, not an assumed numerical table. -/
namespace CollatzConjecture.GeneralRiseCachedEvaluator
open ThreeRiseArithmetic RiseThresholdMinimum GeneralRisePartition
open GeneralRisePruning GeneralRiseEvaluator GeneralRiseTailBounds GeneralRisePoint
open GeneralRiseCachedArithmetic GeneralRiseTailEvaluator
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000


/-- Nat materialization as in the prior FourRise85 prefix cache. -/
def forceNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem forceNat_eq (n : ℕ) (f : ℕ → Bool) : forceNat n f=f n := by
  cases n <;> rfl

theorem all_congr_mem {xs : List ℕ} {f g : ℕ → Bool}
    (h : ∀ a∈xs,f a=g a) : xs.all f=xs.all g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons]
    rw [h a (by simp),ih (fun b hb=>h b (by simp [hb]))]

def cachedFallData (I A P J e : ℕ) : FallData :=
  let beta := exactRoot I (P/2) e
  ⟨beta,(P+2*3^A*beta)/2^e,(J-beta)/2^e⟩

theorem cachedFallData_eq (A P J K e : ℕ) (he : e≤K) :
    cachedFallData (inverseValue A K) A P J e=fallData A P J e := by
  simp only [cachedFallData,fallData,exactRoot_eq A K (P/2) e he]

def cachedDescend (I : ℕ) (next : ℕ → ℕ → ℕ → ℕ → Bool)
    (r T A a : ℕ) (d : RiseData) (e : ℕ) : Bool :=
  if r=1 then
    decide (d.capacity<negativeRoot I (d.peak/2+2^(e-1)) (e+(T-a)-1))
  else
    let f := cachedFallData I (A+a) d.peak d.capacity e
    if d.capacity<f.beta then true else
      decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
      next (T-a) (A+a) f.base f.capacity

theorem cachedDescend_eq (next : ℕ → ℕ → ℕ → ℕ → Bool)
    (r T A a K : ℕ) (d : RiseData) (e : ℕ)
    (he : e≤K) (hf : e+(T-a)-1≤K) :
    cachedDescend (inverseValue (A+a) K) next r T A a d e=
      GeneralRiseTailEvaluator.descend next r T A a d e := by
  simp only [cachedDescend,GeneralRiseTailEvaluator.descend,
    negativeRoot_eq (A+a) K _ _ hf,cachedFallData_eq (A+a) d.peak d.capacity K e he]

def cachedFalls (caps : List Cap) (next : ℕ → ℕ → ℕ → ℕ → Bool)
    (r T A a : ℕ) (d : RiseData) : Bool :=
  let E := tailFallCap caps r (T-a) (A+a) d.peak d.capacity
  forceNat (inverseValue (A+a) (E+T)) fun I=>
    (List.range' 1 E).all (cachedDescend I next r T A a d)

theorem cachedFalls_eq (caps : List Cap) (next : ℕ → ℕ → ℕ → ℕ → Bool)
    (r T A a : ℕ) (d : RiseData) :
    cachedFalls caps next r T A a d=
      (List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity)).all
        (GeneralRiseTailEvaluator.descend next r T A a d) := by
  dsimp only [cachedFalls]
  rw [forceNat_eq]
  apply all_congr_mem
  intro e he
  have he' : e≤tailFallCap caps r (T-a) (A+a) d.peak d.capacity := by
    simp only [List.mem_range'_1] at he
    omega
  apply cachedDescend_eq <;> omega

def check (caps : List Cap) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,T,_,_,_ => decide (0<T)
  | r+1,T,A,q,J =>
    if J<limit then pointBatch (r+1) A q J T else
    if q+2*3^A*J<lower caps (r+1) T then true else
    decide (q%2=1 ∧ 0<q ∧ r+1<T) &&
    decide (J<residueIndex A ((q+1)/2) (T-r-1)) &&
    (if r=0 then true else
      (List.range' 1 (T-r-1)).all (fun a =>
        let d := riseData A q J a
        if J<d.alpha then true else
          decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
            3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
          cachedFalls caps (fun T A q J =>check caps limit r T A q J) r T A a d))

theorem check_sound (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps) (r : ℕ) : ∀ T A q J : ℕ,check caps limit r T A q J=true →
    ∀ u score : ℕ,u≤J → Path r (family A q u) score → score<T := by
  induction r with
  | zero =>
    intro T A q J hc u score hu hp
    cases hp
    exact of_decide_eq_true hc
  | succ r ih =>
    intro T A q J hc u score hu hp
    by_cases hsmall : J<limit
    · have hpoint : pointBatch (r+1) A q J T=true := by
        simpa only [check,ite_eq_left hsmall] using hc
      exact pointBatch_sound hpoint hu hp
    by_cases hlow : q+2*3^A*J<lower caps (r+1) T
    · by_contra! hbad
      have hpos : 0<family A q u := by
        have hodd := GeneralRiseRows.path_source_odd (by omega : 0<r+1) hp
        omega
      have hl := lower_sound caps hs hp hpos hbad
      dsimp only [family] at hl
      have hm := Nat.mul_le_mul_left (2*3^A) hu
      omega
    have hparts : (q%2=1 ∧ 0<q ∧ r+1<T) ∧
        J<residueIndex A ((q+1)/2) (T-r-1) ∧
        (if r=0 then true else
          (List.range' 1 (T-r-1)).all (fun a =>
            let d := riseData A q J a
            if J<d.alpha then true else
              decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
                3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
              (List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity)).all
                (descend (fun T A q J =>check caps limit r T A q J) r T A a d)))=true := by
      simpa only [check,cachedFalls_eq,ite_eq_right hsmall,ite_eq_right hlow,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    cases hp with
    | @cons _ a e _ y tailScore hr ht =>
      have ha := run_rise_lt hparts.1.1 hr hu
        (by omega : 1≤T-r) (by simpa only [Nat.sub_sub] using hparts.2.1)
      by_contra! hbad
      by_cases hz : r=0
      · subst r
        cases ht
        omega
      have hall := hparts.2.2
      rw [ite_eq_right hz] at hall
      have hamem : a∈List.range' 1 (T-r-1) := by
        simp only [List.mem_range'_1]
        have := hr.apos
        omega
      have hcase := (List.all_eq_true.mp hall) a hamem
      let d := riseData A q J a
      have hres : u%2^a=d.alpha := run_rise_residue hparts.1.1 hr
      obtain ⟨hdec,haj,hvj⟩ := quotient_bound hu hres
      change (if J<d.alpha then true else _)=true at hcase
      rw [ite_eq_right (Nat.not_lt_of_ge haj)] at hcase
      have hcase' : (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
          3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) ∧
          (List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity)).all
            (descend (fun T A q J =>check caps limit r T A q J) r T A a d)=true := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using hcase
      let v := u/2^a
      have hv : v≤d.capacity := hvj
      have hpeak := peak_transfer hr hdec hcase'.1.1 hcase'.1.2.1
      have hypos : 0<y := by obtain ⟨k,hk⟩:=hr.yodd;omega
      have he := tailFallCap_sound hs hv hypos hcase'.1.2.2 hr.epos hpeak ht
        (by omega : T-a ≤ tailScore)
      have hemem : e∈List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity) := by
        simp only [List.mem_range'_1]
        have := hr.epos
        omega
      have hfall := (List.all_eq_true.mp hcase'.2) e hemem
      by_cases htwo : r=1
      · subst r
        have hmiss : d.capacity<residueIndex (A+a) (d.peak/2+2^(e-1)) (e+(T-a)-1) := by
          simpa [descend] using hfall
        cases ht with
        | @cons _ b f _ z lastScore lastStep lastTail =>
          cases lastTail
          obtain ⟨t,hyq,_⟩ := lastStep.quotient
          have hd : 2^(T-a)∣y+1 := by
            rw [hyq]
            exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : T-a≤b)) t
          exact fused_terminal_reject hr.epos hv hmiss
            (peak_half hcase'.1.2.2 hr.epos hpeak) hd
      · let f := fallData (A+a) d.peak d.capacity e
        have hfres : v%2^e=f.beta := run_fall_residue hcase'.1.2.2 hr.epos hr.yodd hpeak
        obtain ⟨hvdec,hbj,hwj⟩ := quotient_bound hv hfres
        have hfall' : d.peak+2*3^(A+a)*f.beta=2^e*f.base ∧
            check caps limit r (T-a) (A+a) f.base f.capacity=true := by
          change (if r=1 then _ else (if d.capacity<f.beta then true else
            decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
              check caps limit r (T-a) (A+a) f.base f.capacity))=true at hfall
          rw [ite_eq_right htwo,ite_eq_right (Nat.not_lt_of_ge hbj)] at hfall
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using hfall
        have hnext := next_family hpeak hvdec hfall'.1
        have hnextPath : Path r (family (A+a) f.base (v/2^e)) tailScore := by
          simpa only [hnext] using ht
        have htail := ih (T-a) (A+a) f.base f.capacity hfall'.2 (v/2^e) tailScore hwj hnextPath
        omega

#print axioms cachedFalls_eq
#print axioms check_sound
end CollatzConjecture.GeneralRiseCachedEvaluator


-- Combined unchanged own module: GeneralRiseCachedRows
/-! Uniform tail-pruned evaluator row adapter. Caps have explicit proved soundness. Original Run,
threshold, physical and Mathlib proof authors retain all credit. -/
namespace CollatzConjecture.GeneralRiseCachedRows
open ThreeRiseArithmetic GeneralRisePartition GeneralRiseRows GeneralRiseTailBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def rowCheck (caps : List Cap) (limit r N B : ℕ) : Bool :=
  decide (0<N) && GeneralRiseCachedEvaluator.check caps limit r (B+1) 0 1 (2^(N-1)-1)

theorem row_sound (caps : List Cap) (limit : ℕ) (hcap : SoundCaps caps)
    {r N B x score : ℕ} (hc : rowCheck caps limit r N B=true)
    (hp : Path r x score) (hx : x+1≤2^N) : score≤B := by
  have hs : 0<N ∧ GeneralRiseCachedEvaluator.check caps limit r (B+1) 0 1 (2^(N-1)-1)=true := by
    simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
  by_cases hz : r=0
  · subst r
    cases hp
    omega
  · have hodd := path_source_odd (by omega : 0<r) hp
    obtain ⟨he,hu⟩ := initial_family hs.1 hodd hx
    have hpath : Path r (family 0 1 (x/2)) score := he ▸ hp
    exact Nat.le_of_lt_succ (GeneralRiseCachedEvaluator.check_sound caps limit hcap r
      (B+1) 0 1 (2^(N-1)-1) hs.2 (x/2) score hu hpath)

theorem universal (caps : List Cap) (limit : ℕ) (hcap : SoundCaps caps)
    {r N B : ℕ} (hc : rowCheck caps limit r N B=true)
    (a e x : ℕ → ℕ) (hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)))
    (hx : x 0+1≤2^N) : riseSum a r≤B :=
  row_sound caps limit hcap hc (path_of_runs r a e x hr) hx

#print axioms universal
end CollatzConjecture.GeneralRiseCachedRows


-- Combined unchanged own module: GeneralRiseCachedActual
/-! Arbitrary-r actual integral-cycle adapter, using the existing canonical
Run and height definitions. Original actual-cycle/height/threshold authors
retain all credit. No F71, Growth or supplied row premise beyond the
explicit Boolean which is discharged in numerical clients. -/
namespace CollatzConjecture.GeneralRiseCachedActual
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
open GeneralRiseRows GeneralRiseTailBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- One checked evaluator instance supplies EVERY phase of the actual cycle. -/
theorem actual (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {r N B : ℕ} (hc : GeneralRiseCachedRows.rowCheck caps limit r N B=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤(N:ℝ)) :
    (∑ i∈range r,rise w s (j+i))≤B := by
  let a := fun i=>rise w s (j+i)
  let e := fun i=>exponent w (phase w s (j+(i+1)))-1
  let x := fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)) := by
    intro i _
    have h:=actual_run w ha hd hi (phase w s (j+i))
    rw [←at_succ w s (j+i)] at h
    simpa only [a,e,x,rise,Nat.add_assoc] using h
  exact GeneralRiseCachedRows.universal caps limit hs hc a e x hr (GeneralRiseActual.source_of_height w s j N hh)

abbrev Row := ℕ × ℕ × ℕ

def gridCheck (caps : List Cap) (limit : ℕ) (grid : List Row) : Bool :=
  grid.all (fun R=>GeneralRiseCachedRows.rowCheck caps limit R.1 R.2.1 R.2.2)

/-- A SINGLE generic consumer for an entire table of arbitrary rise lengths. -/
theorem natural_rows (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {grid : List Row} (hc : gridCheck caps limit grid=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) :
    ∀ R∈grid,∀ j,height w s j≤(R.2.1:ℝ) →
      (∑ i∈range R.1,rise w s (j+i))≤R.2.2 := by
  intro R hR j hh
  exact actual caps limit hs ((List.all_eq_true.mp hc) R hR) w ha hd hi s j hh

#print axioms actual
#print axioms natural_rows
end CollatzConjecture.GeneralRiseCachedActual


-- Combined unchanged own module: GeneralRiseExceptions
/-! Sorted interval/hole certificates retain complete initial-source
coverage while permitting an explicit finite exception set. Holes are
checked for membership, intervals keep both endpoints. This theorem does
not assert that listed exceptions are impossible in a cycle: the separate
actual-cycle exclusion remains an explicit client obligation. -/
namespace CollatzConjecture.GeneralRiseExceptions
open GeneralRisePartition GeneralRiseRows GeneralRiseTailBounds
open HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

inductive Piece
  | segment (last : ℕ)
  | hole

def coverCheck (caps : List Cap) (limit r T : ℕ) (exceptions : List ℕ)
    (stop : ℕ) : ℕ → List Piece → Bool
  | first,[] => decide (first=stop)
  | first,Piece.segment last::rest =>
    decide (first≤last ∧ last<stop) &&
    GeneralRiseCachedEvaluator.check caps limit r T 0 (1+2*first) (last-first) &&
    coverCheck caps limit r T exceptions stop (last+1) rest
  | first,Piece.hole::rest =>
    decide (first<stop ∧ 1+2*first∈exceptions) &&
    coverCheck caps limit r T exceptions stop (first+1) rest

theorem cover_sound (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    (r T : ℕ) (exceptions : List ℕ) (stop : ℕ) (pieces : List Piece) :
    ∀ first,coverCheck caps limit r T exceptions stop first pieces=true →
    ∀ u score,first≤u → u<stop → 1+2*u∉exceptions →
      Path r (1+2*u) score → score<T := by
  induction pieces with
  | nil =>
    intro first hc u score hlo hup hn hp
    have he : first=stop := of_decide_eq_true hc
    omega
  | cons piece pieces ih =>
    cases piece with
    | segment last =>
      intro first hc u score hlo hup hn hp
      have hc' : (first≤last ∧ last<stop) ∧
          GeneralRiseCachedEvaluator.check caps limit r T 0 (1+2*first) (last-first)=true ∧
          coverCheck caps limit r T exceptions stop (last+1) pieces=true := by
        simpa only [coverCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
      by_cases hh : u≤last
      · have hv : u-first≤last-first := Nat.sub_le_sub_right hh first
        have he : 1+2*u=family 0 (1+2*first) (u-first) := by
          dsimp only [family,pow_zero,mul_one]
          omega
        exact GeneralRiseCachedEvaluator.check_sound caps limit hs r T 0
          (1+2*first) (last-first) hc'.2.1 (u-first) score hv (he ▸ hp)
      · exact ih (last+1) hc'.2.2 u score (by omega) hup hn hp
    | hole =>
      intro first hc u score hlo hup hn hp
      have hc' : (first<stop ∧ 1+2*first∈exceptions) ∧
          coverCheck caps limit r T exceptions stop (first+1) pieces=true := by
        simpa only [coverCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
      have hne : u≠first := by intro he;subst u;exact hn hc'.1.2
      exact ih (first+1) hc'.2 u score (by omega) hup hn hp

def rowCheck (caps : List Cap) (limit r N B : ℕ)
    (exceptions : List ℕ) (pieces : List Piece) : Bool :=
  decide (0<N) && coverCheck caps limit r (B+1) exceptions (2^(N-1)) 0 pieces

theorem row_sound (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {r N B x score : ℕ} {exceptions : List ℕ} {pieces : List Piece}
    (hc : rowCheck caps limit r N B exceptions pieces=true)
    (hp : Path r x score) (hx : x+1≤2^N) (hn : x∉exceptions) : score≤B := by
  have hs' : 0<N ∧
      coverCheck caps limit r (B+1) exceptions (2^(N-1)) 0 pieces=true := by
    simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
  by_cases hz : r=0
  · subst r
    cases hp
    omega
  have ho := path_source_odd (by omega : 0<r) hp
  obtain ⟨he,hu⟩:=initial_family hs'.1 ho hx
  have he' : x=1+2*(x/2) := by simpa only [family,pow_zero,mul_one] using he
  have hp' : Path r (1+2*(x/2)) score := he' ▸ hp
  have hn' : 1+2*(x/2)∉exceptions := by simpa only [←he'] using hn
  have hlt : x/2<2^(N-1) := by have:=Nat.two_pow_pos (N-1);omega
  exact Nat.le_of_lt_succ (cover_sound caps limit hs r (B+1) exceptions
    (2^(N-1)) pieces 0 hs'.2 (x/2) score (Nat.zero_le _) hlt hn' hp')

theorem universal (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {r N B : ℕ} {exceptions : List ℕ} {pieces : List Piece}
    (hc : rowCheck caps limit r N B exceptions pieces=true)
    (a e x : ℕ → ℕ)
    (hr : ∀ i<r,ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1)))
    (hx : x 0+1≤2^N) (hn : x 0∉exceptions) : riseSum a r≤B :=
  row_sound caps limit hs hc (path_of_runs r a e x hr) hx hn


/-- Specialization to the actual cycle. Exception impossibility is a separate,
explicit premise and is never inferred from the finite evaluator. -/
theorem actual (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {r N B : ℕ} {exceptions : List ℕ} {pieces : List Piece}
    (hc : rowCheck caps limit r N B exceptions pieces=true)
    (w : List ℕ) [NeZero (HeavyCyclic.heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1)
    (s : Fin (HeavyCyclic.heavy w).card) (j : ℕ)
    (hh : ActualTrueTrough.height w s j≤(N:ℝ))
    (hn : endpoint w (ActualTrueTrough.phase w s j)∉exceptions) :
    (∑ i∈Finset.range r,ActualTrueTrough.rise w s (j+i))≤B := by
  let a := fun i=>ActualTrueTrough.rise w s (j+i)
  let e := fun i=>exponent w (ActualTrueTrough.phase w s (j+(i+1)))-1
  let x := fun i=>endpoint w (ActualTrueTrough.phase w s (j+i))
  have hr : ∀ i<r,ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1)) := by
    intro i _
    have h:=actual_run w ha hd hi (ActualTrueTrough.phase w s (j+i))
    rw [←ActualTrueTrough.at_succ w s (j+i)] at h
    simpa only [a,e,x,ActualTrueTrough.rise,Nat.add_assoc] using h
  exact universal caps limit hs hc a e x hr
    (GeneralRiseActual.source_of_height w s j N hh) (by simpa only [x,Nat.add_zero] using hn)

#print axioms actual
#print axioms cover_sound
#print axioms row_sound
#print axioms universal
end CollatzConjecture.GeneralRiseExceptions


-- Combined unchanged own module: GeneralRiseChunks
/-! Generic first-rise range certificates. Numerical ranges can be checked
in separate kernel invocations and assembled without retaining one large
reduction. This changes proof presentation only. No row is assumed. -/
namespace CollatzConjecture.GeneralRiseChunks
open GeneralRisePartition GeneralRiseEvaluator GeneralRiseCachedEvaluator GeneralRiseTailBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def branch (caps : List Cap) (limit r T A q J a : ℕ) : Bool :=
  let d := riseData A q J a
  if J< d.alpha then true else
    decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
      3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
    cachedFalls caps (fun T A q J=>GeneralRiseCachedEvaluator.check caps limit r T A q J) r T A a d

def rangeCheck (caps : List Cap) (limit r T A q J lo hi : ℕ) : Bool :=
  (List.range' lo (hi-lo)).all (branch caps limit r T A q J)

theorem range_sound {caps : List Cap} {limit r T A q J lo hi : ℕ}
    (hc : rangeCheck caps limit r T A q J lo hi=true)
    {a : ℕ} (hlo : lo≤ a) (hhi : a< hi) :
    branch caps limit r T A q J a=true := by
  apply (List.all_eq_true.mp hc) a
  simp only [List.mem_range'_1]
  omega

theorem range_trans {caps : List Cap} {limit r T A q J lo mid hi : ℕ}
    (hm : lo≤ mid) (hh : mid≤ hi)
    (h1 : rangeCheck caps limit r T A q J lo mid=true)
    (h2 : rangeCheck caps limit r T A q J mid hi=true) :
    rangeCheck caps limit r T A q J lo hi=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have ha' : lo≤ a ∧ a< hi := by
    simp only [List.mem_range'_1] at ha
    omega
  by_cases h : a< mid
  · exact range_sound h1 ha'.1 h
  · exact range_sound h2 (by omega) ha'.2

theorem check_of_ranges {caps : List Cap} {limit r T A q J : ℕ}
    (hl : limit≤ J) (hg : q%2=1 ∧ 0< q ∧ r+1< T)
    (ht : J< RiseThresholdMinimum.residueIndex A ((q+1)/2) (T-r-1))
    (hc : rangeCheck caps limit r T A q J 1 (T-r)=true) :
    GeneralRiseCachedEvaluator.check caps limit (r+1) T A q J=true := by
  simp only [GeneralRiseCachedEvaluator.check,ite_eq_right (Nat.not_lt_of_ge hl)]
  split_ifs with hlow hz
  · rfl
  · simp only [decide_eq_true hg,decide_eq_true ht,Bool.true_and]
  · simp only [decide_eq_true hg,decide_eq_true ht,Bool.true_and]
    have hx : ((List.range' 1 ((T-r)-1)).all
        (fun a=>branch caps limit r T A q J a))=true := hc
    simpa only [branch,Nat.sub_sub] using hx

#print axioms range_trans
#print axioms check_of_ranges
end CollatzConjecture.GeneralRiseChunks


-- Combined unchanged own module: GeneralRiseBatchControls
namespace CollatzConjecture.GeneralRiseBatchControls
open GeneralRiseTailBounds
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem empty_caps : SoundCaps [] := by intro R h;cases h

def grid : List GeneralRiseCachedActual.Row :=
  [(1,6,6),(2,6,8),(3,6,11),(4,6,15),(5,6,16),(6,6,19),(7,6,21)]

theorem checked : GeneralRiseCachedActual.gridCheck [] 64 grid=true := by decide +kernel

theorem rejects_sharper : grid.all (fun R=>
    !(GeneralRiseCachedRows.rowCheck [] 64 R.1 R.2.1 (R.2.2-1)))=true := by decide +kernel

-- A row with one real exceptional positive odd source (7) in the cutoff.
-- The certificate covers parameters0..2, explicitly removes3, and stops at the exact endpoint.
def pieces : List GeneralRiseExceptions.Piece :=
  [.segment 2,.hole]

theorem one_hole_checked : GeneralRiseExceptions.rowCheck [] 64 1 3 2 [7] pieces=true := by decide +kernel

theorem unlisted_hole_rejected : GeneralRiseExceptions.rowCheck [] 64 1 3 2 [] pieces=false := by decide +kernel

theorem full_false_row_rejected : GeneralRiseCachedRows.rowCheck [] 64 1 3 2=false := by decide +kernel

#print axioms checked
#print axioms rejects_sharper
#print axioms one_hole_checked
#print axioms unlisted_hole_rejected
#print axioms full_false_row_rejected
end CollatzConjecture.GeneralRiseBatchControls


-- Combined unchanged own module: GeneralRiseFusedPrefix
/-! Common-product formula for a whole fused fall range. Each fall changes
only a binary shift: one base product is shared across the range. Original
inverse/cylinder and prefix-cache authors retain all credits. -/
namespace CollatzConjecture.GeneralRiseFusedPrefix
open GeneralRiseCachedArithmetic GeneralRiseCachedEvaluator
open GeneralRiseEvaluator GeneralRiseTailBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem negativeRoot_cast (I p K k : ℕ) (hk : k≤K) :
    (negativeRoot I p K : ZMod (2^k))=(-(p:ZMod (2^k)))*(I:ZMod (2^k)) := by
  letI : NeZero (2^K) := ⟨by positivity⟩
  let f : ZMod (2^K) →+* ZMod (2^k) :=
    ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2^k))
  have hv : f ((-(p:ZMod (2^K)))*(I:ZMod (2^K)))=
      (negativeRoot I p K : ZMod (2^k)) := by
    dsimp only [f,negativeRoot]
    rw [ZMod.castHom_apply,ZMod.cast_eq_val]
  rw [←hv]
  simp only [map_mul,map_neg,map_natCast]

def fusedRoot (C U e k : ℕ) : ℕ := (C+U*2^(e-1))%2^k

theorem fusedRoot_eq (I p K e k : ℕ) (hk : k≤K) :
    fusedRoot (negativeRoot I p K) (negativeRoot I 1 K) e k=
      negativeRoot I (p+2^(e-1)) k := by
  let R := ZMod (2^k)
  have hc : ((negativeRoot I p K+negativeRoot I 1 K*2^(e-1):ℕ):R)=
      (-((p+2^(e-1):ℕ):R))*(I:R) := by
    push_cast
    rw [negativeRoot_cast I p K k hk,negativeRoot_cast I 1 K k hk]
    push_cast
    ring
  have hv := congrArg ZMod.val hc
  dsimp only [R] at hv
  simpa only [fusedRoot,negativeRoot,ZMod.val_natCast] using hv

def prefixFalls (caps : List Cap) (next : ℕ → ℕ → ℕ → ℕ → Bool)
    (r T A a : ℕ) (d : RiseData) : Bool :=
  if r=1 then
    let E := tailFallCap caps r (T-a) (A+a) d.peak d.capacity
    let K := E+T
    forceNat (inverseValue (A+a) K) fun I=>
      forceNat (negativeRoot I (d.peak/2) K) fun C=>
        forceNat (negativeRoot I 1 K) fun U=>
          (List.range' 1 E).all (fun e=>
            decide (d.capacity<fusedRoot C U e (e+(T-a)-1)))
  else cachedFalls caps next r T A a d

theorem prefixFalls_eq (caps : List Cap) (next : ℕ → ℕ → ℕ → ℕ → Bool)
    (r T A a : ℕ) (d : RiseData) :
    prefixFalls caps next r T A a d=cachedFalls caps next r T A a d := by
  by_cases hr : r=1
  · dsimp only [prefixFalls]
    rw [ite_eq_left hr]
    dsimp only [cachedFalls]
    simp only [forceNat_eq]
    apply all_congr_mem
    intro e he
    have he' : e≤tailFallCap caps r (T-a) (A+a) d.peak d.capacity := by
      simp only [List.mem_range'_1] at he
      omega
    have hk : e+(T-a)-1≤tailFallCap caps r (T-a) (A+a) d.peak d.capacity+T := by omega
    rw [fusedRoot_eq _ _ _ _ _ hk]
    simp only [cachedDescend,ite_eq_left hr]
  · simp only [prefixFalls,ite_eq_right hr]

#print axioms fusedRoot_eq
#print axioms prefixFalls_eq
end CollatzConjecture.GeneralRiseFusedPrefix


-- Combined unchanged own module: GeneralRisePrefixEvaluator
namespace CollatzConjecture.GeneralRisePrefixEvaluator
open ThreeRiseArithmetic RiseThresholdMinimum GeneralRisePartition
open GeneralRisePruning GeneralRiseEvaluator GeneralRiseTailBounds GeneralRisePoint
open GeneralRiseCachedArithmetic GeneralRiseTailEvaluator GeneralRiseCachedEvaluator GeneralRiseFusedPrefix
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def check (caps : List Cap) (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,T,_,_,_ => decide (0<T)
  | r+1,T,A,q,J =>
    if J<limit then pointBatch (r+1) A q J T else
    if q+2*3^A*J<lower caps (r+1) T then true else
    decide (q%2=1 ∧ 0<q ∧ r+1<T) &&
    decide (J<residueIndex A ((q+1)/2) (T-r-1)) &&
    (if r=0 then true else
      (List.range' 1 (T-r-1)).all (fun a =>
        let d := riseData A q J a
        if J<d.alpha then true else
          decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
            3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
          prefixFalls caps (fun T A q J =>check caps limit r T A q J) r T A a d))

theorem check_sound (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps) (r : ℕ) : ∀ T A q J : ℕ,check caps limit r T A q J=true →
    ∀ u score : ℕ,u≤J → Path r (family A q u) score → score<T := by
  induction r with
  | zero =>
    intro T A q J hc u score hu hp
    cases hp
    exact of_decide_eq_true hc
  | succ r ih =>
    intro T A q J hc u score hu hp
    by_cases hsmall : J<limit
    · have hpoint : pointBatch (r+1) A q J T=true := by
        simpa only [check,ite_eq_left hsmall] using hc
      exact pointBatch_sound hpoint hu hp
    by_cases hlow : q+2*3^A*J<lower caps (r+1) T
    · by_contra! hbad
      have hpos : 0<family A q u := by
        have hodd := GeneralRiseRows.path_source_odd (by omega : 0<r+1) hp
        omega
      have hl := lower_sound caps hs hp hpos hbad
      dsimp only [family] at hl
      have hm := Nat.mul_le_mul_left (2*3^A) hu
      omega
    have hparts : (q%2=1 ∧ 0<q ∧ r+1<T) ∧
        J<residueIndex A ((q+1)/2) (T-r-1) ∧
        (if r=0 then true else
          (List.range' 1 (T-r-1)).all (fun a =>
            let d := riseData A q J a
            if J<d.alpha then true else
              decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
                3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
              (List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity)).all
                (descend (fun T A q J =>check caps limit r T A q J) r T A a d)))=true := by
      simpa only [check,prefixFalls_eq,cachedFalls_eq,ite_eq_right hsmall,ite_eq_right hlow,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    cases hp with
    | @cons _ a e _ y tailScore hr ht =>
      have ha := run_rise_lt hparts.1.1 hr hu
        (by omega : 1≤T-r) (by simpa only [Nat.sub_sub] using hparts.2.1)
      by_contra! hbad
      by_cases hz : r=0
      · subst r
        cases ht
        omega
      have hall := hparts.2.2
      rw [ite_eq_right hz] at hall
      have hamem : a∈List.range' 1 (T-r-1) := by
        simp only [List.mem_range'_1]
        have := hr.apos
        omega
      have hcase := (List.all_eq_true.mp hall) a hamem
      let d := riseData A q J a
      have hres : u%2^a=d.alpha := run_rise_residue hparts.1.1 hr
      obtain ⟨hdec,haj,hvj⟩ := quotient_bound hu hres
      change (if J<d.alpha then true else _)=true at hcase
      rw [ite_eq_right (Nat.not_lt_of_ge haj)] at hcase
      have hcase' : (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
          3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) ∧
          (List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity)).all
            (descend (fun T A q J =>check caps limit r T A q J) r T A a d)=true := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using hcase
      let v := u/2^a
      have hv : v≤d.capacity := hvj
      have hpeak := peak_transfer hr hdec hcase'.1.1 hcase'.1.2.1
      have hypos : 0<y := by obtain ⟨k,hk⟩:=hr.yodd;omega
      have he := tailFallCap_sound hs hv hypos hcase'.1.2.2 hr.epos hpeak ht
        (by omega : T-a ≤ tailScore)
      have hemem : e∈List.range' 1 (tailFallCap caps r (T-a) (A+a) d.peak d.capacity) := by
        simp only [List.mem_range'_1]
        have := hr.epos
        omega
      have hfall := (List.all_eq_true.mp hcase'.2) e hemem
      by_cases htwo : r=1
      · subst r
        have hmiss : d.capacity<residueIndex (A+a) (d.peak/2+2^(e-1)) (e+(T-a)-1) := by
          simpa [descend] using hfall
        cases ht with
        | @cons _ b f _ z lastScore lastStep lastTail =>
          cases lastTail
          obtain ⟨t,hyq,_⟩ := lastStep.quotient
          have hd : 2^(T-a)∣y+1 := by
            rw [hyq]
            exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : T-a≤b)) t
          exact fused_terminal_reject hr.epos hv hmiss
            (peak_half hcase'.1.2.2 hr.epos hpeak) hd
      · let f := fallData (A+a) d.peak d.capacity e
        have hfres : v%2^e=f.beta := run_fall_residue hcase'.1.2.2 hr.epos hr.yodd hpeak
        obtain ⟨hvdec,hbj,hwj⟩ := quotient_bound hv hfres
        have hfall' : d.peak+2*3^(A+a)*f.beta=2^e*f.base ∧
            check caps limit r (T-a) (A+a) f.base f.capacity=true := by
          change (if r=1 then _ else (if d.capacity<f.beta then true else
            decide (d.peak+2*3^(A+a)*f.beta=2^e*f.base) &&
              check caps limit r (T-a) (A+a) f.base f.capacity))=true at hfall
          rw [ite_eq_right htwo,ite_eq_right (Nat.not_lt_of_ge hbj)] at hfall
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using hfall
        have hnext := next_family hpeak hvdec hfall'.1
        have hnextPath : Path r (family (A+a) f.base (v/2^e)) tailScore := by
          simpa only [hnext] using ht
        have htail := ih (T-a) (A+a) f.base f.capacity hfall'.2 (v/2^e) tailScore hwj hnextPath
        omega

/-- The optimized evaluator is exactly the previous proved predicate. -/
theorem check_eq (caps : List Cap) (limit r T A q J : ℕ) :
    check caps limit r T A q J=GeneralRiseCachedEvaluator.check caps limit r T A q J := by
  induction r generalizing T A q J with
  | zero => rfl
  | succ r ih =>
    simp only [check,GeneralRiseCachedEvaluator.check,prefixFalls_eq,ih]

#print axioms check_eq
#print axioms check_sound
end CollatzConjecture.GeneralRisePrefixEvaluator


-- Combined unchanged own module: GeneralRisePrefixRows
/-! Uniform tail-pruned evaluator row adapter. Caps have explicit proved soundness. Original Run,
threshold, physical and Mathlib proof authors retain all credit. -/
namespace CollatzConjecture.GeneralRisePrefixRows
open ThreeRiseArithmetic GeneralRisePartition GeneralRiseRows GeneralRiseTailBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def rowCheck (caps : List Cap) (limit r N B : ℕ) : Bool :=
  decide (0<N) && GeneralRisePrefixEvaluator.check caps limit r (B+1) 0 1 (2^(N-1)-1)

theorem row_sound (caps : List Cap) (limit : ℕ) (hcap : SoundCaps caps)
    {r N B x score : ℕ} (hc : rowCheck caps limit r N B=true)
    (hp : Path r x score) (hx : x+1≤2^N) : score≤B := by
  have hs : 0<N ∧ GeneralRisePrefixEvaluator.check caps limit r (B+1) 0 1 (2^(N-1)-1)=true := by
    simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
  by_cases hz : r=0
  · subst r
    cases hp
    omega
  · have hodd := path_source_odd (by omega : 0<r) hp
    obtain ⟨he,hu⟩ := initial_family hs.1 hodd hx
    have hpath : Path r (family 0 1 (x/2)) score := he ▸ hp
    exact Nat.le_of_lt_succ (GeneralRisePrefixEvaluator.check_sound caps limit hcap r
      (B+1) 0 1 (2^(N-1)-1) hs.2 (x/2) score hu hpath)

theorem universal (caps : List Cap) (limit : ℕ) (hcap : SoundCaps caps)
    {r N B : ℕ} (hc : rowCheck caps limit r N B=true)
    (a e x : ℕ → ℕ) (hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)))
    (hx : x 0+1≤2^N) : riseSum a r≤B :=
  row_sound caps limit hcap hc (path_of_runs r a e x hr) hx

#print axioms universal
end CollatzConjecture.GeneralRisePrefixRows


-- Combined unchanged own module: GeneralRisePrefixActual
/-! Arbitrary-r actual integral-cycle adapter, using the existing canonical
Run and height definitions. Original actual-cycle/height/threshold authors
retain all credit. No F71, Growth or supplied row premise beyond the
explicit Boolean which is discharged in numerical clients. -/
namespace CollatzConjecture.GeneralRisePrefixActual
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
open GeneralRiseRows GeneralRiseTailBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- One checked evaluator instance supplies EVERY phase of the actual cycle. -/
theorem actual (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {r N B : ℕ} (hc : GeneralRisePrefixRows.rowCheck caps limit r N B=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤(N:ℝ)) :
    (∑ i∈range r,rise w s (j+i))≤B := by
  let a := fun i=>rise w s (j+i)
  let e := fun i=>exponent w (phase w s (j+(i+1)))-1
  let x := fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)) := by
    intro i _
    have h:=actual_run w ha hd hi (phase w s (j+i))
    rw [←at_succ w s (j+i)] at h
    simpa only [a,e,x,rise,Nat.add_assoc] using h
  exact GeneralRisePrefixRows.universal caps limit hs hc a e x hr (GeneralRiseActual.source_of_height w s j N hh)

abbrev Row := ℕ × ℕ × ℕ

def gridCheck (caps : List Cap) (limit : ℕ) (grid : List Row) : Bool :=
  grid.all (fun R=>GeneralRisePrefixRows.rowCheck caps limit R.1 R.2.1 R.2.2)

/-- A SINGLE generic consumer for an entire table of arbitrary rise lengths. -/
theorem natural_rows (caps : List Cap) (limit : ℕ) (hs : SoundCaps caps)
    {grid : List Row} (hc : gridCheck caps limit grid=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) :
    ∀ R∈grid,∀ j,height w s j≤(R.2.1:ℝ) →
      (∑ i∈range R.1,rise w s (j+i))≤R.2.2 := by
  intro R hR j hh
  exact actual caps limit hs ((List.all_eq_true.mp hc) R hR) w ha hd hi s j hh

#print axioms actual
#print axioms natural_rows
end CollatzConjecture.GeneralRisePrefixActual


-- Combined unchanged own module: GeneralRisePrefixChunks
/-! Generic first-rise range certificates. Numerical ranges can be checked
in separate kernel invocations and assembled without retaining one large
reduction. This changes proof presentation only. No row is assumed. -/
namespace CollatzConjecture.GeneralRisePrefixChunks
open GeneralRisePartition GeneralRiseEvaluator GeneralRisePrefixEvaluator GeneralRiseTailBounds GeneralRiseFusedPrefix
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def branch (caps : List Cap) (limit r T A q J a : ℕ) : Bool :=
  let d := riseData A q J a
  if J< d.alpha then true else
    decide (q+1+2*3^A*d.alpha=2^a*d.cofactor ∧
      3^a*d.cofactor=d.peak+1 ∧ d.peak%2=0) &&
    prefixFalls caps (fun T A q J=>GeneralRisePrefixEvaluator.check caps limit r T A q J) r T A a d

def rangeCheck (caps : List Cap) (limit r T A q J lo hi : ℕ) : Bool :=
  (List.range' lo (hi-lo)).all (branch caps limit r T A q J)

theorem range_sound {caps : List Cap} {limit r T A q J lo hi : ℕ}
    (hc : rangeCheck caps limit r T A q J lo hi=true)
    {a : ℕ} (hlo : lo≤ a) (hhi : a< hi) :
    branch caps limit r T A q J a=true := by
  apply (List.all_eq_true.mp hc) a
  simp only [List.mem_range'_1]
  omega

theorem range_trans {caps : List Cap} {limit r T A q J lo mid hi : ℕ}
    (hm : lo≤ mid) (hh : mid≤ hi)
    (h1 : rangeCheck caps limit r T A q J lo mid=true)
    (h2 : rangeCheck caps limit r T A q J mid hi=true) :
    rangeCheck caps limit r T A q J lo hi=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have ha' : lo≤ a ∧ a< hi := by
    simp only [List.mem_range'_1] at ha
    omega
  by_cases h : a< mid
  · exact range_sound h1 ha'.1 h
  · exact range_sound h2 (by omega) ha'.2

theorem check_of_ranges {caps : List Cap} {limit r T A q J : ℕ}
    (hl : limit≤ J) (hg : q%2=1 ∧ 0< q ∧ r+1< T)
    (ht : J< RiseThresholdMinimum.residueIndex A ((q+1)/2) (T-r-1))
    (hc : rangeCheck caps limit r T A q J 1 (T-r)=true) :
    GeneralRisePrefixEvaluator.check caps limit (r+1) T A q J=true := by
  simp only [GeneralRisePrefixEvaluator.check,ite_eq_right (Nat.not_lt_of_ge hl)]
  split_ifs with hlow hz
  · rfl
  · simp only [decide_eq_true hg,decide_eq_true ht,Bool.true_and]
  · simp only [decide_eq_true hg,decide_eq_true ht,Bool.true_and]
    have hx : ((List.range' 1 ((T-r)-1)).all
        (fun a=>branch caps limit r T A q J a))=true := hc
    simpa only [branch,Nat.sub_sub] using hx

/-- Reuse any old checked range unchanged across the optimized evaluator. -/
theorem rangeCheck_eq (caps : List Cap) (limit r T A q J lo hi : ℕ) :
    rangeCheck caps limit r T A q J lo hi=
      GeneralRiseChunks.rangeCheck caps limit r T A q J lo hi := by
  change (List.range' lo (hi-lo)).all (fun a=>branch caps limit r T A q J a)=
    (List.range' lo (hi-lo)).all (fun a=>GeneralRiseChunks.branch caps limit r T A q J a)
  apply GeneralRiseCachedEvaluator.all_congr_mem
  intro a _
  simp only [branch,GeneralRiseChunks.branch,GeneralRiseFusedPrefix.prefixFalls_eq,
    GeneralRisePrefixEvaluator.check_eq]

#print axioms rangeCheck_eq
#print axioms range_trans
#print axioms check_of_ranges
end CollatzConjecture.GeneralRisePrefixChunks
