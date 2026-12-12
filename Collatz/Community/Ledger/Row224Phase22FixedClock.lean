import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.TowerDescentPlacement
import Mathlib.Data.Nat.Factorization.Basic
import Collatz.Community.Ledger.ThreeLow224RankWindow
import Collatz.Community.Ledger.TriplingLowerFirstDeepRelease

namespace CollatzConjecture.Row224Phase22FirstGate

open Function
abbrev Ray := ℕ × ℕ

def advance (x : Ray) : Ray :=
  (shortcutStep x.1, if x.1%2=0 then x.2/2 else (3*x.2)/2)

def upper (x : Ray) : Ray := (9*x.1-1,9*x.2)
abbrev caller : Ray := (1691668,1990656)
abbrev cap : ℕ := 2650673

inductive Forced : ℕ → Ray → Ray → Prop where
  | zero (p : Ray) : Forced 0 p p
  | step {n p r} : Forced n p r → 2∣r.2 → Forced (n+1) p (advance r)

private theorem factor {n p r} (run : Forced n p r) :
    r.2*2^n≤p.2*3^n := by
  induction run with
  | zero p => simp
  | @step n p r prev odd ih =>
    have one : (advance r).2*2 ≤ 3*r.2 := by
      unfold advance
      dsimp only
      split <;> omega
    calc
      (advance r).2*2^(n+1) = ((advance r).2*2)*2^n := by rw [pow_succ]; ac_rfl
      _ ≤ (3*r.2)*2^n := Nat.mul_le_mul_right _ one
      _ = 3*(r.2*2^n) := by ac_rfl
      _ ≤ 3*(p.2*3^n) := Nat.mul_le_mul_left _ ih
      _ = p.2*3^(n+1) := by rw [pow_succ]; ac_rfl

private def inverse (r : Ray) : List Ray :=
  (2*r.1,2*r.2) :: (if r.1%3=2 ∧ r.2%3=0 then [((2*r.1-1)/3,2*r.2/3)] else [])

private theorem inverse_step {r : Ray} (even : 2∣r.2) : r ∈ inverse (advance r) := by
  obtain ⟨a,s⟩ := r
  change 2∣s at even
  have es := Nat.mod_eq_zero_of_dvd even
  by_cases h : a%2=0
  · have eq : advance (a,s)=(a/2,s/2) := by
      simp [advance,shortcutStep,Nat.even_iff,h]
    rw [eq]
    apply List.mem_cons.mpr
    left
    congr 1 <;> omega
  · have eq : advance (a,s)=((3*a+1)/2,(3*s)/2) := by
      simp [advance,shortcutStep,Nat.even_iff,h]
    rw [eq]
    have left : ((3*a+1)/2)%3=2 := by omega
    have right : ((3*s)/2)%3=0 := by omega
    simp only [inverse,left,right,and_self,ite_true,List.mem_cons,List.not_mem_nil,or_false]
    right
    congr 1 <;> omega

private def inverseRun (limit : ℕ) : ℕ → Ray → List Ray
  | 0, r => if r.2≤limit then [r] else []
  | n+1, r =>
    if r.2*2^(n+1)≤limit*3^(n+1) then
      (inverse r).flatMap (inverseRun limit n)
    else []

private theorem complete {n p r limit} (run : Forced n p r) (small : p.2≤limit) :
    p ∈ inverseRun limit n r := by
  induction run with
  | zero p => simp [inverseRun,small]
  | @step n p r prev even ih =>
    have possible := (factor (.step prev even)).trans (Nat.mul_le_mul_right (3^(n+1)) small)
    simp only [inverseRun,ite_eq_left possible,List.mem_flatMap]
    exact ⟨r,inverse_step even,ih small⟩

def Relaxed (p : Ray) : Prop :=
  p≠caller ∧ 0<p.1 ∧ 0<p.2 ∧ 60831*p.1<81000*caller.1 ∧ p.2≤cap ∧
    p.1%9=1 ∧ p.2%9=0

instance (p : Ray) : Decidable (Relaxed p) := by unfold Relaxed; infer_instance

private def gateCandidates (x : Ray) : List Ray :=
  x :: (if (x.1+1)%9=0 ∧ x.2%9=0 then [((x.1+1)/9,x.2/9)] else [])

private theorem unupper (p : Ray) (live : Relaxed p) : p ∈ gateCandidates (upper p) := by
  obtain ⟨a,s⟩ := p
  have pos := live.2.1
  unfold gateCandidates upper
  dsimp only at pos ⊢
  have phase : ((9*a-1)+1)%9=0 ∧ (9*s)%9=0 := by constructor <;> omega
  rw [ite_eq_left phase]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  right
  congr 1 <;> omega

private def chart (j i : ℕ) : List Ray :=
  (inverseRun (9*cap) i (advance^[j] (upper caller))).flatMap gateCandidates

private def exceptional : List Ray := [(451621,531441),(1605763,1889568)]

private def checked (j i : ℕ) : Bool :=
  (chart j i).all (fun p => decide (Relaxed p → p ∈ exceptional))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem census : (List.range 14).all
    (fun j => (List.range 25).all (checked j)) = true := by
  decide +kernel

private theorem checked_contact {p x : Ray} {j i : ℕ} (hit : Relaxed p)
    (h : Forced i x (advance^[j] (upper caller))) (small : x.2≤9*cap)
    (gate : p∈gateCandidates x) (hj : j≤13) (hi : i≤24) :
    p∈exceptional := by
  have verified := List.all_eq_true.mp
    (List.all_eq_true.mp census j (List.mem_range.mpr (by omega))) i
      (List.mem_range.mpr (by omega))
  have mem : p ∈ chart j i := List.mem_flatMap.mpr ⟨x,complete h small,gate⟩
  exact (of_decide_eq_true (List.all_eq_true.mp verified p mem)) hit

/-- The entire first-gate search has only these two non-Bottom candidates.
The two contact orientations may use independent forced clocks. -/
theorem first_gate {p : Ray} {i j : ℕ} (hit : Relaxed p) (hi : i≤24) (hj : j≤13)
    (meet : Forced i p (advance^[j] (upper caller)) ∨
      Forced i (upper p) (advance^[j] (upper caller))) :
    p=(451621,531441) ∨ p=(1605763,1889568) := by
  have small := hit.2.2.2.2.1
  have result : p∈exceptional := by
    rcases meet with lo | up
    · exact checked_contact hit lo (small.trans (by decide)) (List.mem_cons_self ..) hj hi
    · exact checked_contact hit up (Nat.mul_le_mul_left 9 small) (unupper p hit) hj hi
  simpa [exceptional] using result

def value (p : Ray) (q : ℕ) : ℕ := p.1+p.2*q

private theorem half_scale {p : Ray} {n : ℕ} (h : (2:ℕ)^(n+1)∣p.2) :
    (2:ℕ)^n∣(advance p).2 := by
  obtain ⟨w, eq⟩ := h
  have sf : p.2=2*(2^n*w) := by rw [eq,pow_succ]; ac_rfl
  unfold advance
  dsimp only
  rw [sf]
  split
  · rw [Nat.mul_div_cancel_left _ (by decide : 0<(2:ℕ))]
    exact dvd_mul_right _ _
  · rw [show 3*(2*(2^n*w))=2*(2^n*(3*w)) by ac_rfl,
      Nat.mul_div_cancel_left _ (by decide : 0<(2:ℕ))]
    exact dvd_mul_right _ _

private theorem forced_aux (n k : ℕ) (p : Ray) (d : (2:ℕ)^(n+k)∣p.2) :
    Forced n p (advance^[n] p) ∧ (2:ℕ)^k∣(advance^[n] p).2 := by
  induction n generalizing k with
  | zero =>
    exact ⟨.zero p,by simpa only [Nat.zero_add,iterate_zero,id_eq] using d⟩
  | succ n ih =>
    have expn : n+(k+1)=n+1+k := by omega
    obtain ⟨run,tail⟩ := ih (k+1) (expn ▸ d)
    have even : 2∣(advance^[n] p).2 :=
      (show (2:ℕ)^1∣2^(k+1) by exact pow_dvd_pow 2 (by omega)).trans tail
    rw [iterate_succ_apply']
    exact ⟨.step run even,half_scale tail⟩

theorem forced_of_dvd {n : ℕ} {p : Ray} (d : (2:ℕ)^n∣p.2) :
    Forced n p (advance^[n] p) := (forced_aux n 0 p d).1

private theorem affine_step {p : Ray} (h : 2∣p.2) (q : ℕ) :
    shortcutStep (value p q)=value (advance p) q := by
  obtain ⟨w,hw⟩ := h
  have start : value p q = p.1+2^1*(w*q) := by unfold value; rw [hw]; ring
  have step : shortcutStep (value p q) =
      shortcutStep p.1+shortcutSlope 1 p.1*(w*q) := by
    simpa only [iterate_one] using
      (show shortcutStep^[1] (value p q)=shortcutStep^[1] p.1+shortcutSlope 1 p.1*(w*q) by
        rw [start,shortcutIterate_add_pow])
  rw [step]
  unfold value advance
  simp only [shortcutSlope,Nat.even_iff,Nat.mul_one,hw]
  split
  · rw [Nat.mul_div_cancel_left _ (by decide : 0<(2:ℕ))]
    simp_all
  · rw [show 3*(2*w)=2*(3*w) by ring,Nat.mul_div_cancel_left _ (by decide : 0<(2:ℕ))]
    simp_all only
    ring

theorem forced_values {n p r} (run : Forced n p r) (q : ℕ) :
    shortcutStep^[n] (value p q)=value r q := by
  induction run with
  | zero p => rfl
  | step h even ih => rw [iterate_succ_apply', ih, affine_step even]

/-- This form of the certificate accepts actual fixed-clock equalities on
the two affine rays, with the clocks within their forced parity horizons. -/
theorem uniform_first_gate {p x : Ray} {i j : ℕ} (hit : Relaxed p) (hj : j≤13)
    (side : x=p ∨ x=upper p) (hd : (2:ℕ)^i∣x.2)
    (meet : ∀ q, shortcutStep^[i] (value x q)=shortcutStep^[j] (value (upper caller) q)) :
    p=(451621,531441) ∨ p=(1605763,1889568) := by
  have sp := hit.2.2.2.2.1
  have xp : 0<x.2 := by rcases side with rfl|rfl <;> simp_all [upper, Relaxed]
  have xs : x.2≤9*cap := by
    rcases side with rfl|rfl
    · exact sp.trans (by decide)
    · exact Nat.mul_le_mul_left 9 sp
  have hi : i≤24 := by
    by_contra! high
    have expn : 25 ≤ i := by omega
    have b := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) expn).trans
      ((Nat.le_of_dvd xp hd).trans xs)
    exact (by decide : ¬(2:ℕ)^25≤9*cap) b
  have ydiv : (2:ℕ)^j ∣ (upper caller).2 :=
    (pow_dvd_pow 2 hj).trans (by decide : (2:ℕ)^13∣(upper caller).2)
  have lo := forced_of_dvd hd
  have up := forced_of_dvd ydiv
  have at0 := meet 0
  have at1 := meet 1
  rw [forced_values lo,forced_values up] at at0 at1
  have terminal : advance^[i] x=advance^[j] (upper caller) := by
    apply Prod.ext
    · simpa only [value,Nat.mul_zero,Nat.add_zero] using at0
    · simp only [value,Nat.mul_zero,Nat.add_zero] at at0
      simp only [value,Nat.mul_one,at0] at at1
      exact Nat.add_left_cancel at1
  rw [terminal] at lo
  exact first_gate hit hi hj (by rcases side with rfl|rfl; exact .inl lo; exact .inr lo)

/-- No Bottom helper fits even the relaxed wallet test on the full phase. -/
theorem no_bottom_first_gate {p x : Ray} {i j : ℕ} (hit : Relaxed p) (hj : j≤13)
    (side : x=p ∨ x=upper p) (hd : (2:ℕ)^i∣x.2)
    (meet : ∀ q, shortcutStep^[i] (value x q)=shortcutStep^[j] (value (upper caller) q)) :
    ¬(p.1%288=244 ∨ p.1%144=91 ∨ p.1%288=82) := by
  rcases uniform_first_gate hit hj side hd meet with rfl|rfl <;> decide

private def directCheck (i j : ℕ) : Bool :=
  decide (advance^[i] caller ≠ advance^[j] (upper caller))

theorem direct_census :
    (List.range 14).all (fun i => (List.range 14).all (directCheck i))=true := by
  decide +kernel

theorem no_direct_forced {i j : ℕ} (hi : i≤13) (hj : j≤13) :
    advance^[i] caller ≠ advance^[j] (upper caller) :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp direct_census i (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega)))

#print axioms census
#print axioms first_gate
#print axioms uniform_first_gate
#print axioms no_bottom_first_gate

end CollatzConjecture.Row224Phase22FirstGate

namespace CollatzConjecture.FixedClockAffineRigidity

open Function
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

private theorem slope_odd (i x : ℕ) : Odd (shortcutSlope i x) := by
  induction i generalizing x with
  | zero => simp [shortcutSlope]
  | succ i ih =>
    rw [shortcutSlope]
    split
    · simpa using ih (shortcutStep x)
    · exact (by decide : Odd (3:ℕ)).mul (ih (shortcutStep x))

private theorem slope_le (i x : ℕ) : shortcutSlope i x ≤ 3^i := by
  induction i generalizing x with
  | zero => simp [shortcutSlope]
  | succ i ih =>
    rw [shortcutSlope,pow_succ']
    split
    · simpa only [one_mul] using (ih (shortcutStep x)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0<3))
    · exact Nat.mul_le_mul_left _ (ih (shortcutStep x))

private theorem slope_shift (p m i N q : ℕ) (hi : i≤N) :
    shortcutStep^[i] (p+m*(q+2^N)) = shortcutStep^[i] (p+m*q) +
      shortcutSlope i (p+m*q)*(m*2^(N-i)) := by
  have eq : p+m*(q+2^N)=(p+m*q)+2^i*(m*2^(N-i)) := by
    rw [show 2^i*(m*2^(N-i))=m*(2^i*2^(N-i)) by ring,
      ←pow_add,Nat.add_sub_of_le hi]
    ring
  rw [eq,shortcutIterate_add_pow]

private theorem compareSlopes {p m r n i j N : ℕ}
    (hi : i≤N) (hj : j≤N)
    (hit : ∀ q, shortcutStep^[i] (p+m*q)=shortcutStep^[j] (r+n*q)) (q : ℕ) :
    shortcutSlope i (p+m*q)*(m*2^(N-i)) =
      shortcutSlope j (r+n*q)*(n*2^(N-j)) := by
  have h := hit (q+2^N)
  rw [slope_shift p m i N q hi,slope_shift r n j N q hj,hit q] at h
  exact Nat.add_left_cancel h

private theorem clock_le {p m r n i j : ℕ} (hm : Odd n)
    (hit : ∀ q, shortcutStep^[i] (p+m*q)=shortcutStep^[j] (r+n*q)) : j ≤ i := by
  by_contra! lt
  have e := compareSlopes lt.le (le_refl j) hit 0
  simp only [Nat.sub_self,pow_zero,mul_one] at e
  have ev : Even (shortcutSlope i (p+m*0)*(m*2^(j-i))) := by
    have div : 2 ∣ (2:ℕ)^(j-i) := dvd_pow_self 2 (by omega)
    exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right div m) _)
  have od : Odd (shortcutSlope j (r+n*0)*n) := (slope_odd _ _).mul hm
  rw [e] at ev
  obtain ⟨x,hx⟩ := ev
  obtain ⟨y,hy⟩ := od
  omega

private theorem oddBlockSlope (i u : ℕ) (pu : 0<u) :
    shortcutSlope i (2^i*u-1)=3^i := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    have pos : 0<2^i*u := Nat.mul_pos (Nat.two_pow_pos _) pu
    have e : 2^(i+1)*u=2*(2^i*u) := by rw [pow_succ]; ring
    have f : 2^i*(3*u)=3*(2^i*u) := by ring
    have odd : ¬Even (2^(i+1)*u-1) := by rw [e,Nat.even_iff]; omega
    have step : shortcutStep (2^(i+1)*u-1)=2^i*(3*u)-1 := by
      rw [shortcutStep,ite_eq_right odd,e,f]
      omega
    rw [shortcutSlope,ite_eq_right odd,step,ih _ (by omega),pow_succ']

private theorem evenBlockSlope (i u : ℕ) :
    shortcutSlope i (2^i*u)=1 := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ,show 2^i*2*u=2*(2^i*u) by ring]
    have ev : Even (2*(2^i*u)) := ⟨2^i*u,by ring⟩
    simp [shortcutSlope,shortcutStep,ev,ih u]

private theorem noOdd {i x : ℕ} (h : shortcutSlope i x=1) :
    2^i*shortcutStep^[i] x=x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [shortcutSlope] at h
    split at h
    · rename_i ev
      obtain ⟨y,rfl⟩ := ev
      have atY : shortcutStep (y+y)=y := by simp [shortcutStep,show Even (y+y) from ⟨y,rfl⟩]; omega
      rw [atY,one_mul] at h
      rw [pow_succ',iterate_succ_apply,atY, Nat.mul_assoc,ih h]
      omega
    · omega

private theorem divisibleAddress (p m i : ℕ) (hm : Odd m) :
    ∃ q, 2^i ∣ p+m*q := by
  obtain ⟨q,_,pick⟩ := linear_class (p:=2^i) (a:=m) (b:=p) (t:=0)
    (Nat.two_pow_pos _) (hm.coprime_two_left.pow_left _)
  exact ⟨q,Nat.modEq_zero_iff_dvd.mp ((pick q).mpr (Nat.ModEq.refl _))⟩

private theorem slope_le_of_sameClock {p m r n i : ℕ} (hm : Odd m)
    (hit : ∀ q, shortcutStep^[i] (p+m*q)=shortcutStep^[i] (r+n*q)) : m≤n := by
  obtain ⟨q,div⟩ := divisibleAddress (p+1) m i hm
  have div' : 2^i∣p+m*q+1 := by simpa only [Nat.add_right_comm p 1] using div
  obtain ⟨u,eq⟩ := div'
  have pu : 0<u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at eq
    omega
  have x : p+m*q=2^i*u-1 := by omega
  have e := compareSlopes (le_refl i) (le_refl i) hit q
  simp only [Nat.sub_self,pow_zero,mul_one] at e
  rw [x,oddBlockSlope i u pu] at e
  apply Nat.le_of_mul_le_mul_left (c:=3^i) _ (by positivity)
  rw [e]
  exact Nat.mul_le_mul_right _ (slope_le _ _)

theorem sameClock {p m r n i : ℕ} (hm : Odd m) (hn : Odd n)
    (hit : ∀ q, shortcutStep^[i] (p+m*q)=shortcutStep^[i] (r+n*q)) :
    m=n ∧ p=r := by
  have eq := Nat.le_antisymm (slope_le_of_sameClock hm hit)
    (slope_le_of_sameClock hn (fun q => (hit q).symm))
  subst n
  refine ⟨rfl,?_⟩
  obtain ⟨q,u,form⟩ := divisibleAddress p m i hm
  have one : shortcutSlope i (p+m*q)=1 := by rw [form,evenBlockSlope]
  have same :=  compareSlopes (le_refl i) (le_refl i) hit q
  simp only [Nat.sub_self,pow_zero,mul_one,one,one_mul] at same
  have mp : 0 < m := by obtain ⟨a,ha⟩:=hm; omega
  have two : shortcutSlope i (r+m*q)=1 :=
    Nat.eq_of_mul_eq_mul_right mp (by simpa only [one_mul] using same.symm)
  have result := congrArg (fun x : ℕ => 2^i*x) (hit q)
  rw [noOdd one,noOdd two] at result
  omega

theorem rigid {p m r n i j : ℕ} (hm : Odd m) (hn : Odd n)
    (hit : ∀ q, shortcutStep^[i] (p+m*q)=shortcutStep^[j] (r+n*q)) :
    i=j ∧ m=n ∧ p=r := by
  have clocks := Nat.le_antisymm (clock_le hm (fun q => (hit q).symm)) (clock_le hn hit)
  subst j
  exact ⟨rfl,sameClock hm hn hit⟩

#print axioms rigid

open Row224Phase22FirstGate (Ray advance value forced_of_dvd forced_values)

private theorem value_injective {p r : Ray} (eq : ∀ q, value p q=value r q) : p=r := by
  have base := eq 0
  have step := eq 1
  simp only [value,Nat.mul_zero,Nat.add_zero] at base
  simp only [value,Nat.mul_one,base] at step
  exact Prod.ext base (Nat.add_left_cancel step)

private theorem oddAtHorizon {p : Ray} {a m : ℕ}
    (shape : p.2=2^a*m) (odd : Odd m) : Odd (advance^[a] p).2 := by
  have d : (2:ℕ)^a∣p.2 := ⟨m,shape⟩
  have run := forced_of_dvd d
  have h0 := forced_values run 0
  have h1 := forced_values run 1
  simp only [value,Nat.mul_zero,Nat.add_zero] at h0
  simp only [value,Nat.mul_one,shape,shortcutIterate_add_pow,h0] at h1
  have slope := Nat.add_left_cancel h1
  rw [←slope]
  exact (slope_odd _ _).mul odd

/-- A uniform fixed-clock equality already occurs within each affine ray's
forced parity horizon, even if the supplied clocks are larger. -/
theorem forced_horizons {p r : Ray} {i j : ℕ} (pPos : 0<p.2) (rPos : 0<r.2)
    (meet : ∀ q, shortcutStep^[i] (value p q)=shortcutStep^[j] (value r q)) :
    ∃ a b, a ≤ i ∧ b ≤ j ∧ (2:ℕ)^a∣p.2 ∧ (2:ℕ)^b∣r.2 ∧
      advance^[a] p=advance^[b] r := by
  obtain ⟨a,m,om,ps⟩ := Nat.exists_eq_two_pow_mul_odd pPos.ne'
  obtain ⟨b,n,oddn,rs⟩ := Nat.exists_eq_two_pow_mul_odd rPos.ne'
  let a' := min i a
  let b' := min j b
  have ai : a' ≤ i := min_le_left ..
  have bj : b' ≤ j := min_le_left ..
  have da : (2:ℕ)^a'∣p.2 :=
    (pow_dvd_pow 2 (min_le_right i a)).trans ⟨m,ps⟩
  have db : (2:ℕ)^b'∣r.2 :=
    (pow_dvd_pow 2 (min_le_right j b)).trans ⟨n,rs⟩
  let x := advance^[a'] p
  let y := advance^[b'] r
  have tail : ∀ q, shortcutStep^[i-a'] (value x q)=shortcutStep^[j-b'] (value y q) := by
    intro q
    have h := meet q
    conv_lhs at h => rw [show i=(i-a')+a' by omega,iterate_add_apply,
      forced_values (forced_of_dvd da)]
    conv_rhs at h => rw [show j=(j-b')+b' by omega,iterate_add_apply,
      forced_values (forced_of_dvd db)]
    exact h
  refine ⟨a',b',ai,bj,da,db,?_⟩
  change x=y
  by_cases hi : i≤a <;> by_cases hj : j≤b
  · have e : i-a'=0 := by dsimp only [a']; rw [min_eq_left hi,Nat.sub_self]
    have f : j-b'=0 := by dsimp only [b']; rw [min_eq_left hj,Nat.sub_self]
    exact value_injective (by simpa only [e,f,iterate_zero,id_eq] using tail)
  · have ox : i-a'=0 := by dsimp only [a']; rw [min_eq_left hi,Nat.sub_self]
    have yo : Odd y.2 := by dsimp only [y,b']; rw [min_eq_right (by omega)]; exact oddAtHorizon rs oddn
    have bad := clock_le yo tail
    have eq : b'=b := min_eq_right (by omega)
    omega
  · have oy : j-b'=0 := by dsimp only [b']; rw [min_eq_left hj,Nat.sub_self]
    have xo : Odd x.2 := by dsimp only [x,a']; rw [min_eq_right (by omega)]; exact oddAtHorizon ps om
    have bad := clock_le xo (fun q => (tail q).symm)
    have eq : a'=a := min_eq_right (by omega)
    omega
  · have xo : Odd x.2 := by dsimp only [x,a']; rw [min_eq_right (by omega)]; exact oddAtHorizon ps om
    have yo : Odd y.2 := by dsimp only [y,b']; rw [min_eq_right (by omega)]; exact oddAtHorizon rs oddn
    obtain ⟨_,slope,base⟩ := rigid xo yo tail
    exact Prod.ext base slope

#print axioms forced_horizons

end CollatzConjecture.FixedClockAffineRigidity

namespace CollatzConjecture.Row224Phase22WalletObstruction

open Function TriplingNineStackedThree Row224Phase22FirstGate
open FixedClockAffineRigidity (forced_horizons)
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

noncomputable abbrev W := ThreeLow224RankWindow.W 1

private theorem rank_floor (b : ℕ) : b ≤ rank b := by
  have positive : 0<weight (tier b) := by unfold tier; split_ifs <;> decide
  unfold rank
  split
  · exact Nat.le_mul_of_pos_left _ positive
  · exact (Nat.le_mul_of_pos_left b (by decide : 0<(152:ℕ))).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<weight 5))

private theorem extended_floor (b : ℕ) : 81*b ≤ ThreeExtendedSkipRank.W b := by
  unfold ThreeExtendedSkipRank.W
  split
  · exact (Nat.mul_le_mul_right b (by decide : 81≤2097152)).trans
      (Nat.mul_le_mul_left _ (rank_floor b))
  · split
    · exact (Nat.mul_le_mul_right b (by decide : 81≤16384)).trans
        (Nat.mul_le_mul_left _ (rank_floor b))
    · have fee : 81≤residueMultiplier b := by unfold residueMultiplier weight224; split_ifs <;> decide
      exact (Nat.mul_le_mul_right b fee).trans (Nat.mul_le_mul_left _ (rank_floor b))

theorem wallet_floor (b : ℕ) : 60831*b ≤ W b := by
  have scaled := Nat.mul_le_mul_left 1000 (extended_floor b)
  rw [← Nat.mul_assoc] at scaled
  have weak := (Nat.mul_le_mul_right b (by decide : 60831≤1000*81)).trans scaled
  unfold W ThreeLow224RankWindow.W
  split
  · exact le_rfl
  · split
    · exact weak
    · simpa only [Nat.mul_one] using weak

private theorem wallet_nonbottom (b : ℕ) (h : ¬Bottom b) :
    2097152000*b ≤ W b := by
  have no224 : b%288≠244 := fun row => h (.inl row)
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (fun bad => no224 bad.1)]
  split <;> rw [ThreeExtendedSkipRank.W,ite_eq_left (.inl h)] <;>
    simpa only [Nat.mul_one,←Nat.mul_assoc] using Nat.mul_le_mul_left 2097152000 (rank_floor b)

theorem caller_price (q : ℕ) : W (value caller q)=81000*value caller q := by
  let k := 5873+6912*q
  have form : value caller q=244+288*k := by dsimp only [value, caller, k]; omega
  have no19 : ¬2^19∣56+72*k := by
    rintro ⟨w,eq⟩
    dsimp only [k] at eq
    omega
  have no39 := fun d => no19 ((by decide : (2:ℕ)^19∣2^39).trans d)
  have phase : k%12≠9 := by dsimp only [k]; omega
  unfold W
  rw [form,scaled224 1 _ no39,low224 _ no19,residueRank_224,ite_eq_right phase,
    Nat.mul_one,←Nat.mul_assoc]

private theorem relaxed_of_price {p : Ray} (pos : 0<p.1) (slope : 0<p.2)
    (adm : ∀ q, value p q%9=1)
    (small : ∀ q, W (value p q)<W (value caller q)) :
    Relaxed p := by
  have different : p≠caller := by intro e; subst p; exact (small 0).false
  have cost (q : ℕ) : 60831*value p q<81000*value caller q :=
    (wallet_floor _).trans_lt (caller_price q ▸ small q)
  have base : 60831*p.1<81000*caller.1 := by simpa only [value,Nat.mul_zero,Nat.add_zero] using cost 0
  have stride : p.2≤cap := by
    have atQ := cost 137025108001
    unfold value at atQ
    rw [Nat.mul_add,←Nat.mul_assoc,show 60831*p.2*137025108001=
      (60831*137025108001)*p.2 by ac_rfl] at atQ
    norm_num [caller,cap] at atQ ⊢
    omega
  have am := adm 0
  have am' := adm 1
  simp only [value,Nat.mul_zero,Nat.add_zero] at am
  simp only [value,Nat.mul_one] at am'
  rw [Nat.add_mod,am] at am'
  exact ⟨different,pos,slope,base,stride,am,by omega⟩

private theorem limit_clock {i : ℕ} (div : (2:ℕ)^i∣(upper caller).2) : i≤13 := by
  by_contra! bad
  have e : 14 ≤ i := by omega
  exact (by decide : ¬ (2:ℕ)^14∣(upper caller).2) ((pow_dvd_pow 2 e).trans div)

private theorem limit_lower {i : ℕ} (div : (2:ℕ)^i∣caller.2) : i≤13 :=
  limit_clock (div.trans (by decide : caller.2∣(upper caller).2))

private theorem slope_positive (n a : ℕ) : 0<shortcutSlope n a := by
  induction n generalizing a with
  | zero => simp [shortcutSlope]
  | succ j ih => unfold shortcutSlope; split <;> exact Nat.mul_pos (by decide) (ih _)

/-- No two fixed clocks give an ordinary meeting on the entire phase. -/
theorem no_direct (i j : ℕ) :
    ¬∀ q, shortcutStep^[i] (value caller q)=shortcutStep^[j] (value (upper caller) q) := by
  intro h
  obtain ⟨a,b,_,_,da,db,e⟩ := forced_horizons (by decide : 0<caller.2)
    (by decide : 0<(upper caller).2) h
  exact no_direct_forced (limit_lower da) (limit_clock db) e

/-- No positive, uniformly admitted affine helper under the actual wallet
can be the first gate on this whole phase, even for unrestricted fixed clocks. -/
theorem no_affordable_gate {p x : Ray} (pos : 0<p.1)
    (adm : ∀ q, value p q%9=1)
    (small : ∀ q, W (value p q)<W (value caller q))
    (side : x=p ∨ x=upper p) (i j : ℕ) :
    ¬∀ q, shortcutStep^[i] (value x q)=shortcutStep^[j] (value (upper caller) q) := by
  intro hit
  have slopePos : 0<p.2 := by
    by_contra! zero
    have z : p.2=0 := by omega
    have xz : x.2=0 := by rcases side with rfl|rfl <;> simp [upper,z]
    have fixed : value x (2^j)=value x 0 := by simp [value,xz]
    have first := hit (2^j)
    rw [fixed] at first
    have eq := first.symm.trans (hit 0)
    simp only [value,Nat.mul_zero,Nat.add_zero] at eq
    rw [show (upper caller).1+(upper caller).2*2^j=
      (upper caller).1+2^j*(upper caller).2 by ring,shortcutIterate_add_pow] at eq
    have extra : 0<shortcutSlope j (upper caller).1*(upper caller).2 :=
      Nat.mul_pos (slope_positive _ _) (by decide)
    omega
  have xp : 0<x.2 := by
    rcases side with rfl|rfl
    · exact slopePos
    · exact Nat.mul_pos (by decide) slopePos
  have relaxed := relaxed_of_price pos slopePos adm small
  obtain ⟨a,b,_,_,da,db,eq⟩ := forced_horizons xp (by decide : 0<(upper caller).2) hit
  have contact (q : ℕ) :
      shortcutStep^[a] (value x q)=shortcutStep^[b] (value (upper caller) q) := by
    rw [forced_values (forced_of_dvd da),forced_values (forced_of_dvd db),eq]
  have notBottom := no_bottom_first_gate relaxed (limit_clock db) side da contact
  have actual := small 0
  rw [caller_price] at actual
  simp only [value,Nat.mul_zero,Nat.add_zero] at actual
  have he := wallet_nonbottom p.1 notBottom
  rcases uniform_first_gate relaxed (limit_clock db) side da contact with rfl|rfl
  · exact (by decide : ¬2097152000*451621 < 81000*caller.1) (he.trans_lt actual)
  · exact (by decide : ¬2097152000*1605763 < 81000*caller.1) (he.trans_lt actual)

#print axioms wallet_floor
#print axioms no_direct
#print axioms no_affordable_gate

end CollatzConjecture.Row224Phase22WalletObstruction
