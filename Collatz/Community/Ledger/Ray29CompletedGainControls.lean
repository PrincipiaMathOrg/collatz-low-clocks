-- Ported verbatim from findings note n-80a4f72b9b (kelvinleung, SHA-256
-- 9bc07f1c33cca3afd9557cc62c0a8034a10f6b4b4f2ca91413ea51a8cf52ca33);
-- only the import is repointed at the landed Community module and the
-- trailing diagnostic print lines are removed.
-- `Connection to Collatz:` completed_controls_arbitrarily_long and
-- actual_lower_ray_controls certify all-clock incoming gain control on
-- completed ray-29 orbits, serving noDivergentOrbit/noNontrivialCycle
-- through the ray29 first-failure equivalence.  Unproved link: the literal
-- 1721-step physical section certificate (lean-4e531b4d4fb7), kept here as
-- the explicit hypothesis `section_` of actual_lower_ray_controls.
import Collatz.Community.Ledger.Ray29ComponentCritical

namespace CollatzConjecture.Ray29ComponentCritical

open Function

def Hits (x : ℕ) : Prop := ∃ t, (step^[t]) x=1

noncomputable def hitTime (x : ℕ) : ℕ := by
  classical
  exact if h : Hits x then Nat.find h else 0

noncomputable def completedScore (x : ℕ) : ℝ :=
  (2:ℝ)^hitTime x / (3:ℝ)^odds (hitTime x) x

private theorem completedScore_positive (x : ℕ) : 0<completedScore x := by
  unfold completedScore
  positivity

private theorem hitTime_hits {x : ℕ} (h : Hits x) : (step^[hitTime x]) x=1 := by
  simp only [hitTime,h,dite_true]
  exact Nat.find_spec h

private theorem hitTime_le {x t : ℕ} (atTime : (step^[t]) x=1) : hitTime x≤t := by
  have h : Hits x := ⟨t,atTime⟩
  simp only [hitTime,h,dite_true]
  exact Nat.find_min' h atTime

private theorem completedScore_lower {x : ℕ} (h : Hits x) : (x:ℝ)≤completedScore x := by
  have bound := scaled_lower x (hitTime x)
  rw [hitTime_hits h, Nat.mul_one] at bound
  unfold completedScore
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  exact_mod_cast bound

private theorem iter_small {x : ℕ} (small : x≤2) (k : ℕ) : (step^[k]) x≤2 := by
  induction k with
  | zero => exact small
  | succ k ih =>
    rw [iterate_succ_apply']
    generalize (step^[k]) x = u at ih ⊢
    interval_cases u <;> decide

private theorem odds_add (a b x : ℕ) :
    odds (a+b) x = odds a x + odds b ((step^[a]) x) := by
  induction a generalizing x with
  | zero => simp [odds]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,odds,ih,odds,iterate_succ_apply,Nat.add_assoc]

private theorem completedScore_scales {x y k : ℕ} (hit : (step^[k]) x=y) (large : 2<y)
    (h : Hits y) : completedScore x = ((2:ℝ)^k/(3:ℝ)^odds k x)*completedScore y := by
  have contact : (step^[hitTime y+k]) x=1 := by rw [iterate_add_apply,hit,hitTime_hits h]
  have eq : hitTime x=k+hitTime y := by
    have upper : hitTime x≤hitTime y+k := hitTime_le contact
    have reaches : Hits x := ⟨_,contact⟩
    have endTime := hitTime_hits reaches
    by_cases early : hitTime x≤k
    · have small : (step^[k-hitTime x]) 1≤2 := iter_small (by decide) _
      have same : k-hitTime x+hitTime x=k := by omega
      rw [← endTime,← iterate_add_apply,same,hit] at small
      omega
    · have endTail : (step^[hitTime x-k]) y=1 := by
        rw [← hit,← iterate_add_apply,show hitTime x-k+k=hitTime x by omega,endTime]
      have := hitTime_le endTail
      omega
  unfold completedScore
  rw [eq,odds_add,hit,pow_add,pow_add]
  ring

private theorem iterate_at_most_double (x k : ℕ) : (step^[k]) x≤2^k*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    have point (z : ℕ) : step z≤2*z := by unfold step; split <;> omega
    calc
      _ ≤ 2*((step^[k]) x) := point _
      _ ≤ 2*(2^k*x) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

/-- Any successful unit that visits height `M` with a sufficiently small
completion score supplies a successful control passing every incoming gain
comparison, simultaneously at all forward clocks up to `L`. -/
theorem completed_lookahead_control {M L anchor : ℕ} (high : 2<M) (lookahead : 0<L)
    (anchorPos : 0<anchor) (anchorUnit : Unit anchor) (anchorHits : Hits anchor)
    (anchorLarge : ∃ k, M≤(step^[k]) anchor)
    (anchorScore : completedScore anchor < (M:ℝ)/2^L) :
    ∃ y, 2<y ∧ y%2=1 ∧ Unit y ∧ Hits y ∧
      ∀ s≤L, (2^s≤3^odds s y) ∧
        ∀ u q, 0<u → Unit u → (step^[q]) u=(step^[s]) y →
          2^s*3^odds q u≤2^q*3^odds s y := by
  classical
  let qualifying := fun x : ℕ => 0<x ∧ Unit x ∧ Hits x ∧ ∃ k, M≤(step^[k]) x
  have anchorIn : qualifying anchor := ⟨anchorPos,anchorUnit,anchorHits,anchorLarge⟩
  obtain ⟨B,big⟩ := exists_nat_gt (completedScore anchor)
  let pool := (Finset.range (B+1)).filter qualifying
  have inPool : anchor∈pool := by
    have below : anchor<B := by exact_mod_cast (completedScore_lower anchorHits).trans_lt big
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),anchorIn⟩
  obtain ⟨y,hy,smallMin⟩ := Finset.exists_min_image pool completedScore ⟨anchor,inPool⟩
  obtain ⟨_,yIn⟩ := Finset.mem_filter.mp hy
  obtain ⟨yPos,yUnit,yHits,arrival,arrives⟩ := yIn
  have minimum : ∀ x, qualifying x → completedScore y≤completedScore x := by
    intro x mem
    by_cases inside : x≤B
    · exact smallMin x (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),mem⟩)
    · have enough : (B:ℝ)≤x := by exact_mod_cast (show B≤x by omega)
      exact (smallMin anchor inPool).trans (big.le.trans (enough.trans (completedScore_lower mem.2.2.1)))
  have yBelow : (y:ℝ) < (M:ℝ)/2^L :=
    (completedScore_lower yHits).trans_lt ((minimum anchor anchorIn).trans_lt anchorScore)
  have scaled : 2^L*y<M := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ)<2^L)).mp yBelow
    rw [mul_comm] at this
    exact_mod_cast this
  have firstLater : L<arrival := by
    by_contra! early
    have capped : (step^[arrival]) y≤2^L*y :=
       (iterate_at_most_double _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) early))
    omega
  have yBig : 2<y := by
    by_contra! small
    have cannot := iter_small small arrival
    omega
  have forward {s : ℕ} (limit : s≤L) : qualifying ((step^[s]) y) := by
    refine ⟨iterate_positive yPos _,iterate_unit yUnit _,?_,?_⟩
    · refine ⟨hitTime y-s,?_⟩
      have early : s≤hitTime y := by
        by_contra! late
        have residual := iter_small (show 1≤2 by decide) (arrival-hitTime y)
        rw [← hitTime_hits yHits,← iterate_add_apply,show arrival-hitTime y+hitTime y=arrival by omega] at residual
        omega
      rw [← iterate_add_apply,show hitTime y-s+s=hitTime y by omega,hitTime_hits yHits]
    · refine ⟨arrival-s,?_⟩
      rw [← iterate_add_apply,show arrival-s+s=arrival by omega]
      exact arrives
  have core (s : ℕ) (limit : s≤L) :
      (2^s≤3^odds s y) ∧ ∀ u q, 0<u → Unit u → (step^[q]) u=(step^[s]) y →
        2^s*3^odds q u≤2^q*3^odds s y := by
    let z := (step^[s]) y
    have zIn : qualifying z := forward limit
    have zBig : 2<z := by
      obtain ⟨j,hit⟩ := zIn.2.2.2
      by_contra! small
      have cannot := iter_small small j
      omega
    have relation := completedScore_scales (show (step^[s]) y=z from rfl) zBig zIn.2.2.1
    have mz := minimum z zIn
    rw [relation] at mz
    have zScore := completedScore_positive z
    have small := le_of_mul_le_mul_right (show _≤1*completedScore z by simpa using mz) zScore
    constructor
    · exact_mod_cast (div_le_one (by positivity : (0:ℝ)<3^odds s y)).mp small
    · intro u q uPos uUnit hit
      change (step^[q]) u=z at hit
      have uIn : qualifying u := by
        refine ⟨uPos,uUnit,⟨hitTime z+q,?_⟩,?_⟩
        · rw [iterate_add_apply,hit,hitTime_hits zIn.2.2.1]
        · obtain ⟨k,hk⟩ := zIn.2.2.2
          exact ⟨k+q,by rw [iterate_add_apply,hit]; exact hk⟩
      have m := minimum u uIn
      rw [relation,completedScore_scales hit zBig zIn.2.2.1] at m
      have divided := le_of_mul_le_mul_right m zScore
      exact_mod_cast (div_le_div_iff₀ (by positivity : (0:ℝ)<3^odds s y)
        (by positivity : (0:ℝ)<3^odds q u)).mp divided
  have yOdd : y%2=1 := by
    by_contra notOdd
    have even : y%2=0 := by omega
    have one := (core 1 lookahead).1
    norm_num [odds,even] at one
  exact ⟨y,yBig,yOdd,yUnit,yHits,core⟩

/-- The exact bound proposed for a first-failure component also holds at every
observed time of a completed control, against every incoming clock. -/
theorem gain_control_at_physical_contact {B y s u q : ℕ}
    (contactSize : 3^42*B<2^1721*y) (gain : 2^s*3^odds q u≤2^q*3^odds s y) :
    3^(42+odds q u)*B<2^(1721+q)*(step^[s]) y := by
  apply Nat.lt_of_mul_lt_mul_left
  calc
    2^s*(3^(42+odds q u)*B) = (2^s*3^odds q u)*(3^42*B) := by rw [pow_add]; ring
    _ ≤ (2^q*3^odds s y)*(3^42*B) := Nat.mul_le_mul_right _ gain
    _ < (2^q*3^odds s y)*(2^1721*y) := Nat.mul_lt_mul_of_pos_left contactSize (by positivity)
    _ = 2^(1721+q)*(3^odds s y*y) := by rw [pow_add]; ring
    _ ≤ 2^(1721+q)*(2^s*(step^[s]) y) := Nat.mul_le_mul_left _ (scaled_lower _ _)
    _ = 2^s*(2^(1721+q)*(step^[s]) y) := by ring

private theorem power_of_two_lifts (n : ℕ) : 3^(n+1)∣2^(3^n)+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let a : ℕ := 2^(3^n)
    have divA : 3∣a+1 := (dvd_pow_self (3:ℕ) (by omega : n+1≠0)).trans ih
    have sq : a≤a*a := Nat.le_mul_of_pos_left _ (by dsimp [a]; positivity)
    have p : 3*a≤(a+1)^2 := by nlinarith only [sq]
    have square : 3∣(a+1)^2 := dvd_pow divA (by decide)
    have divB : 3∣(a+1)^2-3*a := Nat.dvd_sub square (dvd_mul_right 3 a)
    have expand : (a+1)*((a+1)^2-3*a)+(a+1)*(3*a)=(a+1)*(a+1)^2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel p]
    have factor : a^3+1=(a+1)*((a+1)^2-3*a) := by nlinarith only [expand]
    rw [pow_succ (3:ℕ) (n+1),pow_succ (3:ℕ) n,pow_mul]
    change 3^(n+1)*3 ∣ a^3+1
    rw [factor]
    exact Nat.mul_dvd_mul ih divB

private theorem odd_stretch (n v : ℕ) (pos : 0<v) :
    (step^[n]) (2^n*v-1)=3^n*v-1 ∧ odds n (2^n*v-1)=n := by
  induction n generalizing v with
  | zero => simp [odds]
  | succ n ih =>
    have powPos : 0<(2:ℕ)^n := by positivity
    have size : 0<2^n*v := Nat.mul_pos powPos pos
    have shape : 2^(n+1)*v-1=2*(2^n*v)-1 := by rw [pow_succ]; ring_nf
    have odd : (2^(n+1)*v-1)%2≠0 := by rw [shape]; omega
    have next : step (2^(n+1)*v-1)=2^n*(3*v)-1 := by
      have takeOdd : step (2^(n+1)*v-1)=(3*(2^(n+1)*v-1)+1)/2 := by simp [step,odd]
      rw [takeOdd,shape]
      have packed : 2^n*(3*v)=3*(2^n*v) := by ring
      omega
    obtain ⟨arrive,count⟩ := ih (3*v) (by omega)
    rw [iterate_succ_apply,odds,next,arrive,count,pow_succ]
    simp only [odd,ite_false]
    constructor <;> ring_nf

private theorem halve_powers {k i : ℕ} (fits : i≤k) :
    (step^[i]) (2^k)=2^(k-i) ∧ odds i (2^k)=0 := by
  induction i generalizing k with
  | zero => simp [odds]
  | succ i ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have even : (2^(k+1):ℕ)%2=0 := by rw [pow_succ]; omega
    have next : step (2^(k+1))=2^k := by
      simp only [step,even,ite_true]
      rw [pow_succ]
      omega
    obtain ⟨value,count⟩ := ih (show i≤k by omega)
    change (step^[i+1]) (2^(k+1))=2^(k+1-(i+1)) ∧ odds (i+1) (2^(k+1))=0
    rw [iterate_succ_apply,odds,next,value,count,show k+1-(i+1)=k-i by omega]
    simp [even]

private theorem pow_two_hitTime (k : ℕ) : hitTime (2^k)=k := by
  have final : (step^[k]) (2^k)=1 := by simpa using (halve_powers (le_rfl : k≤k)).1
  have reaches : Hits (2^k) := ⟨_,final⟩
  have le := hitTime_le final
  by_contra unequal
  have early : hitTime (2^k)<k := by omega
  have equal := (halve_powers le).1
  have atOne := hitTime_hits reaches
  rw [atOne] at equal
  have more : (1:ℕ)<2^(k-hitTime (2^k)) := by
    exact one_lt_pow₀ (by decide) (by omega)
  omega

/-- Explicit successful anchors with arbitrarily large high targets and a
completion score small enough for any prescribed forward horizon. -/
theorem explicit_completed_anchor (L c : ℕ) (lookahead : 0<L) :
    ∃ M x, 2<M ∧ 2^c≤M ∧ 0<x ∧ Unit x ∧ Hits x ∧ (∃ k, M≤(step^[k]) x) ∧
      completedScore x<(M:ℝ)/2^L := by
  let n := 2*L
  let k := 3^(n+c)
  let M := 2^k
  have nPos : 0<n := by dsimp [n]; omega
  have kEnough : c+1≤k := by
    have p : c+1≤3^c := by
      induction c with
      | zero => decide
      | succ c ih =>
        rw [pow_succ]
        omega
    exact p.trans (Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega))
  have kTwo : 1<k := by
    unfold k
    exact one_lt_pow₀ (by decide) (by omega)
  have high : 2<M := by
    change 2^1 < 2^k
    exact Nat.pow_lt_pow_right (by decide) kTwo
  have grows : 2^c≤M := Nat.pow_le_pow_right (by decide) (by omega)
  have div : 3^(n+1)∣M+1 :=
    (pow_dvd_pow (3:ℕ) (by omega : n+1≤n+c+1)).trans (power_of_two_lifts (n+c))
  obtain ⟨v,hv⟩ := div
  have vPos : 0<v := by
    by_contra! no
    have zero : v=0 := by omega
    rw [zero,Nat.mul_zero] at hv
    omega
  let x := 2^n*(3*v)-1
  have xPos : 0<x := by
    have power : 0<(2:ℕ)^n := by positivity
    have scale : 3*v≤2^n*(3*v) := Nat.le_mul_of_pos_left _ power
    dsimp [x]
    omega
  have xUnit : Unit x := by
    have mul : 2^n*(3*v)=3*(2^n*v) := by ring
    unfold Unit x
    rw [mul]
    have : 0<2^n*v := by positivity
    omega
  obtain ⟨raw,count⟩ := odd_stretch n (3*v) (by omega)
  have atM : (step^[n]) x=M := by
    change (step^[n]) (2^n*(3*v)-1)=M
    rw [raw,show 3^n*(3*v)=3^(n+1)*v by rw [pow_succ]; ring,← hv]
    omega
  have targetHits : Hits M := by
    refine ⟨k,?_⟩
    simpa [M] using (halve_powers (le_rfl : k≤k)).1
  have reaches : Hits x := ⟨hitTime M+n,by rw [iterate_add_apply,atM,hitTime_hits targetHits]⟩
  have targetScore : completedScore M = (M:ℝ) := by
    have tk : hitTime M=k := pow_two_hitTime _ 
    have o : odds k M=0 := (halve_powers (le_rfl : k≤k)).2
    unfold completedScore
    rw [tk,o,pow_zero,div_one]
    simp [M]
  refine ⟨M,x,high,grows,xPos,xUnit,reaches,⟨n,atM.symm.le⟩,?_⟩
  rw [completedScore_scales atM high targetHits,targetScore]
  change odds n x=n at count
  rw [count]
  have strict : (2:ℝ)^n*2^L < 3^n := by
    rw [← pow_add]
    dsimp [n]
    rw [show 2*L+L=3*L by omega,pow_mul,pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) lookahead.ne'
  have exactRatio : ((2:ℝ)^n/(3:ℝ)^n)*2^L<1 := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_one (by positivity)).mpr strict
  apply (lt_div_iff₀ (by positivity)).2
  calc
    _ = ((2:ℝ)^n/(3:ℝ)^n)*2^L*(M:ℝ) := by ring
    _ < 1*(M:ℝ) := mul_lt_mul_of_pos_right exactRatio (by exact_mod_cast (show 0<M by omega))
    _ = _ := by ring

/-- Every finite forward horizon has an actual, ultimately-one unit control.
The height threshold can be taken arbitrarily large. -/
theorem completed_controls_arbitrarily_long (L c : ℕ) (lookahead : 0<L) :
    ∃ y, 2<y ∧ y%2=1 ∧ Unit y ∧ Hits y ∧
      ∀ s≤L, (2^s≤3^odds s y) ∧
        ∀ u q, 0<u → Unit u → (step^[q]) u=(step^[s]) y →
          2^s*3^odds q u≤2^q*3^odds s y := by
  obtain ⟨M,x,high,_,pos,unit,hits,arrives,tiny⟩ := explicit_completed_anchor L c lookahead
  exact completed_lookahead_control high lookahead pos unit hits arrives tiny

/-- Appending one full positive odd-containing cycle strictly decreases the
incoming affine gain of an already specified predecessor word. -/
theorem repeat_cycle_reduces_gain {u x q k : ℕ} (arrives : (step^[q]) u=x)
    (pos : 0<x) (hasOdd : 0<odds k x) (returns : (step^[k]) x=x) :
    3^odds (q+k) u * 2^q < 3^odds q u * 2^(q+k) := by
  have strict := (cycle_envelope (M:=0) pos hasOdd returns (fun _ _ => Nat.zero_le _)).1
  rw [odds_add,arrives,pow_add,pow_add]
  calc
    _ = (3^odds q u * 2^q)*3^odds k x := by ring
    _ < (3^odds q u * 2^q)*2^k := Nat.mul_lt_mul_of_pos_left strict (by positivity)
    _ = _ := by ring

def lowerBuyer (t : ℕ) : ℕ := 5004055690642+2972033482752*t

/-- Apply the completed control to the certified original physical section.
The incoming clock remains unbounded for every observed forward time. -/
theorem actual_lower_ray_controls
    (section_ : ∀ y, 2<y → Unit y → ∃ t, (step^[1721]) (lowerBuyer t)=y ∧
      3^42*lowerBuyer t<2^1721*y) (L : ℕ) (lookahead : 0<L) :
    ∃ t y, (step^[1721]) (lowerBuyer t)=y ∧ Hits (lowerBuyer t) ∧
      ∀ s≤L, (2^s≤3^odds s y) ∧
        ∀ u q, 0<u → Unit u → (step^[q]) u=(step^[s]) y →
          3^(42+odds q u)*lowerBuyer t < 2^(1721+q)*(step^[s]) y := by
  obtain ⟨y,large,_,unit,hy,control⟩ := completed_controls_arbitrarily_long L 0 lookahead
  obtain ⟨t,atY,size⟩ := section_ y large unit
  refine ⟨t,y,atY,⟨hitTime y+1721,?_⟩,?_⟩
  · rw [iterate_add_apply,atY,hitTime_hits hy]
  · intro s hs
    obtain ⟨smaller,incoming⟩ := control s hs
    exact ⟨smaller,fun u q pos unit hit => gain_control_at_physical_contact size (incoming u q pos unit hit)⟩

end CollatzConjecture.Ray29ComponentCritical
