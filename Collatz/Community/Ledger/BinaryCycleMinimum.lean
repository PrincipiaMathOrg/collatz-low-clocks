import Mathlib
import Collatz.Community.Ledger.CycleFrontierMillion
import Collatz.Community.Ledger.RealizedPeriodSpacing
import Collatz.Community.Ledger.IntegralCycleObstructions

namespace CollatzConjecture.BinaryMinimumSearch

/-- Bounded pointwise backward iteration. The current residue fixes the binary
backward exponent, and residue zero has no predecessor. -/
def point : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, x, y =>
    if y<x then true else if y%3=0 then true else
    point f x (((if y%3=1 then 4 else 2)*y-1)/3)

/-- The arithmetic progression of original candidate minima is b+q·z.
The current predecessors of its surviving members are c+s·z. Splitting z
by its ternary digit makes the backward exponent constant on each child. -/
def search : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, B, b, q, c, s =>
    if b>B then true else if c<b && s≤q then true else
    if B-b<q then point (f+1) b c else
    let branch (a : ℕ) :=
      let m := c+s*a
      if m%3=0 then true else
      let e := if m%3=1 then 4 else 2
      search f B (b+q*a) (3*q) ((e*m-1)/3) (e*s)
    branch 0 && branch 1 && branch 2

/-- An infinite integer backward orbit of binary affine edges which never
goes below its initial minimum. -/
def Admissible (x : ℕ) (Y : ℕ → ℕ) : Prop :=
  (∀ n, x≤Y n) ∧ ∀ n, 2*Y n=3*Y (n+1)+1 ∨ 4*Y n=3*Y (n+1)+1

private theorem advance {u v : ℕ} (he : 2*u=3*v+1 ∨ 4*u=3*v+1) :
    u%3≠0 ∧ ((if u%3=1 then 4 else 2)*u-1)/3=v := by
  rcases he with hh|hh
  · have hm : u%3=2 := by omega
    simp [hm]
    omega
  · have hm : u%3=1 := by omega
    simp [hm]
    omega

private theorem shift_compatible {x : ℕ} {Y : ℕ→ℕ} (hh : Admissible x Y) :
    Admissible x (fun t => Y (t+1)) := ⟨fun n => hh.1 (n+1),fun n => hh.2 (n+1)⟩

theorem point_false (f x : ℕ) (Y : ℕ→ℕ) (hh : Admissible x Y) : point f x (Y 0)=false := by
  induction f generalizing Y with
  | zero => rfl
  | succ f ih =>
    obtain ⟨hm,hy⟩ := advance (hh.2 0)
    simp only [point, ite_eq_right (Nat.not_lt.mpr (hh.1 0)), ite_eq_right hm, hy]
    exact ih _ (shift_compatible hh)

theorem search_false (f B b q c s z : ℕ) (Y : ℕ→ℕ) (hB : b+q*z≤B)
    (hY : Y 0=c+s*z) (hh : Admissible (b+q*z) Y) :
    search f B b q c s=false := by
  induction f generalizing b q c s z Y with
  | zero => rfl
  | succ f ih =>
    have hb : ¬b>B := by omega
    have hd : ¬(c<b ∧ s≤q) := by
      rintro ⟨hc,hs⟩
      have hl := hh.1 0
      have hprod := Nat.mul_le_mul_right z hs
      omega
    simp only [search,ite_eq_right hb,Bool.and_eq_true,decide_eq_true_eq,ite_eq_right hd]
    split
    next hq =>
      have hz : z=0 := by
        by_contra! h
        have := Nat.le_mul_of_pos_right q (by omega : 0<z)
        omega
      subst z
      simp only [Nat.mul_zero,Nat.add_zero] at hY hh
      rw [←hY]
      exact point_false _ _ _ hh
    next hq =>
      let a := z%3
      let t := z/3
      have hzt : a+3*t=z := Nat.mod_add_div _ _
      let m := c+s*a
      let e := if m%3=1 then 4 else 2
      have hrep : Y 0=m+3*(s*t) := by rw [hY,←hzt]; dsimp only [m]; ring
      have hmod : Y 0%3=m%3 := by rw [hrep,Nat.add_mul_mod_self_left]
      obtain ⟨hm,hy⟩ := advance (hh.2 0)
      rw [hmod] at hm hy
      change (e*Y 0-1)/3=Y (0+1) at hy
      have hmpos : 0 < m := Nat.pos_of_ne_zero (fun hh => hm (by simp [hh]))
      have hem : 0<e*m := Nat.mul_pos (by dsimp [e]; split <;> decide) hmpos
      have hyn : Y 1=(e*m-1)/3+(e*s)*t := by
        rw [←hy,hrep,show e*(m+3*(s*t))=e*m+3*((e*s)*t) by ring,
          show e*m+3*((e*s)*t)-1=(e*m-1)+3*((e*s)*t) by omega,Nat.add_mul_div_left _ _ (by decide)]
      have hnew : b+q*a+(3*q)*t=b+q*z := by rw [←hzt]; ring
      have hrec := ih (b+q*a) (3*q) ((e*m-1)/3) (e*s) t (fun n => Y (n+1))
        (by rw [hnew]; exact hB) hyn (by rw [hnew]; exact shift_compatible hh)
      have ha : a<3 := Nat.mod_lt _ (by decide)
      let branch (v : ℕ) := if (c+s*v)%3=0 then true else
        let E := if (c+s*v)%3=1 then 4 else 2
        search f B (b+q*v) (3*q) ((E*(c+s*v)-1)/3) (E*s)
      change (branch 0 && branch 1 && branch 2)=false
      have hfail : branch a=false := by
        change (if m%3=0 then true else search f B (b+q*a) (3*q) ((e*m-1)/3) (e*s))=false
        rwa [ite_eq_right hm]
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with h|h|h <;> rw [h] at hfail <;> simp [hfail]

/-- The certificate excludes every orbit minimum in the indicated odd interval. -/
theorem excludes {B f lo x : ℕ} (hc : search f B lo 2 lo 2=true)
    (hx : ∃ z,x=lo+2*z) (Y : ℕ→ℕ) (h0 : Y 0=x) (hh : Admissible x Y) : B<x := by
  obtain ⟨z,rfl⟩ := hx
  by_contra! hb
  have he := search_false f B lo 2 lo 2 z Y hb h0 hh
  simp [hc] at he

/-- A checked subtree may be replaced by three separately checked children.
Separating certificates bounds the kernel memory required by each computation. -/
def child (f B b q c s a : ℕ) : Bool :=
  let m := c+s*a
  if m%3=0 then true else
    let e := if m%3=1 then 4 else 2
    search f B (b+q*a) (3*q) ((e*m-1)/3) (e*s)

theorem join {f B b q c s : ℕ} (hq : q≤B-b)
    (h0 : child f B b q c s 0=true) (h1 : child f B b q c s 1=true)
    (h2 : child f B b q c s 2=true) : search (f+1) B b q c s=true := by
  rw [search]
  split
  · rfl
  split
  · rfl
  rw [ite_eq_right (Nat.not_lt.mpr hq)]
  change (child f B b q c s 0 && child f B b q c s 1 && child f B b q c s 2)=true
  rw [h0,h1,h2]
  rfl

end CollatzConjecture.BinaryMinimumSearch

namespace CollatzConjecture.BinaryMinimumOrbit

open Finset BinaryAlphabet

/-- Follow a binary integral cycle backwards from any minimum phase. Its infinite
trajectory consists of odd heights at least the initial height. -/
theorem orbit_from_minimum (w : List ℕ) (hb : ∀ a ∈ w, a=1 ∨ a=2)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (m : Fin w.length)
    (hmin : ∀ j, phaseHeight w m ≤ phaseHeight w j) :
    ∃ y : ℕ → ℕ, y 0=phaseHeight w m ∧ (∀ t, phaseHeight w m ≤ y t) ∧
      (∀ t, 2*y t=3*y (t+1)+1 ∨ 4*y t=3*y (t+1)+1) ∧ (∀ t, Odd (y t)) := by
  let σ := finRotate w.length
  let z (t : ℕ) := ((σ.symm : Fin w.length → Fin w.length)^[t]) m
  let y (t : ℕ) := phaseHeight w (z t)
  have hpos : ∀ a ∈ w, 0<a := by
    intro a ha
    rcases hb a ha with h | h <;> omega
  have hz (t : ℕ) : σ (z (t+1))=z t := by
    dsimp only [z]
    rw [Function.iterate_succ_apply',Equiv.apply_symm_apply]
  refine ⟨y,rfl,fun t => hmin (z t),?_,?_⟩
  · intro t
    have h := phaseHeight_edge w hd (z (t+1))
    change 2^phaseExponent w (z (t+1))*phaseHeight w (σ (z (t+1))) = _ at h
    rw [hz,hi] at h
    rcases phaseExponent_binary w hb (z (t+1)) with h1 | h2
    · left
      simpa only [h1,pow_one,y] using h
    · right
      norm_num only [h2, Nat.reducePow] at h
      exact h
  · intro t
    exact Nat.not_even_iff_odd.mp (PrimitiveCycleReduction.phaseHeight_not_even w hpos hd hi (z t))

/-- An actual nontrivial binary cycle supplies a minimum odd state strictly above one million
and a backwards orbit that never drops below that state. No primitivity is required. -/
theorem exists_minimum_orbit (w : List ℕ) (hb : ∀ a ∈ w, a=1 ∨ a=2)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    ∃ m : Fin w.length, (∀ j, phaseHeight w m ≤ phaseHeight w j) ∧
      1000000<phaseHeight w m ∧ Odd (phaseHeight w m) ∧
      ∃ y : ℕ → ℕ, y 0=phaseHeight w m ∧ (∀ t, phaseHeight w m ≤ y t) ∧
        (∀ t, 2*y t=3*y (t+1)+1 ∨ 4*y t=3*y (t+1)+1) := by
  have hw : 0<w.length := by
    by_contra! h
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [he,cycleDenominator] at hd
  have hpos : ∀ a ∈ w, 0<a := by
    intro a ha
    rcases hb a ha with h | h <;> omega
  obtain ⟨m,_,hm⟩ := (univ : Finset (Fin w.length)).exists_min_image (phaseHeight w)
    ⟨⟨0,hw⟩,mem_univ _⟩
  have hmin (j) := hm j (mem_univ _)
  obtain ⟨y,hy,hfloor,hedge,hodd⟩ := orbit_from_minimum w hb hd hi m hmin
  exact ⟨m,hmin,CycleFrontierMillion.nontrivial_phase_above_million w hpos hd hi hne m,
    hy ▸ hodd 0,y,hy,hfloor,hedge⟩

end CollatzConjecture.BinaryMinimumOrbit

namespace CollatzConjecture.BinaryMinimumFrontier

open BinaryAlphabet BinaryMinimumSearch

/-- A successful certificate above one million excludes every phase at or below B
in an actual nontrivial binary cycle, including words which are powers. -/
theorem all_phases_above_of_check {f B : ℕ} (hc : search f B 1000001 2 1000001 2=true)
    (w : List ℕ) (hb : ∀ a ∈ w, a=1 ∨ a=2) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    ∀ j : Fin w.length, B<phaseHeight w j := by
  obtain ⟨m,hmin,hM,hodd,y,hy,hfloor,hedge⟩ := BinaryMinimumOrbit.exists_minimum_orbit w hb hd hi hne
  obtain ⟨a,ha⟩ := hodd
  have hrep : ∃ z, phaseHeight w m=1000001+2*z := ⟨a-500000,by omega⟩
  have hall := excludes hc hrep y hy ⟨hfloor,hedge⟩
  exact fun j => hall.trans_le (hmin j)

/-- Each successful binary minimum certificate gives an interval for the signed
exponent-sum defect. It can be combined with a rational logarithm certificate. -/
theorem available_period_gap {f B : ℕ} (hc : search f B 1000001 2 1000001 2=true)
    (hB : 0<B) (w : List ℕ) (hb : ∀ a ∈ w, a=1 ∨ a=2)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    0 < (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ∧
      (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 < (w.length:ℝ)/(3*B) := by
  have hpow : (3:ℝ)^w.length < (2:ℝ)^w.sum := by exact_mod_cast sub_pos.mp hd
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow] at hlog
  refine ⟨sub_pos.mpr hlog,?_⟩
  have hbr : (0:ℝ)<B := by exact_mod_cast hB
  have hall := all_phases_above_of_check hc w hb hd hi hne
  calc
    _ < _ := CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi
    _ ≤ (1/3:ℝ)*∑ _j : Fin w.length,(B:ℝ)⁻¹ := by
      gcongr with j
      exact_mod_cast (hall j).le
    _ = _ := by simp; ring

end CollatzConjecture.BinaryMinimumFrontier

namespace CollatzConjecture.BinaryFareyFrontier

private noncomputable def lo : ℝ := 158496250072115618145373894394781650875 / 10^38
private noncomputable def hi : ℝ := 158496250072115618145373894394781650876 / 10^38

private theorem interval : lo ≤ OneSidedShapes.slope ∧ OneSidedShapes.slope ≤ hi := by
  have h := ValleyDiophantine.certified_slope
  have hr : (325919355854421968365 / 205632218873398596256 : ℚ).den = 205632218873398596256 := by decide +kernel
  rw [hr,abs_lt] at h
  push_cast at h
  dsimp [lo,hi]
  constructor <;> linarith only [h.1,h.2]

/-- An open interval between unimodular rational neighbors contains no
fraction with denominator below the sum of the endpoint denominators. -/
theorem farey_denominator {p q u v s k : ℕ} (hq : 0 < q) (hv : 0 < v) (hk : 0 < k)
    (hdet : u*q=p*v+1) (hl : (p:ℝ)/q < (s:ℝ)/k) (hu : (s:ℝ)/k < (u:ℝ)/v) :
    q+v ≤ k := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hvr : (0:ℝ)<v := by exact_mod_cast hv
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have h1 : p*k < s*q := by exact_mod_cast (div_lt_div_iff₀ hqr hkr).mp hl
  have h2 : s*v < u*k := by exact_mod_cast (div_lt_div_iff₀ hkr hvr).mp hu
  have h3 := Nat.mul_le_mul_left v (Nat.succ_le_of_lt h1)
  have h4 := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h2)
  have he := congrArg (fun t : ℕ => t*k) hdet
  nlinarith only [h3,h4,he]

/-- A variable floor B gives an explicit least possible denominator as soon
as a pair of Farey neighbors brackets the entire slope interval. -/
theorem period_ge_of_neighbors (B p q u v s k : ℕ) (hBpos : 0<B) (hq : 0<q) (hv : 0<v)
    (hdet : u*q=p*v+1) (hl : (p:ℝ)/q ≤ OneSidedShapes.slope)
    (hu : OneSidedShapes.slope + 1/(3*(B:ℝ)*Real.log 2) ≤ (u:ℝ)/v)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*(B:ℝ))) : q+v ≤ k := by
  have hk : 0 < k := by
    by_contra! hz
    have : k=0 := Nat.eq_zero_of_le_zero hz
    subst k
    simp at hpos hub
    linarith
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : OneSidedShapes.slope < (s:ℝ)/k :=
    (div_lt_div_iff₀ hlog hkr).mpr (by linarith only [hpos])
  have hB : (0:ℝ)<3*(B:ℝ) := by positivity
  have hupp : (s:ℝ)/k < OneSidedShapes.slope + 1/(3*(B:ℝ)*Real.log 2) := by
    unfold OneSidedShapes.slope
    have hnorm : Real.log 3 / Real.log 2 + 1/(3*(B:ℝ)*Real.log 2) =
        (Real.log 3 + 1/(3*(B:ℝ)))/Real.log 2 := by field_simp
    rw [hnorm]
    apply (div_lt_div_iff₀ hkr hlog).mpr
    rw [add_mul,one_div,←div_eq_inv_mul]
    linarith only [hub]
  exact farey_denominator hq hv hk hdet (hl.trans_lt hs) (hupp.trans_le hu)

private theorem frontierB (B p q u v s k : ℕ) (hBpos : 0<B) (hq : 0<q) (hv : 0<v)
    (hdet : u*q=p*v+1) (hl : (p:ℝ)/q ≤ lo)
    (hu : hi + 1/(3*(B:ℝ)*(0.6931471803:ℝ)) ≤ (u:ℝ)/v)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*(B:ℝ))) : q+v ≤ k := by
  have hB : (0:ℝ)<3*(B:ℝ) := by positivity
  have hinv : 1/(3*(B:ℝ)*Real.log 2) ≤ 1/(3*(B:ℝ)*(0.6931471803:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hB.le
  exact period_ge_of_neighbors B p q u v s k hBpos hq hv hdet (hl.trans interval.1)
    ((add_le_add interval.2 hinv).trans hu) hpos hub

private theorem frontier (n p q u v s k : ℕ) (hq : 0<q) (hv : 0<v)
    (hdet : u*q=p*v+1) (hl : (p:ℝ)/q ≤ lo)
    (hu : hi + 1/(3*3^n*(0.6931471803:ℝ)) ≤ (u:ℝ)/v)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^n)) : q+v ≤ k := by
  apply frontierB (3^n) p q u v s k (by positivity) hq hv hdet hl
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hu
  · exact hpos
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^16). -/
theorem period_ge_of_floor16 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^16)) : 14271 ≤ k := by
  exact frontier 16 1054 665 21565 13606 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^18). -/
theorem period_ge_of_floor18 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^18)) : 47468 ≤ k := by
  exact frontier 18 50508 31867 24727 15601 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^20). -/
theorem period_ge_of_floor20 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^20)) : 79335 ≤ k := by
  exact frontier 20 50508 31867 75235 47468 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^21). -/
theorem period_ge_of_floor21 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^21)) : 190537 ≤ k := by
  exact frontier 21 176251 111202 125743 79335 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^24). -/
theorem period_ge_of_floor24 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^24)) : 190537 ≤ k := by
  exact frontier 24 176251 111202 125743 79335 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^26). -/
theorem period_ge_of_floor26 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^26)) : 10781274 ≤ k := by
  exact frontier 26 16785921 10590737 301994 190537 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^27). -/
theorem period_ge_of_floor27 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^27)) : 10781274 ≤ k := by
  exact frontier 27 16785921 10590737 301994 190537 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^30). -/
theorem period_ge_of_floor30 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^30)) : 10781274 ≤ k := by
  exact frontier 30 16785921 10590737 301994 190537 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^32). -/
theorem period_ge_of_floor32 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^32)) : 64497107 ≤ k := by
  exact frontier 32 85137581 53715833 17087915 10781274 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^36). -/
theorem period_ge_of_floor36 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^36)) : 397573379 ≤ k := by
  exact frontier 36 357638239 225644606 272500658 171928773 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^40). -/
theorem period_ge_of_floor40 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^40)) : 6586818670 ≤ k := by
  exact frontier 40 9809721694 6189245291 630138897 397573379 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- Odd-period lower bound from a signed defect smaller than k / (3·3^48). -/
theorem period_ge_of_floor48 (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^48)) : 890638885193 ≤ k := by
  exact frontier 48 1193652440098 753110839881 217976794617 137528045312 s k (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos hub

/-- A targeted height threshold just above the preceding one-sided approximation. -/
theorem period_ge_of_trillion (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*(10:ℝ)^12)) : 10781274 ≤ k := by
  apply frontierB 1000000000000 16785921 10590737 301994 190537 s k (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos
  norm_num at hub ⊢
  exact hub

/-- A targeted height threshold just above the preceding one-sided approximation. -/
theorem period_ge_of_1500_million (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*1500000000)) : 79335 ≤ k := by
  apply frontierB 1500000000 50508 31867 75235 47468 s k (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos
  norm_num at hub ⊢
  exact hub

/-- A targeted height threshold just above the preceding one-sided approximation. -/
theorem period_ge_of_7300_million (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*7300000000)) : 190537 ≤ k := by
  apply frontierB 7300000000 176251 111202 125743 79335 s k (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos
  norm_num at hub ⊢
  exact hub

/-- A targeted height threshold just above the preceding one-sided approximation. -/
theorem period_ge_of_300_trillion (s k : ℕ)
    (hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hub : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*300000000000000)) : 64497107 ≤ k := by
  apply frontierB 300000000000000 85137581 53715833 17087915 10781274 s k (by decide) (by decide) (by decide) (by decide +kernel)
    (by norm_num [lo]) (by norm_num [hi]) hpos
  norm_num at hub ⊢
  exact hub

/-- A compatible integer shape certifies that the signed defect estimate
alone cannot increase the denominator lower bound. -/
private theorem witness (n s k : ℕ) (hk : 0<k) (hl : hi < (s:ℝ)/k)
    (hu : (s:ℝ)/k < lo + 1/(3*3^n*(0.6931471808:ℝ))) :
    0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ∧
    (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 < (k:ℝ)/(3*3^n) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : (0:ℝ)<3*3^n := by positivity
  have hs := (div_lt_div_iff₀ hlog hkr).mp (interval.2.trans_lt hl)
  have hinv : 1/(3*3^n*(0.6931471808:ℝ)) ≤ 1/(3*3^n*Real.log 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hB.le
  have ht := hu.trans_le (add_le_add interval.1 hinv)
  unfold OneSidedShapes.slope at ht
  have hnorm : Real.log 3 / Real.log 2 + 1/(3*3^n*Real.log 2) =
      (Real.log 3 + 1/(3*3^n))/Real.log 2 := by field_simp
  rw [hnorm] at ht
  have ht' := (div_lt_div_iff₀ hkr hlog).mp ht
  rw [add_mul,one_div,←div_eq_inv_mul] at ht'
  constructor <;> linarith only [hs,ht']

/-- At the frontier 3^27 the least admissible Diophantine shape itself,
without assuming realization by a cycle. -/
theorem sharp_floor27 :
    0 < (17087915:ℝ)*Real.log 2-(10781274:ℝ)*Real.log 3 ∧
    (17087915:ℝ)*Real.log 2-(10781274:ℝ)*Real.log 3 < (10781274:ℝ)/(3*3^27) := by
  exact witness 27 17087915 10781274 (by decide) (by norm_num [hi]) (by norm_num [lo])

end CollatzConjecture.BinaryFareyFrontier

namespace CollatzConjecture.BinaryMinimumFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked18 : BinaryMinimumSearch.search 150 (3^18) 1000001 2 1000001 2=true := by decide +kernel

theorem period_at_least_47468 (w : List ℕ) (hb : ∀ a∈w,a=1 ∨ a=2)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    47468 ≤ w.length := by
  obtain ⟨hpos,hup⟩ := available_period_gap checked18 (by decide) w hb hd hi hne
  exact BinaryFareyFrontier.period_ge_of_floor18 _ _ hpos (by exact_mod_cast hup)

end CollatzConjecture.BinaryMinimumFrontier
