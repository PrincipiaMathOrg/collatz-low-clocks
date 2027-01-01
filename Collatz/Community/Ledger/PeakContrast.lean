import Collatz.Community.Ledger.ComponentContrast
import Collatz.Community.Ledger.PassageCount
import Collatz.Community.Ledger.ShortcutSparsity
import Collatz.Community.Ledger.TritCollision
import Collatz.Community.Ledger.ShortcutBasics

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# A simultaneous power bound for trit surpluses in finite components

Combines the harmonic maximum argument of Christian Kudeba
(n-43ae3f0bb1), the first-record width of Eric Hou (n-470c81cb72),
the dyadic moment and the tilt of ShortcutSparsity (n-946e33890e).
The harmonic application sharpens the deadline of HighComponentPower.
The main bound on the ordinary two-parent excess is still open.

Retain T-edges with sources through H, including their outside
endpoints. Let a be the least positive member of any component,
with a >= 4 and a^2 <= H. Count every positive member <= v
once and call the count N(v). Let N2(v) count the same members
congruent to 2 mod 3.

* finite_seed_power. There exists x >= a, v=floor((3x+1)/2) <= H,
  with 3*N2(v) > N(v) and x^21 <= peakBudget^20 * a^40.
  This includes both temporary exits and cycles.
* finite_component_count. One can choose x_a for all such
  components with sum x_a^1.05/a^2 bounded by one absolute
  constant. The theorem uses x * 2^peakBlock(x) >= x^1.05.
  The bound applies at every H. peakBudget_bound gives 2^53.
* scheduled_surplus. One may even choose a different height for
  each a provided the heights increase weakly with a. The series
  of prices for the earliest x with this property converges.
  square_schedule takes H=a^2. The temporary component of 27
  contributes, with x=31 and members 27,31,41,47 through v=47.
  It joins 1 at H=4616.
* finite_many. Even different ceilings and fractional profiles
  are allowed. A label need only increase weakly along each
  retained arrow. The sum of profiles must be at most one.
* ray_harmonic_peaks. For actual escaping components the original
  stationary harmonic contrast has positive witnesses of size c/a
  with the same stronger summability of their locations.

Proof. At the maximum of N(x)/(x^2-a^2/8), the parity error in
3*floor(x/2)^2+v^2 is at most one. This forces the sign. Charge
a whole shell to the first low records. The harmonic cost below a
smaller threshold is bounded using maximality at x. Early exits cost
one application of maximal_slope on shifted periods. The remaining
mass comes from one common exceptional set of size at most
160*(n+1)*524272^(n/20) at binary length n. The strict comparison
524272 < 2^19 lets us sum over all profiles and all lengths.
The stationary application starts at a maximum of a harmonic sum
instead. RisingPeak contains the two estimates that both uses need.
-/

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A smaller image in the original dyadic moment

Pay for polynomial losses in locating the date of the drop
by moving the odd-count threshold by O(log n) bits.
The common rare test still uses the entire binary block.
-/

def extraOdds (n : ℕ) := Nat.log 3 (8448*(n+1)^2)+1

lemma extra_lower (n : ℕ) : 8448*(n+1)^2 ≤ 3^extraOdds n :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _).le

lemma extra_upper (n : ℕ) : 3^extraOdds n ≤ 25344*(n+1)^2 := by
  rw [extraOdds,pow_succ']
  exact (Nat.mul_le_mul_left 3 (Nat.pow_log_le_self _ (by positivity))).trans_eq
    (by ring)

lemma extra_tilt (n : ℕ) : (17/10:ℝ)^extraOdds n ≤ 160*(n+1:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,mul_comm (extraOdds n),pow_mul]
  have e : (3:ℝ)^extraOdds n ≤ 25344*(n+1:ℝ)^2 := by exact_mod_cast extra_upper n
  exact ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (17/10)^2)
    (by norm_num : (17/10:ℝ)^2 ≤ 3) _).trans e).trans
      (by rw [mul_pow]; gcongr; norm_num)

set_option exponentiation.threshold 800 in
lemma peak_slope (e : 680*(j+extraOdds n) ≤ 429*n) :
    3^j * (8448*(n+1)^2) ≤ 2^n := by
  refine (Nat.mul_le_mul_left (3^j) (extra_lower n)).trans ?_
  rw [← pow_add]
  have d := Nat.pow_le_pow_left (show 3^429 ≤ (2:ℕ)^680 by decide +kernel) n
  rw [← pow_mul,← pow_mul,mul_comm 680] at d
  by_contra! h
  have a := Nat.pow_lt_pow_left h (by decide : 680 ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm (j+extraOdds n)] at a
  exact a.not_ge ((Nat.pow_le_pow_right (by decide) e).trans d)

def smallImage (n : ℕ) := 2^n / (256*(n+1)^2)

lemma narrow_image (l : y < 32*2^L) (u : L ≤ n)
    (e : 680*(shortcutOddCount n y+extraOdds n) ≤ 429*n) :
    T^[L] y ≤ smallImage n := by
  let j := odds L y
  have b : 680*(j+extraOdds n) ≤ 429*n := by
    have d := shortcutOddCount_iterate_add L (n-L) y
    rw [Nat.add_sub_of_le u] at d
    unfold j
    rw [odds_count]
    omega
  have f : T^[L] y < 3^j * 33 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^L))
    refine (SquareRootClock.shortcut_affine_bounds y L).2.trans_lt ?_
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (show y+2^L < 2^L*33 by omega) (by positivity)
  refine (Nat.le_div_iff_mul_le (by positivity : 0 < 256*(n+1)^2)).mpr ?_
  refine (Nat.mul_le_mul_right _ f.le).trans (le_trans ?_ (peak_slope b))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A finite count for any binary length

Use the tilt of ShortcutSparsity. Keep twentieth powers
until the weight of the entire rare set is estimated.
-/

set_option exponentiation.threshold 800 in
theorem rare_prefix (a : S ⊆ range (2^n))
    (p : ∀ x ∈ S, 429*n < 680*(shortcutOddCount n x+extraOdds n)) :
    (S.card:ℝ)^20 ≤ 524272^n*(160*(n+1:ℝ))^20 := by
  let r : ℝ := 17/10
  have g : 1 ≤ r := by norm_num [r]
  let m := (429*n+679)/680
  have z : ((S.card:ℝ))*r^m ≤ (1+r)^n*r^(extraOdds n) := by
    calc
      _ = ∑ _x ∈ S, r^m := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, r^(shortcutOddCount n x+extraOdds n) := by
        refine sum_le_sum fun x h => pow_le_pow_right₀ g ?_
        have := p x h
        unfold m
        omega
      _ ≤ ∑ x ∈ range (2^n*1), r^(shortcutOddCount n x+extraOdds n) :=
        sum_le_sum_of_subset_of_nonneg (by simpa only [mul_one] using a)
          fun _ _ _ => by unfold r; positivity
      _ = _ := by
        simp_rw [pow_add]
        rw [← sum_mul,sum_shortcutOddCount_pow_dyadic,one_smul]
  have c : ((1+r)^n)^20 ≤ 524272^n * (r^m)^20 := by
    have b : (1+r)^680 ≤ 524272^34 * r^429 := by
      rw [show 1+r=27/10 by norm_num [r], show r=17/10 from rfl,
        div_pow,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (show (27:ℕ)^680*10^429 ≤ 524272^34*17^429*10^680 by decide +kernel)
    have w := pow_le_pow_left₀ (by unfold r;positivity) b n
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at w
    by_contra! h
    have v := pow_lt_pow_left₀ h (by unfold r; positivity) (by decide : (34:ℕ) ≠ 0)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      show n*34=34*n by omega, show n*(20*34)=680*n by omega] at v
    exact v.not_ge (w.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ g (by unfold m;omega)) (by positivity)))
  have d : 0 < r := by norm_num [r]
  have w := pow_le_pow_left₀ (by positivity) z 20
  rw [mul_pow,mul_pow] at w
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (r^m)^20)
  refine w.trans ((mul_le_mul c (pow_le_pow_left₀ (by positivity) (extra_tilt n) 20)
    (by positivity) (by positivity)).trans_eq ?_)
  ring

noncomputable def rareInputs (n : ℕ) := (range (2^n)).filter fun y =>
  429*n < 680*(shortcutOddCount n y+extraOdds n)

lemma rareInputs_bound (n : ℕ) :
    ((rareInputs n).card:ℝ)^20 ≤ 524272^n*(160*(n+1:ℝ))^20 :=
  rare_prefix (filter_subset ..) (fun _ m => (mem_filter.mp m).2)

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## Weighted first records

Charge a whole shell of starts to the harmonic mass of the
low targets. Only the inequality at one strict record per path
is used. No lower bound on positive weights is required.
-/

theorem weighted_records (s : S ⊆ Ico N (2*N)) (w : ∀ y, 0 ≤ f y)
    (b : ∀ x ∈ S, ∃ t ≤ L, ∃ y ∈ Icc 1 H, RecordAt t x y ∧ f x ≤ f y) :
    ∑ x ∈ S, f x ≤ 6*(L+1)^2*N*harmonicSum f H := by
  let g (t x y : ℕ) := if RecordAt t x y then f y else 0
  have p (t x y : ℕ) : 0 ≤ g t x y := by unfold g;split;exact w y;exact le_rfl
  have e (x : ℕ) (u : x ∈ S) : f x ≤ ∑ t ∈ range (L+1), ∑ y ∈ Icc 1 H, g t x y := by
    obtain ⟨t,h,y,m,v,a⟩ := b x u
    calc
      _ ≤ g t x y := by unfold g; rwa [ite_eq_left v]
      _ ≤ ∑ z ∈ Icc 1 H, g t x z := single_le_sum (fun z _ => p t x z) m
      _ ≤ _ := single_le_sum (f:=fun i => ∑ z ∈ Icc 1 H, g i x z)
        (fun i _ => sum_nonneg fun z _ => p i x z) (mem_range.mpr (Nat.lt_succ_of_le h))
  have r (t : ℕ) (l : t ∈ range (L+1)) (y : ℕ) (m : y ∈ Icc 1 H) :
      ∑ x ∈ S, g t x y ≤ 6*(L+1)*N*(f y/y) := by
    have j : (t:ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp l))
    have v := record_count ((filter_subset (fun x => RecordAt t x y) S).trans s)
      (mem_Icc.mp m).1 (fun _ q => (mem_filter.mp q).2)
    unfold g
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right v (w y)).trans ?_
    rw [mul_assoc,one_div,inv_mul_eq_div]
    gcongr
    exact div_nonneg (w y) (by positivity)
  have a := sum_le_sum e
  rw [sum_comm] at a
  refine a.trans (le_trans (b:=∑ _i ∈ range (L+1), 6*(L+1)*N*harmonicSum f H) ?_ ?_)
  · refine sum_le_sum fun i l => ?_
    rw [sum_comm,harmonicSum,mul_sum]
    exact sum_le_sum (r i l)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

lemma weight_record (l : 0 < x)
    (w : ∀ i ≤ L, f x ≤ f (T^[i] x)) (e : T^[L] x ≤ H) :
    ∃ t ≤ L, ∃ y ∈ Icc 1 (min x H), RecordAt t x y ∧ f x ≤ f y := by
  have u : ∃ t, T^[t] x ≤ H := ⟨L,e⟩
  let t := Nat.find u
  have b : t ≤ L := Nat.find_min' u e
  have q : T^[t] x ≤ H := Nat.find_spec u
  have v : RecordAt t x (T^[t] x) :=
    ⟨rfl,fun _ m => q.trans_lt (lt_of_not_ge (Nat.find_min u m))⟩
  exact ⟨t,b,_,mem_Icc.mpr ⟨shortcutIterate_pos l t,le_min v.start q⟩,v,w t b⟩

theorem upper_shell (v : x < 2^(n))
    (p : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (w : ∀ y ∈ Ioc (x/2) x, ∀ i ≤ n, f y ≤ f (T^[i] y)) :
    ∑ y ∈ Ioc (x/2) x, f y ≤ (∑ y ∈ rareInputs n, f y) +
      6*((n:ℝ)+1)^2*(x/2+1:ℕ)*harmonicSum f (min x (smallImage n)) := by
  let A := Ioc (x/2) x
  let Q (y : ℕ) := 429*n < 680*(shortcutOddCount n y+extraOdds n)
  have a : A ⊆ range (2^(n)) :=
    fun _ m => mem_range.mpr ((mem_Ioc.mp m).2.trans_lt v)
  have g : A ⊆ Ico (x/2+1) (2*(x/2+1)) :=
    fun _ m => mem_Ico.mpr (by have := mem_Ioc.mp m; omega)
  rw [← sum_filter_add_sum_filter_not A Q]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter Q a) (fun y _ _ => (p y).1)
  have d (y : ℕ) (u : y ∈ A.filter fun z => ¬Q z) :
      ∃ t ≤ n, ∃ z ∈ Icc 1 (min x (smallImage n)), RecordAt t y z ∧ f y ≤ f z := by
    obtain ⟨h,r⟩ := mem_filter.mp u
    obtain ⟨j,l⟩ := mem_Ioc.mp h
    obtain ⟨t,i,z,b,e,k⟩ := weight_record (by omega : 0 < y) (w y h)
      (narrow_image (by have := mem_range.mp (a h);omega : y < 32*2^n) le_rfl (le_of_not_gt r))
    exact ⟨t,i,z,mem_Icc.mpr (by have := mem_Icc.mp b;omega),e,k⟩
  have c := weighted_records ((filter_subset _ A).trans g) (fun y => (p y).1) d
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using c

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## Two local estimates at the peak of a cumulative profile

Use only the one-sided comparison up to x to bound its date.
A comparison through (3*x+1)/2 will force the sign as well.
-/

structure RisingPeak (f : ℕ → ℝ) (a x : ℕ) (c : ℝ) : Prop where
  positive : 0 < c
  start : 0 < a
  order : a ≤ x
  bounds : ∀ y, 0 ≤ f y ∧ f y ≤ 1
  low : ∀ {y : ℕ}, y ≤ x → harmonicSum f y ≤ 2*c*y
  half : c * (x:ℝ)^2 ≤ 4 * ∑ y ∈ Ioc (x/2) x, f y

lemma RisingPeak.xpos (p : RisingPeak f a x c) : 0 < x := p.start.trans_le p.order

structure PeakAtBarrier (f : ℕ → ℝ) (a x : ℕ) (c : ℝ) : Prop where
  positive : 0 < c
  start : 0 < a
  order : a ≤ x
  bounds : ∀ y, 0 ≤ f y ∧ f y ≤ 1
  early : ∀ y, 0 < y → y < a → f y = 0
  value : harmonicSum f x = c * scaleBarrier a x
  before : ∀ y ≤ x, harmonicSum f y ≤ c * scaleBarrier a y

lemma PeakAtBarrier.low (p : PeakAtBarrier f a x c) (l : y ≤ x) :
    harmonicSum f y ≤ 2*c*y := by
  rcases lt_or_ge y a with q|q
  · rw [harmonic_below_min p.early q]
    have := p.positive
    positivity
  have b : Real.sqrt a * Real.sqrt y ≤ (y:ℝ) := by
    simpa only [Real.mul_self_sqrt (Nat.cast_nonneg y)] using mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr q)) (Real.sqrt_nonneg y)
  have := p.before y l
  unfold scaleBarrier at this
  linarith only [this,mul_le_mul_of_nonneg_left b p.positive.le]

lemma PeakAtBarrier.half (p : PeakAtBarrier f a x c) :
    c * (x:ℝ)^2 ≤ 4 * ∑ y ∈ Ioc (x/2) x, f y := by
  have e := p.value
  rw [harmonic_half_shell] at e
  have u : c*x/2 ≤ ∑ y ∈ Ioc (x/2) x, f y/y := by
    linarith only [e,p.before (x/2) (by omega),mul_le_mul_of_nonneg_left (half_gap a x)
      p.positive.le]
  have z : (∑ y ∈ Ioc (x/2) x, f y/y)*(x:ℝ) ≤
      2 * ∑ y ∈ Ioc (x/2) x, f y := by
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun y m => ?_
    have l := (mem_Ioc.mp m).1
    have d : 0 < y := by omega
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have r : (x:ℝ) ≤ 2*y := by exact_mod_cast (show x ≤ 2*y by omega)
    linarith only [mul_le_mul_of_nonneg_left r (p.bounds y).1]
  linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) x),z]


lemma PeakAtBarrier.rising (p : PeakAtBarrier f a x c) : RisingPeak f a x c :=
  ⟨p.positive,p.start,p.order,p.bounds,fun {_} => p.low,p.half⟩

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A peak has to charge the same rare set for every profile

At the maximizing height x the low record error is at most
3/32 of the quantity being bounded. The constants hold at
every binary length, including the small ones.
-/

def peakBlock (x : ℕ) := Nat.log 2 x / 20 + 1
def peakBits (x : ℕ) := Nat.log 2 x + 1

lemma peak_low (p : 0 < x) : 2^(peakBits x) ≤ 2*x := by
  rw [peakBits,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ p.ne')

lemma peak_high (x : ℕ) : x < 2^(20*peakBlock x) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold peakBlock;omega))

lemma peak_bits_high (x : ℕ) : x < 2^(peakBits x) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) x

lemma peak_image (p : RisingPeak f a x c) (h : peakBits x = n) :
    (n+1:ℝ)^2*harmonicSum f (min x (smallImage n)) ≤ c*x/64 := by
  have t : 256*(n+1:ℝ)^2*(smallImage n:ℝ) ≤ 2*x := by
    exact_mod_cast ((Nat.mul_div_le (2^n) (256*(n+1)^2)).trans
      (by rw [← h];exact peak_low p.xpos))
  have u := p.low (y:=min x (smallImage n)) (min_le_left ..)
  have w : (↑(min x (smallImage n)):ℝ) ≤ smallImage n :=
    Nat.cast_le.mpr (min_le_right ..)
  have v := u.trans (mul_le_mul_of_nonneg_left w (by have := p.positive;positivity))
  linarith only [mul_le_mul_of_nonneg_left t p.positive.le,
    mul_le_mul_of_nonneg_left v (sq_nonneg (n+1:ℝ))]

lemma record_budget (p : RisingPeak f a x c) (h : peakBits x = n) :
    6*(n+1:ℝ)^2*(x/2+1:ℕ)*harmonicSum f (min x (smallImage n)) ≤
      3/32*c*x^2 := by
  have g : ((x/2+1:ℕ):ℝ) ≤ x := by
    exact_mod_cast (show x/2+1 ≤ x by have := p.xpos; omega)
  have w := mul_le_mul g (peak_image p h) (mul_nonneg (sq_nonneg _)
    (harmonic_nonneg (fun y => (p.bounds y).1) _)) (Nat.cast_nonneg _)
  linarith only [w]

theorem peak_charge (p : RisingPeak f a x c) (h : peakBits x = n)
    (w : ∀ y ∈ Ioc (x/2) x, ∀ i ≤ n, f y ≤ f (T^[i] y)) :
    c*(x:ℝ)^2 ≤ 8 * ∑ y ∈ rareInputs n, f y := by
  have z := upper_shell (by rw [← h];exact peak_bits_high x : x < 2^n) p.bounds w
  have u := p.positive
  linarith only [z,p.half,record_budget p h,show 0 ≤ c*(x:ℝ)^2 by positivity]

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A convergent account with an explicit tail

The price is paid once per binary length, regardless of how
many peaks of the family have that length.
-/

noncomputable def peakRent (n : ℕ) := (64:ℝ)*2^(n/20)/2^n

lemma peakRent_pos (n : ℕ) : 0 < peakRent n := by unfold peakRent; positivity

noncomputable def peakRatio : ℝ := 899999/900000

lemma peakRatio_pos : 0 < peakRatio := by norm_num [peakRatio]

lemma peak_moment (n : ℕ) : peakRent n * (rareInputs n).card ≤
    10240*(n+1:ℝ)*peakRatio^n := by
  have b := peakRatio_pos
  have t : ((2:ℝ)^(n/20))^20 ≤ 2^n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have u : (2:ℝ)^n*524272^n ≤ ((2:ℝ)^n)^20*(peakRatio^n)^20 := by
    rw [← mul_pow,← pow_mul,← pow_mul,mul_comm n 20,pow_mul,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [peakRatio]) _
  have g : (2:ℝ)^(n/20) * (rareInputs n).card ≤ 2^n * (160*(n+1:ℝ)*peakRatio^n) := by
    by_contra! h
    apply (pow_lt_pow_left₀ h (by positivity) (by decide : (20:ℕ) ≠ 0)).not_ge
    rw [mul_pow,mul_pow,mul_pow]
    refine (mul_le_mul t (rareInputs_bound n) (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc,mul_right_comm _ _ ((peakRatio^n)^20)]
    exact mul_le_mul_of_nonneg_right u (by positivity)
  rw [peakRent,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [g]

noncomputable def peakAfter (n : ℕ) : ℝ :=
  10240*900000*(900000+n:ℝ)*peakRatio^n

lemma peakAfter_step (n : ℕ) :
    peakRent n * (rareInputs n).card + peakAfter (n+1) ≤ peakAfter n := by
  refine (add_le_add_left (peak_moment n) _).trans_eq ?_
  unfold peakAfter
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  generalize peakRatio^n = w
  unfold peakRatio
  ring

lemma peak_range (m n : ℕ) :
    ∑ i ∈ range n, peakRent (m+i) * (rareInputs (m+i)).card ≤ peakAfter m := by
  have g (k : ℕ) : (∑ i ∈ range k, peakRent (m+i) * (rareInputs (m+i)).card) +
      peakAfter (m+k) ≤ peakAfter m := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [sum_range_succ,← Nat.add_assoc,add_assoc]
      exact (add_le_add_right (peakAfter_step (m+k)) _).trans h
  have := peakRatio_pos
  exact (le_add_of_nonneg_right (by unfold peakAfter; positivity)).trans (g n)

theorem peakRent_summable :
    Summable fun n : ℕ => peakRent n * (rareInputs n).card := by
  apply summable_of_sum_range_le (c:=peakAfter 0)
    (fun n => mul_nonneg (peakRent_pos n).le (Nat.cast_nonneg _))
  intro n
  simpa only [zero_add] using peak_range 0 n

noncomputable def peakBudget : ℝ := ∑' n, peakRent n * (rareInputs n).card

lemma peakBudget_nn : 0 ≤ peakBudget :=
  tsum_nonneg fun n => mul_nonneg (peakRent_pos n).le (Nat.cast_nonneg _)

theorem peakBudget_bound : peakBudget ≤ 2^53 := by
  apply le_of_tendsto' peakRent_summable.hasSum.tendsto_sum_nat
  intro n
  simpa only [zero_add] using (peak_range 0 n).trans
    (show peakAfter 0 ≤ 2^53 by norm_num [peakAfter])

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A convergent account with weight x·2^(peakBlock x)

The block number gives a weight between x^(1/20) and
2*x^(1/20). Keep the power of two in the finite calculation.
-/

lemma peak_price (p : RisingPeak f a x c) (h : peakBits x = n)
    (base : f a ≤ 2*c*(a:ℝ)^2) (mass : c*(x:ℝ)^2 ≤ 8*B) :
    f a*x*2^(peakBlock x)/(a:ℝ)^2 ≤ peakRent n * B := by
  have t := p.start
  have l := p.xpos
  have q : (2:ℝ)^n ≤ 2*x := by rw [← h]; exact_mod_cast peak_low l
  have r : (2:ℝ)^(peakBlock x) ≤ 2^(n/20+1) :=
    pow_le_pow_right₀ (by norm_num) (by unfold peakBits at h;unfold peakBlock;omega)
  rw [pow_succ] at r
  have u : (2:ℝ)^peakBlock x * 2^n ≤ 4*2^(n/20)*x := by
    linarith only [mul_le_mul r q (by positivity) (by positivity)]
  have d : 0 ≤ c := p.positive.le
  calc
    _ ≤ 2*c*x*2^(peakBlock x) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right base (show 0 ≤ (x:ℝ)*2^(peakBlock x) by positivity)]
    _ ≤ _ := by
      rw [peakRent,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ 2*c*x by positivity),
        mul_le_mul_of_nonneg_left mass (show 0 ≤ (2:ℝ)^(n/20) by positivity)]

theorem peak_bill (p : RisingPeak f a x c) (h : peakBits x = n)
    (base : f a ≤ 2*c*(a:ℝ)^2)
    (w : ∀ y ∈ Ioc (x/2) x, ∀ i ≤ n, f y ≤ f (T^[i] y)) :
    f a*x*2^(peakBlock x)/(a:ℝ)^2 ≤ peakRent n * ∑ y ∈ rareInputs n, f y :=
  peak_price p h base (peak_charge p h w)

lemma RisingPeak.bill (p : RisingPeak f a x c)
    (base : f a ≤ 2*c*(a:ℝ)^2)
    (w : ∀ y ∈ Ioc (x/2) x, ∀ i ≤ peakBits x, f y ≤ f (T^[i] y)) :
    f a*x*2^(peakBlock x) ≤ peakBudget*(a:ℝ)^2 := by
  have b := p.start
  apply (div_le_iff₀ (by positivity : 0 < (a:ℝ)^2)).mp
  refine (peak_bill p rfl base w).trans ((mul_le_mul_of_nonneg_left
    ?_ (peakRent_pos _).le).trans
      (peakRent_summable.le_tsum (peakBits x) fun n _ =>
        mul_nonneg (peakRent_pos n).le (Nat.cast_nonneg _)))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=rareInputs (peakBits x))
    fun y _ => (p.bounds y).2

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A single finite bound for arbitrary disjoint profiles

No convergence rate of the starting distribution enters.
The proof groups the peaks by height before summing.
-/

theorem allotted {F : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {b : ℕ → ℕ}
    (p : ∀ a ∈ S, RisingPeak (F a) a (b a) (v a))
    (h : ∀ a ∈ S, F a a*b a*2^(peakBlock (b a))/(a:ℝ)^2 ≤
      peakRent (peakBits (b a)) * ∑ y ∈ rareInputs (peakBits (b a)), F a y)
    (s : ∀ y, ∑ a ∈ S, F a y ≤ 1) :
    ∑ a ∈ S, F a a*b a*2^(peakBlock (b a))/(a:ℝ)^2 ≤ peakBudget := by
  let u := fun a => peakBits (b a)
  have e : ∀ a ∈ S, u a ∈ S.image u := fun _ h => mem_image_of_mem u h
  have t := sum_le_sum h
  refine t.trans ?_
  rw [← sum_fiberwise_of_maps_to e (fun a =>
    peakRent (peakBits (b a)) * ∑ y ∈ rareInputs (peakBits (b a)), F a y)]
  refine le_trans ?_ (peakRent_summable.sum_le_tsum (S.image u)
    fun n _ => mul_nonneg (peakRent_pos n).le (Nat.cast_nonneg _))
  refine sum_le_sum fun n _ => ?_
  let G := S.filter fun a => u a = n
  calc
    _ = ∑ a ∈ G, peakRent n * ∑ y ∈ rareInputs n, F a y := by
      exact sum_congr rfl fun a h => by rw [show peakBits (b a) = n from (mem_filter.mp h).2]
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (peakRent_pos n).le
      have g (y : ℕ) : ∑ a ∈ G, F a y ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ S)
          (fun a h _ => ((p a h).bounds y).1)).trans (s y)
      simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=rareInputs n)
        fun y _ => g y

theorem peak_multiple {F : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {b : ℕ → ℕ}
    (p : ∀ a ∈ S, RisingPeak (F a) a (b a) (v a))
    (base : ∀ a ∈ S, F a a ≤ 2*v a*(a:ℝ)^2)
    (w : ∀ a ∈ S, ∀ y ∈ Ioc (b a/2) (b a),
      ∀ i ≤ peakBits (b a), F a y ≤ F a (T^[i] y))
    (s : ∀ y, ∑ a ∈ S, F a y ≤ 1) :
    ∑ a ∈ S, F a a*b a*2^(peakBlock (b a))/(a:ℝ)^2 ≤ peakBudget :=
  allotted p (fun a h => peak_bill (p a h) rfl (base a h) (w a h)) s

lemma date_power (l : 0 ≤ c) (h : c*x*2^(peakBlock x) ≤ peakBudget*(a:ℝ)^2) :
    c^20*(x:ℝ)^21 ≤ peakBudget^20 * (a:ℝ)^40 := by
  have t : (x:ℝ) ≤ (2^(peakBlock x):ℝ)^20 := by
    rw [← pow_mul,mul_comm (peakBlock x)]
    exact_mod_cast (peak_high x).le
  have r := pow_le_pow_left₀ (by positivity) h 20
  rw [mul_pow,mul_pow,mul_pow,← pow_mul (a:ℝ)] at r
  calc
    _ = c^20*x^20*(x:ℝ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left t (by positivity)).trans r

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A conversion from counts to a harmonic upper bound

This version of summation by parts allows positive integer
indicators and fractional weights in the same statement.
-/

noncomputable def rawMass (f : ℕ → ℝ) (x : ℕ) := ∑ y ∈ Icc 1 x, f y

lemma mass_end (f : ℕ → ℝ) (x : ℕ) :
    rawMass f (x+1) = rawMass f x + f (x+1) := by
  have e : Icc 1 (x+1) = insert (x+1) (Icc 1 x) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  rw [rawMass,rawMass,e,sum_insert (by simp),add_comm]

lemma mass_split (f : ℕ → ℝ) (l : y ≤ x) :
    rawMass f x = rawMass f y + ∑ z ∈ Ioc y x, f z := by
  have u : Icc 1 x = Icc 1 y ∪ Ioc y x := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  rw [rawMass,rawMass,u,sum_union]
  exact disjoint_left.mpr fun _ m b => (mem_Ioc.mp b).1.not_ge (mem_Icc.mp m).2

lemma mass_harmonic_partial (l : 0 ≤ c) (h : ∀ y ≤ x, rawMass f y ≤ c*(y:ℝ)^2) :
    harmonicSum f x ≤ c*x + rawMass f x/x := by
  induction x with
  | zero => simp [harmonicSum]
  | succ x ih =>
    have e : harmonicSum f (x+1) = harmonicSum f x + f (x+1)/(x+1:ℕ) :=
      mass_end (fun y => f y / y) x
    have r := ih (fun y b => h y (by omega))
    rw [e,mass_end,add_div,Nat.cast_succ]
    rcases Nat.eq_zero_or_pos x with a|a
    · simp [a,rawMass,harmonicSum,l]
    have w : rawMass f x/(x:ℝ) ≤ c + rawMass f x/(x+1:ℝ) := by
      field_simp
      linarith only [h x (by omega),mul_nonneg l (Nat.cast_nonneg (α:=ℝ) x)]
    linarith only [r,w]

lemma mass_harmonic (l : 0 ≤ c) (h : ∀ y ≤ x, rawMass f y ≤ c*(y:ℝ)^2) :
    harmonicSum f x ≤ 2*c*x := by
  rcases Nat.eq_zero_or_pos x with rfl|a
  · simp [harmonicSum]
  have e : rawMass f x/(x:ℝ) ≤ c*x := by
    rw [div_le_iff₀ (by positivity),mul_assoc,← sq]
    exact h x le_rfl
  linarith only [e,mass_harmonic_partial l h]

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A discrete barrier for ordinary counts

With u=floor(x/2), v=2x-u, the error in replacing
3u²+v² by 3x² is exactly the parity bit. The constant
term of the barrier absorbs it already at a=4.
-/

noncomputable def countShape (a x : ℕ) := (x:ℝ)^2 - (a:ℝ)^2/8

lemma countShape_pos (h : 4 ≤ a) (l : a ≤ x) : 0 < countShape a x := by
  have t : (4:ℝ) ≤ a := by exact_mod_cast h
  have g : (a:ℝ)^2 ≤ (x:ℝ)^2 := by gcongr
  unfold countShape
  nlinarith only [t,g]

lemma countShape_half (h : 4 ≤ a) (l : a ≤ x) : 0 ≤ countShape a (x/2) := by
  have r : 3*(a:ℝ) ≤ 8*(x/2:ℕ) := by exact_mod_cast (show 3*a ≤ 8*(x/2) by omega)
  have w := pow_le_pow_left₀ (by positivity) r 2
  unfold countShape
  linarith only [w,sq_nonneg (a:ℝ)]

lemma countShape_step (h : 4 ≤ a) (x : ℕ) :
    3*countShape a (x/2) + countShape a ((3*x+1)/2) + (a:ℝ)^2/16 ≤
      3 * countShape a x := by
  let u := x/2
  have v : (↑((3*x+1)/2:ℕ):ℝ) = 2*x-u := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show (3*x+1)/2 + u = 2*x by unfold u; omega)
  have w : ((x:ℝ) - 2*u)^2 ≤ 1 := by
    have d : 2*(u:ℝ) ≤ x := by exact_mod_cast (show 2*u ≤ x by unfold u;omega)
    have e : (x:ℝ) ≤ 2*u+1 := by exact_mod_cast (show x ≤ 2*u+1 by unfold u;omega)
    exact (pow_le_pow_left₀ (sub_nonneg.mpr d) (show (x:ℝ)-2*u ≤ 1 by linarith) 2).trans_eq
      (one_pow _)
  have g : (4:ℝ)^2 ≤ (a:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left h 2
  unfold countShape
  rw [v]
  unfold u at *
  linarith only [w,g]

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A sign without survival weights, denominators or limits

Every even input through x pays one different image through x/2.
Every odd input pays one different image 2 mod 3 through v.
-/

noncomputable def tritMass (f : ℕ → ℝ) (x : ℕ) :=
  ∑ y ∈ Icc 1 x with y%3=2, f y

noncomputable def countContrast (f : ℕ → ℝ) (x : ℕ) :=
  3 * tritMass f x - rawMass f x

theorem count_push (g : ∀ y, 0 ≤ f y) (r : ∀ y ∈ Icc 1 x, f y ≤ f (T y)) :
    rawMass f x ≤ rawMass f (x/2) + tritMass f ((3*x+1)/2) := by
  rw [rawMass,rawMass,tritMass,← sum_filter_add_sum_filter_not (Icc 1 x) Even]
  apply add_le_add
  · refine sum_le_sum_of_injOn T ?_ ?_ (fun _ m => r _ (mem_filter.mp m).1)
      (fun y _ _ => g y)
    · intro u a v b e
      rw [T,T,ite_eq_left (mem_filter.mp a).2,ite_eq_left (mem_filter.mp b).2] at e
      have hu := Nat.even_iff.mp (mem_filter.mp a).2
      have hv := Nat.even_iff.mp (mem_filter.mp b).2
      omega
    intro i m
    obtain ⟨y,h,rfl⟩ := mem_image.mp m
    rw [T,ite_eq_left (mem_filter.mp h).2]
    simp only [mem_filter,mem_Icc,Nat.even_iff] at h ⊢
    omega
  refine sum_le_sum_of_injOn T ?_ ?_ (fun _ m => r _ (mem_filter.mp m).1)
    (fun y _ _ => g y)
  · intro u a v b e
    rw [T,T,ite_eq_right (mem_filter.mp a).2,ite_eq_right (mem_filter.mp b).2] at e
    omega
  intro i m
  obtain ⟨y,h,rfl⟩ := mem_image.mp m
  rw [T,ite_eq_right (mem_filter.mp h).2]
  simp only [mem_filter,mem_Icc,Nat.even_iff] at h ⊢
  omega

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

structure PeakByCount (f : ℕ → ℝ) (a x U : ℕ) (c : ℝ) : Prop where
  positive : 0 < c
  start : 4 ≤ a
  order : a ≤ x
  top : x ≤ U
  bounds : ∀ y, 0 ≤ f y ∧ f y ≤ 1
  early : ∀ y, 0 < y → y < a → f y = 0
  value : rawMass f x = c * countShape a x
  before : ∀ y ∈ Icc a U, rawMass f y ≤ c * countShape a y

lemma easy_count (w : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (g : 0 < a) :
    f a ≤ rawMass f a :=
  single_le_sum (f:=f) (fun y _ => (w y).1) (mem_Icc.mpr ⟨g,le_rfl⟩)

lemma PeakByCount.before' (p : PeakByCount f a x U c) (l : y ≤ U)
    (b : 0 ≤ countShape a y) : rawMass f y ≤ c * countShape a y := by
  rcases le_or_gt a y with h|h
  · exact p.before y (mem_Icc.mpr ⟨h,l⟩)
  have e : rawMass f y = 0 := sum_eq_zero fun i m =>
    p.early i (mem_Icc.mp m).1 ((mem_Icc.mp m).2.trans_lt h)
  rw [e]
  exact mul_nonneg p.positive.le b

lemma PeakByCount.sq (p : PeakByCount f a x U c) (l : y ≤ U) :
    rawMass f y ≤ c * (y:ℝ)^2 := by
  rcases le_or_gt a y with h|h
  · exact (p.before _ (mem_Icc.mpr ⟨h,l⟩)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) p.positive.le)
  have e : rawMass f y = 0 := sum_eq_zero fun i m =>
    p.early i (mem_Icc.mp m).1 ((mem_Icc.mp m).2.trans_lt h)
  rw [e]
  exact mul_nonneg p.positive.le (sq_nonneg _)

lemma PeakByCount.base (p : PeakByCount f a x U c) :
    f a ≤ c * (a:ℝ)^2 :=
  (easy_count p.bounds (lt_of_lt_of_le (by decide : 0 < 4) p.start)).trans
    (p.sq (p.order.trans p.top))

lemma PeakByCount.at_base (p : PeakByCount f a x U c) :
    8*f a ≤ 7*c*(a:ℝ)^2 := by
  have u := (easy_count p.bounds (lt_of_lt_of_le (by decide : 0 < 4) p.start)).trans
    (p.before _ (mem_Icc.mpr ⟨le_rfl,p.order.trans p.top⟩))
  unfold countShape at u
  linarith only [u]

lemma PeakByCount.half3 (p : PeakByCount f a x U c) :
    3/4*c*(x:ℝ)^2 ≤ ∑ y ∈ Ioc (x/2) x, f y := by
  have v := p.value
  have e := p.before' ((Nat.div_le_self x 2).trans p.top) (countShape_half p.start p.order)
  rw [mass_split f (by omega : x/2 ≤ x)] at v
  have q : 2*(↑(x/2:ℕ):ℝ) ≤ x := by exact_mod_cast (show 2*(x/2) ≤ x by omega)
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q 2) p.positive.le
  unfold countShape at e v
  linarith only [v,e,t]

lemma PeakByCount.rising (p : PeakByCount f a x U c) : RisingPeak f a x c := by
  refine ⟨p.positive,lt_of_lt_of_le (by decide) p.start,p.order,p.bounds,
    fun {_} h => mass_harmonic p.positive.le (fun _ l => p.sq (l.trans (h.trans p.top))),?_⟩
  linarith only [p.half3,mul_nonneg p.positive.le (sq_nonneg (x:ℝ))]

theorem count_maximum (h : 4 ≤ a) (l : a ≤ U) (t : 0 < f a)
    (w : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (v : ∀ y, 0 < y → y < a → f y = 0) :
    ∃ x c, PeakByCount f a x U c := by
  let z := fun y => rawMass f y / countShape a y
  have g : a ∈ Icc a U := mem_Icc.mpr ⟨le_rfl,l⟩
  obtain ⟨x,b,p⟩ := exists_max_image (Icc a U) z ⟨a,g⟩
  obtain ⟨q,r⟩ := mem_Icc.mp b
  have u : 0 < z x := lt_of_lt_of_le (div_pos
    (t.trans_le (easy_count w (by omega))) (countShape_pos h le_rfl)) (p a g)
  refine ⟨x,z x,u,h,q,r,w,v,(div_mul_cancel₀ _ (countShape_pos h q).ne').symm,?_⟩
  exact fun y m => (div_le_iff₀ (countShape_pos h (mem_Icc.mp m).1)).mp (p _ m)

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A sign in one unweighted residue class

The hypothesis on transfer is forward only. For the basic
quadratic window it is needed only within the tested interval.
-/

lemma PeakByCount.earliest (p : PeakByCount f a x U c) :
    f a*((3*x+1)/2:ℕ) ≤ (a:ℝ)^2 := by
  let v := (3*x+1)/2
  have b : (4:ℝ) ≤ a := by exact_mod_cast p.start
  have l : (0:ℝ) < x := by exact_mod_cast p.rising.xpos
  rcases lt_or_ge x 10 with h|h
  · have u : (v:ℝ) ≤ 14 := by exact_mod_cast (show v ≤ 14 by unfold v;omega)
    exact (mul_le_of_le_one_left (by positivity) (p.bounds a).2).trans
      (u.trans (by nlinarith only [b]))
  have q : ∑ y ∈ Ioc (x/2) x, f y ≤ ((x - x/2:ℕ):ℝ) := by
    refine (sum_le_sum (s:=Ioc (x/2) x) (fun y _ => (p.bounds y).2)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  have g : 2*(((x-x/2):ℕ):ℝ) ≤ x+1 := by exact_mod_cast (show 2*(x-x/2) ≤ x+1 by omega)
  have w : 3*c*(x:ℝ)^2 ≤ 2*(x+1:ℝ) := by linarith only [g,q,p.half3]
  have r : 12*f a*(x:ℝ)^2 ≤ 7*(a:ℝ)^2*(x+1) := by
    linarith only [mul_le_mul_of_nonneg_right p.at_base (sq_nonneg (x:ℝ)),
      mul_le_mul_of_nonneg_right w (sq_nonneg (a:ℝ))]
  have z : 2*(v:ℝ) ≤ 3*x+1 := by exact_mod_cast (show 2*v ≤ 3*x+1 by unfold v;omega)
  have d : 7*(x+1:ℝ)*(2*v) ≤ 24*(x:ℝ)^2 := by
    have j : (10:ℝ) ≤ x := by exact_mod_cast h
    nlinarith only [j,mul_le_mul_of_nonneg_left z (show 0 ≤ (x:ℝ)+1 by positivity)]
  change f a*v ≤ _
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 24*(x:ℝ)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) v),
    mul_le_mul_of_nonneg_left d (sq_nonneg (a:ℝ))]

lemma PeakByCount.contrast (p : PeakByCount f a x U c)
    (b : (3*x+1)/2 ≤ U) (t : ∀ y ∈ Icc 1 x, f y ≤ f (T y)) :
    f a ≤ 16*countContrast f ((3*x+1)/2) := by
  have u := p.before' ((Nat.div_le_self x 2).trans p.top) (countShape_half p.start p.order)
  have v := p.before _ (mem_Icc.mpr
    ⟨show a ≤ (3*x+1)/2 by have := p.order;omega,b⟩)
  have r := mul_le_mul_of_nonneg_left (countShape_step p.start x) p.positive.le
  unfold countContrast
  linarith only [r,p.value,u,v,p.base,count_push (fun y => (p.bounds y).1) t]

theorem finite_count_signal (h : 4 ≤ a) (l : a ≤ U) (t : 0 < f a)
    (w : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (v : ∀ y, 0 < y → y < a → f y = 0)
    (u : (a:ℝ)^2 ≤ f a*U) (g : ∀ y ∈ Icc 1 U, f y ≤ f (T y)) :
    ∃ x c, PeakByCount f a x U c ∧ (3*x+1)/2 ≤ U ∧
      f a ≤ 16*countContrast f ((3*x+1)/2) := by
  obtain ⟨x,c,p⟩ := count_maximum h l t w v
  have z : (3*x+1)/2 ≤ U := by
    exact_mod_cast (le_of_mul_le_mul_left (p.earliest.trans u) t)
  exact ⟨x,c,p,z,p.contrast z fun _ m =>
    g _ (mem_Icc.mpr ⟨(mem_Icc.mp m).1,(mem_Icc.mp m).2.trans p.top⟩)⟩

lemma all_forward (e : ∀ y, 0 < y → f y ≤ f (T y)) (l : 0 < x) (t : ℕ) :
    f x ≤ f (T^[t] x) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (e _ (shortcutIterate_pos l t))

lemma PeakByCount.late (p : PeakByCount f a x U c)
    (e : ∀ y, 0 < y → f y ≤ f (T y)) :
    f a*x*2^(peakBlock x) ≤ peakBudget*(a:ℝ)^2 := by
  have u : f a ≤ 2*c*(a:ℝ)^2 := by linarith only [p.base,(p.bounds a).1]
  exact p.rising.bill u fun y m i _ => all_forward e
    (by have := (mem_Ioc.mp m).1;omega : 0 < y) i

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A maximal bound on dyadic prefixes

Scale the multiplicative slope at date t by 2^t. After its
first threshold crossing, keep the threshold permanently.
Each unclipped parent has one child of each parity.
-/

def BigSlope (A B t x : ℕ) :=
  ∃ i ≤ t, A * 2^i ≤ B * 3^shortcutOddCount i x

noncomputable def clippedSlope (A B t x : ℕ) :=
  if BigSlope A B t x then A*2^t else B*3^shortcutOddCount t x

variable {W V : ℕ}

lemma BigSlope.step (v : BigSlope W V t x) : BigSlope W V (t+1) x := by
  obtain ⟨i,u,q⟩ := v
  exact ⟨i,by omega,q⟩

lemma slope_siblings (W V t x : ℕ) :
    BigSlope W V t (x+2^t) ↔ BigSlope W V t x := by
  have g (i : ℕ) (u : i ≤ t) :
      shortcutOddCount i (x+2^t) = shortcutOddCount i x := by
    rw [show (2:ℕ)^t = 2^i*2^(t-i) by rw [← pow_add,Nat.add_sub_of_le u],
      shortcutOddCount_add_pow]
  constructor
  · rintro ⟨i,u,q⟩
    rw [g i u] at q
    exact ⟨i,u,q⟩
  rintro ⟨i,u,q⟩
  exact ⟨i,u,by rwa [g i u]⟩

lemma clipped_next (p : ¬ BigSlope W V t x) :
    clippedSlope W V (t+1) x ≤ V * 3^shortcutOddCount (t+1) x := by
  rw [clippedSlope]
  split
  · next v =>
      obtain ⟨i,u,q⟩ := v
      have l : t < i := lt_of_not_ge (fun e => p ⟨i,e,q⟩)
      rwa [show t+1=i by omega]
  exact le_rfl

lemma clipped_pair (W V t x : ℕ) :
    clippedSlope W V (t+1) x + clippedSlope W V (t+1) (x+2^t) ≤
      4 * clippedSlope W V t x := by
  by_cases h : BigSlope W V t x
  · rw [clippedSlope,clippedSlope,clippedSlope,ite_eq_left h.step,
      ite_eq_left ((slope_siblings W V t x).mpr h).step,ite_eq_left h]
    exact le_of_eq (by ring)
  refine (add_le_add (clipped_next h)
    (clipped_next (mt (slope_siblings W V t x).mp h))).trans ?_
  have e := child_parity t x
  have v := shortcutOddCount_add_pow t x 1
  rw [mul_one] at v
  rw [clippedSlope,ite_eq_right h,shortcutOddCount_succ_last,shortcutOddCount_succ_last t
    (x+2^t),v,pow_add,pow_add (3:ℕ)]
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] x) with w|w
  · rw [w,show shortcutStep^[t] (x+2^t) % 2 = 1 by omega]
    exact le_of_eq (by ring)
  rw [w,show shortcutStep^[t] (x+2^t) % 2 = 0 by omega]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

lemma clipped_total (W V t d : ℕ) :
    ∑ x ∈ range (2^t), clippedSlope W V t (d+x) ≤ 4^t * V := by
  induction t with
  | zero =>
    rw [pow_zero,sum_range_one,pow_zero,one_mul,clippedSlope]
    split
    · next q =>
        obtain ⟨i,u,v⟩ := q
        simpa [show i=0 by omega,shortcutOddCount] using v
    simp [shortcutOddCount]
  | succ t ih =>
    rw [pow_succ (n:=t),mul_two,sum_range_add,← sum_add_distrib]
    refine le_trans (b:=∑ x ∈ range (2^t), 4*clippedSlope W V t (d+x)) ?_ ?_
    · exact sum_le_sum fun x _ => by
        rw [Nat.add_comm (2^t) x,← add_assoc]
        exact clipped_pair W V t (d+x)
    rw [← mul_sum,pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ ih

lemma clipped_blocks (W V t d q : ℕ) :
    ∑ x ∈ range (q*2^t), clippedSlope W V t (d+x) ≤ q * 4^t * V := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,sum_range_add]
    simp_rw [← Nat.add_assoc d (q*2^t)]
    exact (Nat.add_le_add ih (clipped_total _ _ _ _)).trans_eq (by ring)

theorem maximal_slope {W V : ℕ}
    (v : S ⊆ Ico d (d+m*2^t)) (q : ∀ x ∈ S, BigSlope W V t x) :
    S.card * W ≤ m*2^t * V := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^t)
  calc
    _ = ∑ _x ∈ S, W*2^t := by rw [sum_const,smul_eq_mul,mul_assoc]
    _ = ∑ x ∈ S, clippedSlope W V t x :=
      sum_congr rfl fun x u => by rw [clippedSlope,ite_eq_left (q x u)]
    _ ≤ ∑ x ∈ Ico d (d+m*2^t), clippedSlope W V t x := sum_le_sum_of_subset v
    _ ≤ _ := by
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
      exact (clipped_blocks _ _ _ _ _).trans_eq (by rw [show (4:ℕ)=2*2 by decide,mul_pow];ring)

/-- All excursions from the dyadic block above the selected
ceiling before its binary digits run out, counted once each. -/
theorem maximal_height (v : S ⊆ range (2^t))
    (q : ∀ x ∈ S, ∃ i ≤ t, H < T^[i] x) :
    S.card * H ≤ 2*(2^t)^2 := by
  rw [show 2*((2:ℕ)^t)^2=2^t*(2*2^t) by ring]
  have r : S ⊆ Ico 0 (0+1*2^t) := fun y m =>
    mem_Ico.mpr ⟨Nat.zero_le _,by simpa using mem_range.mp (v m)⟩
  nth_rw 1 [← one_mul (2^t:ℕ)]
  refine maximal_slope r fun x m => ?_
  obtain ⟨i,u,e⟩ := q x m
  have g := (SquareRootClock.shortcut_affine_bounds x i).2
  rw [odds_count] at g
  refine ⟨i,u,?_⟩
  rw [mul_comm H,mul_comm (2*2^t)]
  refine ((Nat.mul_le_mul_left _ e.le).trans g).trans (Nat.mul_le_mul_left _ ?_)
  have := Nat.pow_le_pow_right (by decide : 0 < 2) u
  have := mem_range.mp (v m)
  omega

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A smaller clock for the same exceptional set

A prefix of length max (n-5) 0 suffices for the record
estimate. Rounding the upper half to a whole number of
slope periods then costs at most one sixteenth of x.
-/

def HighPrefix (H L x : ℕ) := ∃ i ≤ L, H < T^[i] x

lemma local_forward (e : ∀ y ∈ Icc 1 H, f y ≤ f (T y))
    (p : 0 < y) (l : ¬HighPrefix H L y) (t : ℕ) (u : t ≤ L) :
    f y ≤ f (T^[t] y) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (by omega)).trans (e _ (mem_Icc.mpr
      ⟨shortcutIterate_pos p t,le_of_not_gt (fun b => l ⟨t,by omega,b⟩)⟩))

noncomputable def highShell (H L x : ℕ) :=
  (Ioc (x/2) x).filter (HighPrefix H L)

theorem upper_cut (v : x < 32*2^L) (b : x < 2^n) (u : L ≤ n)
    (p : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (e : ∀ y ∈ Icc 1 H, f y ≤ f (T y)) :
    ∑ y ∈ Ioc (x/2) x, f y ≤ ((highShell H L x).card:ℝ) +
      (∑ y ∈ rareInputs n, f y) +
      6*((n:ℝ)+1)^2*(x/2+1:ℕ)*harmonicSum f (min x (smallImage n)) := by
  let A := (Ioc (x/2) x).filter fun y => ¬ HighPrefix H L y
  let Q (y : ℕ) := 429*n < 680*(shortcutOddCount n y+extraOdds n)
  have a : A ⊆ range (2^n) :=
    fun _ m => mem_range.mpr ((mem_Ioc.mp (mem_filter.mp m).1).2.trans_lt b)
  have g : A ⊆ Ico (x/2+1) (2*(x/2+1)) :=
    fun _ m => mem_Ico.mpr (by have := mem_Ioc.mp (mem_filter.mp m).1; omega)
  rw [← sum_filter_add_sum_filter_not (Ioc (x/2) x) (HighPrefix H L),add_assoc]
  apply add_le_add
  · have c := sum_le_sum (s:=highShell H L x) fun y _ => (p y).2
    simpa only [highShell,sum_const,nsmul_eq_mul,mul_one] using c
  rw [← sum_filter_add_sum_filter_not A Q]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter Q a) (fun y _ _ => (p y).1)
  have d (y : ℕ) (m : y ∈ A.filter fun z => ¬Q z) :
      ∃ t ≤ n, ∃ z ∈ Icc 1 (min x (smallImage n)), RecordAt t y z ∧ f y ≤ f z := by
    obtain ⟨h,r⟩ := mem_filter.mp m
    obtain ⟨j,l⟩ := mem_Ioc.mp (mem_filter.mp h).1
    have w : 0 < y := by omega
    obtain ⟨t,i,z,b,k,q⟩ := weight_record w (local_forward e w (mem_filter.mp h).2)
      (narrow_image (l.trans_lt v) u (le_of_not_gt r))
    exact ⟨t,i.trans u,z,mem_Icc.mpr (by have := mem_Icc.mp b;omega),k,q⟩
  have c := weighted_records ((filter_subset _ A).trans g) (fun y => (p y).1) d
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using c

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## Bounding a peak of a label known only up to the ceiling

A start above half the maximizing point can leave the labelled
region before reaching its low image. Charge it to its maximum
slope, with one payment for the entire clock.
-/

lemma highShell_periods (l : 16*2^L ≤ x) :
    256*(highShell H L x).card*H ≤ 153*x^2 := by
  let m := (x/2)/2^L + 1
  have t := Nat.lt_mul_div_succ (x/2) (by positivity : 0 < 2^L)
  have w : x/2 < m*2^L := by rw [mul_comm];exact t
  have b : 16*(m*2^L) ≤ 9*x := by
    unfold m
    rw [Nat.add_mul ((x/2)/2^L) 1,one_mul]
    have := Nat.div_mul_le_self (x/2) (2^L)
    omega
  have r : highShell H L x ⊆ Ico (x/2+1) (x/2+1+m*2^L) := by
    intro y h
    obtain ⟨i,u⟩ := mem_Ioc.mp (mem_filter.mp h).1
    exact mem_Ico.mpr (by omega)
  have f : ∀ y ∈ highShell H L x, BigSlope H (x+2^L) L y := by
    intro y h
    obtain ⟨i,u,e⟩ := (mem_filter.mp h).2
    have g := (SquareRootClock.shortcut_affine_bounds y i).2
    rw [odds_count] at g
    refine ⟨i,u,?_⟩
    rw [mul_comm H,mul_comm (x+2^L)]
    exact ((Nat.mul_le_mul_left _ e.le).trans g).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add (mem_Ioc.mp (mem_filter.mp h).1).2
        (Nat.pow_le_pow_right (by decide) u)))
  have d := Nat.mul_le_mul b (show 16*(x+2^L) ≤ 17*x by omega)
  linarith only [d,maximal_slope r f]

lemma highShell_size (l : x ≤ H) (q : 8 ≤ 7*c*(H:ℝ)) :
    ((highShell H (Nat.log 2 x-4) x).card:ℝ) ≤ 17/32*c*(x:ℝ)^2 := by
  let L := Nat.log 2 x-4
  let S := highShell H L x
  have f : 256*S.card*H ≤ 153*x^2 := by
    rcases lt_or_ge (Nat.log 2 x) 4 with h|h
    · have r : S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y m
        obtain ⟨i,b,e⟩ := (mem_filter.mp m).2
        have j : i = 0 := by unfold L at b;omega
        rw [j,Function.iterate_zero_apply] at e
        exact e.not_ge ((mem_Ioc.mp (mem_filter.mp m).1).2.trans l)
      rw [r,card_empty,mul_zero,zero_mul]
      exact Nat.zero_le _
    have z : x ≠ 0 := by intro e;rw [e,Nat.log_zero_right] at h;omega
    apply highShell_periods
    rw [show (16:ℕ)=2^4 by decide,← pow_add,show 4+L=Nat.log 2 x by unfold L;omega]
    exact Nat.pow_log_le_self _ z
  have g : 256*(S.card:ℝ)*H ≤ 153*(x:ℝ)^2 := by exact_mod_cast f
  change (S.card:ℝ) ≤ _
  have u : (0:ℝ) < H := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),mul_zero] at q
    norm_num at q
  apply le_of_mul_le_mul_right _ u
  linarith only [g,mul_le_mul_of_nonneg_right q (sq_nonneg (x:ℝ)),sq_nonneg (x:ℝ)]

lemma cut_charge (p : PeakByCount f a x H c) (h : peakBits x = n)
    (q : 8 ≤ 7*c*(H:ℝ)) (e : ∀ y ∈ Icc 1 H, f y ≤ f (T y)) :
    c*(x:ℝ)^2 ≤ 8 * ∑ y ∈ rareInputs n, f y := by
  let L := Nat.log 2 x-4
  have v : x < 32*2^L := by
    rw [show (32:ℕ)=2^5 by decide,← pow_add]
    exact (peak_bits_high x).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold L peakBits;omega))
  have b : L ≤ n := by unfold peakBits at h;unfold L;omega
  have z := upper_cut v (by rw [← h];exact peak_bits_high x : x < 2^n) b p.bounds e
  linarith only [p.half3,highShell_size p.top q,record_budget p.rising h,z]

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A ceiling and a forced surplus of inputs 2 mod 3

All comparisons with the successor stop at the ceiling H.
Distinct profiles can each choose their own ceiling.
-/

theorem cut_bill (p : PeakByCount f a x H c) (h : peakBits x = n)
    (u : (a:ℝ)^2 ≤ f a*H) (e : ∀ y ∈ Icc 1 H, f y ≤ f (T y)) :
    f a*x*2^(peakBlock x)/(a:ℝ)^2 ≤ peakRent n * ∑ y ∈ rareInputs n, f y := by
  have t := p.rising.start
  have v : 8 ≤ 7*c*(H:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (a:ℝ)^2 by positivity)
    linarith only [u,mul_le_mul_of_nonneg_right p.at_base (Nat.cast_nonneg (α:=ℝ) H)]
  exact peak_price p.rising h (by linarith only [p.base,(p.bounds a).1])
    (cut_charge p h v e)

structure LowLabel (f : ℕ → ℝ) (a H : ℕ) : Prop where
  start : 4 ≤ a
  positive : 0 < f a
  bounds : ∀ y, 0 ≤ f y ∧ f y ≤ 1
  early : ∀ y, 0 < y → y < a → f y = 0
  height : (a:ℝ)^2 ≤ f a*H
  forward : ∀ y ∈ Icc 1 H, f y ≤ f (T y)

lemma LowLabel.peak (p : LowLabel f a H) :
    ∃ x c, PeakByCount f a x H c ∧ (3*x+1)/2 ≤ H ∧
      f a ≤ 16*countContrast f ((3*x+1)/2) := by
  have g : (4:ℝ) ≤ a := by exact_mod_cast p.start
  have r : (a:ℝ)^2 ≤ H :=
    p.height.trans (mul_le_of_le_one_left (by positivity) (p.bounds a).2)
  have l : (a:ℝ) ≤ H := by nlinarith only [r,g]
  exact finite_count_signal p.start (by exact_mod_cast l) p.positive p.bounds p.early
    p.height p.forward

theorem finite_many {F : ℕ → ℕ → ℝ} {Y : ℕ → ℕ}
    (p : ∀ a ∈ S, LowLabel (F a) a (Y a)) (s : ∀ y, ∑ a ∈ S, F a y ≤ 1) :
    ∃ b : ℕ → ℕ, (∀ a ∈ S, a ≤ b a ∧ (3*b a+1)/2 ≤ Y a ∧
      F a a ≤ 16*countContrast (F a) ((3*b a+1)/2)) ∧
      ∑ a ∈ S, F a a*b a*2^(peakBlock (b a))/(a:ℝ)^2 ≤ peakBudget := by
  choose! b c q r v using fun a h => (p a h).peak
  exact ⟨b,fun a h => ⟨(q a h).order,r a h,v a h⟩,
    allotted (fun a h => (q a h).rising)
      (fun a h => cut_bill (q a h) rfl (p a h).height (p a h).forward) s⟩

theorem finite_power (p : LowLabel f a H) :
    ∃ x : ℕ, a ≤ x ∧ (3*x+1)/2 ≤ H ∧ f a ≤ 16*countContrast f ((3*x+1)/2) ∧
      f a^20 * (x:ℝ)^21 ≤ peakBudget^20 * (a:ℝ)^40 := by
  obtain ⟨b,w,r⟩ := finite_many (F:=fun _ => f) (Y:=fun _ => H) (S:={a})
    (fun i m => by rw [mem_singleton] at m;exact m.symm ▸ p)
    (fun y => by rw [sum_singleton];exact (p.bounds y).2)
  obtain ⟨l,u,g⟩ := w a (mem_singleton_self _)
  rw [sum_singleton] at r
  have t := p.start
  have : 0 < a := by omega
  exact ⟨b a,l,u,g,date_power p.positive.le ((div_le_iff₀ (by positivity)).mp r)⟩

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## Original stationary harmonic comparison

Keep the community's profile, with the original reciprocal
weight. The cutoff here is selected independently per component.
-/

theorem stationary_peak (l : 16 ≤ a) (w : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (t : 0 < f a)
    (v : ∀ y, 0 < y → y < a → f y = 0) (h : HarmonicStationary f) :
    ∃ x c, RisingPeak f a x c ∧ f a ≤ 2*c*(a:ℝ)^2 ∧
      f a ≤ 168*a*harmonicResidueContrast f ((3*x+1)/2) := by
  obtain ⟨U,u⟩ := exists_nat_gt (16*(a:ℝ)^2/f a)
  have cut := (div_lt_iff₀ t).mp u
  obtain ⟨x,c,b,r,p,e,g,base⟩ := shell_peak l (le_max_left a U) w t v
  have a1 := g (x/2) (by omega)
  have k := peak_location (P:=fun _ => True) (D:=1) w (fun _ _ => trivial)
    (by intro N;simp [population]) (by omega) p e a1
  have n : 2*x < U := by
    have d : 2*(x:ℝ) < U := by
      apply lt_of_mul_lt_mul_left _ t.le
      linarith only [cut,mul_le_mul_of_nonneg_right base (Nat.cast_nonneg x : (0:ℝ) ≤ x),
        mul_le_mul_of_nonneg_left k (sq_nonneg (a:ℝ))]
    exact_mod_cast d
  have q : PeakAtBarrier f a x c :=
    ⟨p,by omega,b,w,v,e,fun y z => g y (z.trans r)⟩
  exact ⟨x,c,q.rising,base,contrast_at_peak l b h p e a1 (g _ (by omega)) base⟩

lemma ray_forward (a y : ℕ) :
    componentProfile a y ≤ componentProfile a (T y) := by
  have z : 0 ≤ shortcutPrefixCorrection 1 y :=
    sum_nonneg fun _ _ => shortcutLogCorrection_nonneg _
  have u : shortcutSurvival 1 y ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr z)
  rw [componentProfile_step a y]
  exact mul_le_of_le_one_left (componentProfile_bounds _ _).1 u

theorem ray_harmonic_peaks :
    ∃ d : ℝ, 0 < d ∧ ∀ S : Finset ℕ, (∀ a ∈ S, LeastRay a) →
    ∃ b : ℕ → ℕ, (∀ a ∈ S, AtContrast d a ((3*b a+1)/2)) ∧
      ∑ a ∈ S, d*b a*2^(peakBlock (b a))/(a:ℝ)^2 ≤ peakBudget := by
  obtain ⟨d,h,q⟩ := shortcutStationarySurvival_uniform_floor_of_unbounded
  refine ⟨d,h,fun S u => ?_⟩
  have t (a : ℕ) (g : a ∈ S) : d ≤ componentProfile a a := by
    simpa only [componentProfile,ite_eq_left (inComponent_self a)] using q a (u a g).1 (u a g).2.1
  have z (a : ℕ) (g : a ∈ S) (y : ℕ) (l : 0 < y) (r : y < a) :
      componentProfile a y = 0 := by
    have m : ¬InComponent a y := fun x => r.not_ge ((u a g).2.2 _ l x)
    simp [componentProfile,m]
  choose! b c p r v using fun a g => stationary_peak (u a g).floor (componentProfile_bounds a)
    (h.trans_le (t a g)) (z a g) (harmonicStationary_of_survival (componentProfile_step a))
  refine ⟨b,fun a g => ⟨by have := (p a g).order;omega,(t a g).trans (v a g)⟩,?_⟩
  have l (y : ℕ) : ∑ a ∈ S, componentProfile a y ≤ 1 := by
    refine le_trans (sum_le_sum fun a _ => ?_) (at_most_one u y)
    split
    · exact (componentProfile_bounds _ _).2
    · next w => simp [componentProfile,w]
  have e := peak_multiple p r (fun a _ y m i _ => all_forward (fun z _ => ray_forward a z)
    (by have := (mem_Ioc.mp m).1;omega : 0 < y) i) l
  exact (sum_le_sum (s:=S) fun a g => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (t a g)
      (Nat.cast_nonneg (b a))) (by positivity)) (sq_nonneg _)).trans e

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A label obtained by joining the retained edges

Retain every shortcut edge with source at most H, including
its terminal vertex. Two vertices are in the same part when
no consistent two-colouring distinguishes them.
-/

def Joined (H a y : ℕ) :=
  ∀ P : ℕ → Prop, (∀ z ≤ H, P z ↔ P (T z)) → (P a ↔ P y)

lemma joined_self (H a : ℕ) : Joined H a a := fun _ _ => Iff.rfl

lemma Joined.symm (p : Joined H a y) : Joined H y a :=
  fun P v => (p P v).symm

lemma Joined.trans (p : Joined H a x) (q : Joined H x y) : Joined H a y :=
  fun P v => (p P v).trans (q P v)

lemma Joined.edge (l : y ≤ H) : Joined H y (T y) := fun _ p => p _ l

lemma joined_step (a : ℕ) (l : y ≤ H) : Joined H a y ↔ Joined H a (T y) :=
  ⟨fun p => p.trans (Joined.edge l),fun p => p.trans (Joined.edge l).symm⟩

lemma Joined.sound (p : Joined H a y) : InComponent a y :=
  (p (InComponent a) (fun z _ => inComponent_step_iff a z)).mp (inComponent_self a)

lemma Joined.later (p : Joined H a y) (r : H ≤ R) : Joined R a y :=
  fun P v => p P (fun z h => v z (h.trans r))

lemma joined_finite (g : a ≤ 2*H) (u : y ≤ 2*H) : Joined H a y ↔
    ∀ B ∈ (range (2*H+1)).powerset, (∀ z ≤ H, z ∈ B ↔ T z ∈ B) → (a ∈ B ↔ y ∈ B) := by
  constructor
  · intro j B _ e
    exact j (fun z => z ∈ B) e
  intro b P h
  let A := (range (2*H+1)).filter P
  have t (z : ℕ) (v : z ≤ 2*H) : z ∈ A ↔ P z := by
    rw [show A=(range (2*H+1)).filter P by rfl,mem_filter,mem_range]
    exact and_iff_right (by omega)
  rw [← t a g,← t y u]
  refine b A (mem_powerset.mpr (filter_subset ..)) fun z l => ?_
  have e : T z ≤ 2*H := by rw [T];split <;> omega
  rw [t z (by omega),t _ e,h z l]

lemma joined_iter (a i : ℕ) : ∀ᶠ H : ℕ in atTop, Joined H a (T^[i] a) := by
  induction i with
  | zero => exact Eventually.of_forall fun _ => joined_self _ a
  | succ i ih =>
    filter_upwards [ih,eventually_ge_atTop (T^[i] a)] with H p h
    rw [Function.iterate_succ_apply']
    exact p.trans (Joined.edge h)

theorem joined_box_limit (a y : ℕ) :
    ∀ᶠ H : ℕ in atTop, Joined H a y ↔ InComponent a y := by
  by_cases q : InComponent a y
  · obtain ⟨i,j,e⟩ := q
    change T^[i] y = T^[j] a at e
    filter_upwards [joined_iter a j,joined_iter y i] with H u v
    rw [e] at v
    exact ⟨Joined.sound,fun _ => u.trans v.symm⟩
  exact Eventually.of_forall fun _ => ⟨Joined.sound,fun r => (q r).elim⟩

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A sign in every sufficiently low component of the finite graph

There may be a temporary exit or a cycle. The test does not
use this distinction.
-/

def SeedAt (H a : ℕ) :=
  4 ≤ a ∧ a^2 ≤ H ∧ ∀ y, 0 < y → Joined H a y → a ≤ y

noncomputable def pieceWeight (H a y : ℕ) : ℝ := if Joined H a y then 1 else 0

lemma piece_root (H a : ℕ) : pieceWeight H a a = 1 :=
  ite_eq_left (joined_self H a)

lemma SeedAt.label (p : SeedAt H a) : LowLabel (pieceWeight H a) a H := by
  refine ⟨p.1,by rw [piece_root];norm_num,?_,?_,?_,?_⟩
  · intro y
    rw [pieceWeight]
    split <;> norm_num
  · intro y l r
    rw [pieceWeight,ite_eq_right (fun v => r.not_ge (p.2.2 y l v))]
  · rw [piece_root,one_mul]
    exact_mod_cast p.2.1
  intro y m
  simp only [pieceWeight,← joined_step a (mem_Icc.mp m).2,le_refl]

lemma pieces_separate (u : ∀ a ∈ S, SeedAt H a) (y : ℕ) :
    ∑ a ∈ S, pieceWeight H a y ≤ 1 := by
  by_cases q : ∃ a ∈ S, Joined H a y
  · obtain ⟨a,p,t⟩ := q
    rw [sum_eq_single_of_mem a p,pieceWeight,ite_eq_left t]
    intro b h r
    apply ite_eq_right
    intro w
    have d := (u b h).1
    have g := (u a p).1
    exact r (le_antisymm ((u b h).2.2 a (by omega) (w.trans t.symm))
      ((u a p).2.2 b (by omega) (t.trans w.symm)))
  rw [sum_eq_zero (s:=S) (f:=fun a => pieceWeight H a y)
    (fun a h => ite_eq_right fun e => q ⟨a,h,e⟩)]
  exact zero_le_one

noncomputable def pieceCount (H a x : ℕ) :=
  ((Icc 1 x).filter (Joined H a)).card

noncomputable def pieceTwo (H a x : ℕ) :=
  (((Icc 1 x).filter fun y => y%3=2).filter (Joined H a)).card

lemma piece_signal (p : 1 ≤ 16*countContrast (pieceWeight H a) x) :
    pieceCount H a x < 3*pieceTwo H a x := by
  rw [countContrast,tritMass,rawMass] at p
  simp only [pieceWeight,sum_boole] at p
  suffices (pieceCount H a x:ℝ) < 3*pieceTwo H a x by exact_mod_cast this
  unfold pieceCount pieceTwo
  linarith only [p]

theorem finite_component_count (q : ∀ a ∈ S, SeedAt H a) :
    ∃ b : ℕ → ℕ, (∀ a ∈ S, a ≤ b a ∧ (3*b a+1)/2 ≤ H ∧
      pieceCount H a ((3*b a+1)/2) < 3*pieceTwo H a ((3*b a+1)/2)) ∧
      ∑ a ∈ S, (b a:ℝ)*2^(peakBlock (b a))/(a:ℝ)^2 ≤ peakBudget := by
  obtain ⟨b,w,r⟩ := finite_many (F:=pieceWeight H) (Y:=fun _ => H)
    (fun a t => (q a t).label) (pieces_separate q)
  simp only [piece_root,one_mul] at w r
  exact ⟨b,fun a h => ⟨(w a h).1,(w a h).2.1,piece_signal (w a h).2.2⟩,r⟩

theorem finite_seed_power (p : SeedAt H a) :
    ∃ x : ℕ, a ≤ x ∧ (3*x+1)/2 ≤ H ∧
      pieceCount H a ((3*x+1)/2) < 3*pieceTwo H a ((3*x+1)/2) ∧
      (x:ℝ)^21 ≤ peakBudget^20 * (a:ℝ)^40 := by
  obtain ⟨x,l,r,e,v⟩ := finite_power p.label
  simp only [piece_root,one_pow,one_mul] at e v
  exact ⟨x,l,r,piece_signal e,v⟩

end CollatzConjecture.Ceiling.PeakContrast

namespace CollatzConjecture.Ceiling.PeakContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell NeighbourSlopeWalk JointGridLaw PassageCount ShortcutSparsity TritCollision ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

/-!
## A schedule of cutoffs, including a different square at each minimum

A component with minimum a at one height and one with a larger
minimum at a larger height are disjoint even if both later join 1.
This permits permanent accounting for temporary components.
-/

variable {Y : ℕ → ℕ}

lemma seed_avoids (u : SeedAt (Y a) a) (v : SeedAt (Y b) b)
    (w : Monotone Y) (l : a < b) (p : Joined (Y a) a y) (q : Joined (Y b) b y) :
    False := by
  have t := u.1
  exact l.not_ge (v.2.2 a (by omega) (q.trans (p.later (w l.le)).symm))

lemma scheduled_pieces (w : Monotone Y) (u : ∀ a ∈ S, SeedAt (Y a) a) (y : ℕ) :
    ∑ a ∈ S, pieceWeight (Y a) a y ≤ 1 := by
  by_cases q : ∃ a ∈ S, Joined (Y a) a y
  · obtain ⟨a,p,t⟩ := q
    rw [sum_eq_single_of_mem a p,pieceWeight,ite_eq_left t]
    intro b h r
    apply ite_eq_right
    intro e
    rcases lt_or_gt_of_ne r with l|l
    · exact seed_avoids (u b h) (u a p) w l e t
    · exact seed_avoids (u a p) (u b h) w l t e
  rw [sum_eq_zero (s:=S) (f:=fun a => pieceWeight (Y a) a y)
    (fun a h => ite_eq_right fun e => q ⟨a,h,e⟩)]
  exact zero_le_one

def HasSurplus (H a x : ℕ) :=
  a ≤ x ∧ (3*x+1)/2 ≤ H ∧
  pieceCount H a ((3*x+1)/2) < 3*pieceTwo H a ((3*x+1)/2)

lemma SeedAt.witness (p : SeedAt H a) : ∃ x, HasSurplus H a x := by
  obtain ⟨x,l,r,e,_⟩ := finite_seed_power p
  exact ⟨x,l,r,e⟩

noncomputable def surplusDate (H a : ℕ) :=
  if p : SeedAt H a then Nat.find p.witness else 0

lemma SeedAt.date (p : SeedAt H a) : HasSurplus H a (surplusDate H a) := by
  rw [surplusDate,dite_eq_left p]
  exact Nat.find_spec p.witness

lemma date_min (p : SeedAt H a) (g : HasSurplus H a x) : surplusDate H a ≤ x := by
  rw [surplusDate,dite_eq_left p]
  exact Nat.find_min' p.witness g

noncomputable def surplusPrice (H a : ℕ) : ℝ :=
  (surplusDate H a:ℝ)*2^(peakBlock (surplusDate H a))/(a:ℝ)^2

lemma surplusPrice_nn (H a : ℕ) : 0 ≤ surplusPrice H a := by
  unfold surplusPrice
  positivity

theorem seed_schedule_bound (w : Monotone Y) (S : Finset ℕ) :
    ∑ a ∈ S, surplusPrice (Y a) a ≤ peakBudget := by
  let A := S.filter fun a => SeedAt (Y a) a
  have t : ∀ a ∈ A, SeedAt (Y a) a := fun _ h => (mem_filter.mp h).2
  obtain ⟨b,e,g⟩ := finite_many (F:=fun a => pieceWeight (Y a) a)
    (Y:=Y) (fun a h => (t a h).label) (scheduled_pieces w t)
  simp only [piece_root,one_mul] at g e
  have r : ∑ a ∈ A, surplusPrice (Y a) a = ∑ a ∈ S, surplusPrice (Y a) a := by
    refine sum_subset (filter_subset _ S) fun a m v => ?_
    have h : ¬SeedAt (Y a) a := fun p => v (mem_filter.mpr ⟨m,p⟩)
    simp only [surplusPrice,surplusDate,dite_eq_right h,Nat.cast_zero,zero_mul,zero_div]
  rw [← r]
  refine le_trans (sum_le_sum fun a h => ?_) g
  obtain ⟨l,u,q⟩ := e a h
  have z := date_min (t a h) (x:=b a) ⟨l,u,piece_signal q⟩
  have d : peakBlock (surplusDate (Y a) a) ≤ peakBlock (b a) := by
    have := Nat.log_mono_right (b:=2) z
    unfold peakBlock
    omega
  unfold surplusPrice
  exact div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr z)
    (pow_le_pow_right₀ (by norm_num) d) (by positivity) (by positivity)) (sq_nonneg _)

theorem scheduled_surplus (w : Monotone Y) :
    Summable (fun a => surplusPrice (Y a) a) ∧
      ∑' a, surplusPrice (Y a) a ≤ 2^53 := by
  have s := summable_of_sum_le (f:=fun a => surplusPrice (Y a) a)
    (fun a => surplusPrice_nn _ _) (seed_schedule_bound w)
  exact ⟨s,le_of_tendsto' s.hasSum.tendsto_sum_nat
    (fun n => (seed_schedule_bound w (range n)).trans peakBudget_bound)⟩

theorem square_schedule :
    Summable (fun a => surplusPrice (a^2) a) ∧ ∑' a, surplusPrice (a^2) a ≤ 2^53 :=
  scheduled_surplus (Y:=fun a => a^2) (fun _ _ h => Nat.pow_le_pow_left h 2)

end CollatzConjecture.Ceiling.PeakContrast
