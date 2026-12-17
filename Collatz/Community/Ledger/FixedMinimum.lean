import Collatz.Community.Ledger.DriftMinimum

/-!
# Distinct first levels for fixed overshoots

The budget increases by at most one per level. Each attained minimum
therefore gives a first level with exactly one spare double. A jump in
the reference minimum can skip at most two integer budgets.
-/

namespace CollatzConjecture.FixedThreshold
open ReferenceBest ReferenceBudget Finset

variable {i j r b B R T : ℕ}

/-- Positive budgets avoid the truncated logarithm at small levels. -/
theorem payable (pos : 0 < b) (h : b ≤ total i) : 5308443*2^(i+b) ≤ 4*3^i := by
  have ne : 4*3^i / (5308443*2^i) ≠ 0 := by
    intro eq
    rw [total,eq,Nat.log_zero_right] at h
    omega
  rw [pow_add, ← mul_assoc, mul_comm, ← Nat.le_div_iff_mul_le (by positivity)]
  exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self 2 ne)

theorem total_step (i : ℕ) : total (i+1) ≤ total i+1 := by
  by_contra! large
  have paid := payable (by omega : 0 < total i+2) large
  rw [show i+1+(total i+2) = i+(total i+1)+2 by omega, pow_add _ _ 2,
    pow_succ 3 i] at paid
  linarith only [paid, strict_next i,show 0 ≤ (3:ℕ)^i by positivity]

theorem total_mono : Monotone total := by
  apply monotone_nat_of_le_succ
  intro i
  rcases Nat.eq_zero_or_pos (total i) with z | pos
  · rw [z]; exact Nat.zero_le _
  apply ReferenceBudget.le_total
  rw [show i+1+total i = i+total i+1 by omega, pow_succ, pow_succ]
  linarith only [payable pos le_rfl, show 0 ≤ (3:ℕ)^i by positivity]

private theorem advance (h : 5308443*2^(i+b) ≤ 4*3^i) :
    5308443*2^(i+2+(b+1)) ≤ 4*3^(i+2) := by
  rw [show i+2+(b+1) = i+b+3 by omega, pow_add _ _ 3, pow_add 3 i 2]
  linarith only [h,show 0 ≤ (3:ℕ)^i by positivity]

private theorem unbounded (b : ℕ) : ∃ i, b ≤ total i := by
  suffices ∃ i, 5308443*2^(i+b) ≤ 4*3^i from
    ⟨_,ReferenceBudget.le_total this.choose_spec⟩
  induction b with
  | zero => exact ⟨100,by decide⟩
  | succ b ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i+2,advance hi⟩

/-- The least level at which the integer budget reaches b. -/
noncomputable def first (b : ℕ) : ℕ := Nat.find (unbounded b)

theorem reaches (b : ℕ) : b ≤ total (first b) := Nat.find_spec (unbounded b)

theorem first_le (h : b ≤ total i) : first b ≤ i := Nat.find_min' (unbounded b) h

theorem before (h : i < first b) : total i < b := lt_of_not_ge (Nat.find_min (unbounded b) h)

@[simp] theorem total_first (b : ℕ) : total (first b) = b := by
  refine le_antisymm ?_ (reaches b)
  cases eq : first b with
  | zero => rw [show total 0 = 0 by decide]; exact Nat.zero_le _
  | succ i =>
    have prev := before (show i < first b by omega)
    exact (total_step i).trans prev

theorem first_unique (h : total i = b) (prev : ∀ j < i, total j < b) : i = first b := by
  have hi := first_le h.ge
  exact le_antisymm (le_of_not_gt fun lt => (prev _ lt).not_ge (reaches b)) hi

theorem gap (pos : 0 < b) : first (b+1) ≤ first b+2 :=
  first_le (ReferenceBudget.le_total (advance (payable pos (reaches b))))

theorem below (pos : 0 < total i) : total i < best i := by
  by_contra! h
  apply (ReferenceThreshold.diagonal i).not_ge
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h i))).trans
    (payable pos le_rfl)

theorem room (r : ℕ) : r < first (best r+1) := by
  by_contra! h
  have strict := below (show 0 < total (first (best r+1)) by rw [total_first]; omega)
  rw [total_first] at strict
  exact (Nat.not_succ_le_self _) (strict.le.trans (ReferenceBest.monotone h))

/-- Cover a budget B from below by a reference minimum. Its first level
with one spare double already lies at or before the given cutoff. -/
theorem cover (h : B < total T) :
    ∃ r, best r ≤ B ∧ B ≤ best r+2 ∧ first (best r+1) ≤ T := by
  classical
  have ex : ∃ j, B < best j := ⟨T,h.trans (below (by omega))⟩
  have hi := Nat.find_spec ex
  cases eq : Nat.find ex with
  | zero => simp [eq] at hi
  | succ r =>
    have lo := le_of_not_gt (Nat.find_min ex (show r < Nat.find ex by omega))
    rw [eq] at hi
    have := jump r
    exact ⟨r,lo,by omega,first_le (by omega)⟩

/-- Distinct first levels through T arising from reference indices at least R. -/
noncomputable def levels (R T : ℕ) : Finset ℕ :=
  ((Ico R T).image fun r => first (best r+1)).filter (· ≤ T)

theorem mem_levels : i ∈ levels R T ↔ i ≤ T ∧ ∃ r, R ≤ r ∧ first (best r+1) = i := by
  rw [levels,mem_filter]
  constructor
  · rintro ⟨mem,hi⟩
    obtain ⟨r,hr,eq⟩ := mem_image.mp mem
    exact ⟨hi,r,(mem_Ico.mp hr).1,eq⟩
  · rintro ⟨hi,r,hr,rfl⟩
    exact ⟨mem_image.mpr ⟨r,mem_Ico.mpr ⟨hr,(room r).trans_le hi⟩,rfl⟩,hi⟩

theorem spec (h : i ∈ levels R T) :
    i ≤ T ∧ ∃ r, R ≤ r ∧ r < i ∧ total i = best r+1 ∧ ∀ j < i, total j ≤ best r := by
  obtain ⟨hi,r,hr,rfl⟩ := mem_levels.mp h
  exact ⟨hi,r,hr,room r,total_first _,fun _ hj => Nat.le_of_lt_succ (before hj)⟩

/-- Every retained level accounts for at most three consecutive budgets. -/
theorem density (R T : ℕ) : total T - 3*R ≤ 3*(levels R T).card := by
  let bins := fun i => Ico (total i-1) (total i-1+3)
  have sub : Ico (3*R) (total T) ⊆ (levels R T).biUnion bins := by
    intro B hB
    obtain ⟨lo,hi⟩ := mem_Ico.mp hB
    obtain ⟨r,a,b,c⟩ := cover hi
    have lim := best_le r
    refine mem_biUnion.mpr ⟨first (best r+1),mem_levels.mpr ⟨c,r,by omega,rfl⟩,?_⟩
    unfold bins
    rw [mem_Ico, total_first]
    omega
  rw [← Nat.card_Ico]
  exact (card_le_card sub).trans (card_biUnion_le.trans_eq (by simp [bins, mul_comm]))

/-- The budget is within 22 of its linear rate, including the initial
levels where the quotient in the definition of total vanishes. -/
theorem linear (T : ℕ) : CrossLog.beta * T < (total T:ℝ) + 22 := by
  have power : 3^T < 2^(T+total T+22) := by
    apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℕ) ≤ 4)
    refine (strict_next T).trans_le ?_
    rw [show T+total T+22 = 21+(T+(total T+1)) by omega, pow_add _ 21, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have hr := Real.log_lt_log (by positivity)
    (show (3:ℝ)^T < 2^(T+total T+22) by exact_mod_cast power)
  rw [Real.log_pow, Real.log_pow] at hr
  push_cast at hr
  rw [CrossLog.beta, CrossLog.lam, sub_mul, div_mul_eq_mul_div, one_mul,
    sub_lt_iff_lt_add, div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith only [hr]

theorem density_real (R T : ℕ) :
    CrossLog.beta * T < 3*((levels R T).card:ℝ) + 3*R + 22 := by
  have n : total T ≤ 3*(levels R T).card + 3*R := by have := density R T; omega
  have real : (total T:ℝ) ≤ 3*((levels R T).card:ℝ) + 3*R := by exact_mod_cast n
  exact (linear T).trans_le (add_le_add_left real 22)

/-- At fixed h, choose only r ≥ 5+h so that translating i back to
N = i-5-h is injective. The user-specified cutoff R may be larger. -/
noncomputable def shifted (R h T : ℕ) : Finset ℕ :=
  (levels (max R (5+h)) (T+5+h)).image (fun i => i-5-h)

theorem shifted_spec {N h : ℕ} (hN : N ∈ shifted R h T) :
    N ≤ T ∧ ∃ r, R ≤ r ∧ r < N+5+h ∧ first (best r+1) = N+5+h ∧
      total (N+5+h) = best r+1 ∧ ∀ j < N+5+h, total j ≤ best r := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hN
  obtain ⟨it,r,hr,eq⟩ := mem_levels.mp hi
  have ri := (room r).trans_eq eq
  have back : i-5-h+5+h = i := by omega
  rw [back]
  exact ⟨by omega,r,by omega,ri,eq,by rw [← eq,total_first],
    fun j hj => Nat.le_of_lt_succ (before (hj.trans_eq eq.symm))⟩

theorem shifted_density (R h T : ℕ) :
    CrossLog.beta * ((T+5+h:ℕ):ℝ) <
      3*((shifted R h T).card:ℝ) + 3*(max R (5+h):ℕ) + 22 := by
  have inj : Set.InjOn (fun i => i-5-h)
      (↑(levels (max R (5+h)) (T+5+h)) : Set ℕ) := by
    intro i hi j hj eq
    obtain ⟨_,r,hr,ri,_⟩ := spec hi
    obtain ⟨_,s,hs,sj,_⟩ := spec hj
    change i-5-h = j-5-h at eq
    omega
  rw [shifted,card_image_of_injOn inj]
  exact density_real _ _

#print axioms total_first
#print axioms gap
#print axioms cover
#print axioms density
#print axioms shifted_spec
#print axioms shifted_density
end CollatzConjecture.FixedThreshold

/-!
# Earlier visits at an exact overshoot

At a level strictly before the first budget of best r + 1, an earlier
paid tail must spend its entire budget by the r-th ordinary odd step.
The first level paying best r therefore fixes an all-odd continuation
of a minimizing reference pair.
-/

namespace CollatzConjecture.FixedExclude
open RiseShadow ReferenceMinimum ReferenceBest ReferenceBudget ReferenceShared
  ReferenceData FixedThreshold SparseCylinderFitsCount Finset

variable {N k u r e h x y : ℕ} {w t s : List Bool} {U : Finset ℕ}

def Minimizer (r : ℕ) (w t : List Bool) : Prop :=
  Valid w ∧ (∃ z, Run (ref w) t z) ∧ t.count true = r ∧
    w.count false + t.count false = best r

noncomputable def pureTail (r : ℕ) (t : List Bool) : List Bool :=
  t ++ List.replicate (first (best r)-r) true

theorem positive (hr : 100 ≤ r) : 0 < best r := by
  by_contra! zero
  apply (ReferenceThreshold.diagonal r).not_ge
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (by omega : best r ≤ total r) r))).trans (fee hr)

/-- An actual visit yields a valid projected record, a legal tail with
more than r ordinary odds, and the total double budget at its own level. -/
theorem decompose (fit : Fits N k) (same : 972*k+67 ≡ 1039 [MOD 3^r])
    (cap : 2*e ≤ 3*(N+5)) (visit : Visit N k e) :
    ∃ (w s : List Bool) (x y : ℕ), Valid w ∧
      x+1+RiseShadow.dist w = 2^w.count false*(972*k+68) ∧ Run x s y ∧
      s.count true = e ∧ r < e ∧ w.count false+s.count false ≤ total e := by
  obtain ⟨q,j,y,mq,_,⟨rise,_,cash,hit⟩,odd⟩ := visit
  have rise' : 2^q*(mq+1) = 3^q*(972*k+67+1) := rise
  have pay : 5308443*y ≤ 4*(972*k+67)+2 := by omega
  obtain ⟨height,hu,_⟩ := RiseCount.data fit
  obtain ⟨v,path,count⟩ := RiseCount.reversePath j y
  rw [hit] at path
  have pos := (ReferencePrice.fits height hu rise' path pay (by omega)).1
  have paid := (ReferencePrice.excessPrice height hu rise' path
    (count.trans odd) cap (by omega)).mp pay
  obtain ⟨a,z,x,w,s,_,rise2,head,cnt,front,tail,tc,dc⟩ :=
    ReferenceCancel.cancel rise' path pos
  have eq : s.count true = e := by omega
  have ft : 5308443*2^(s.count true+(w.count false+s.count false)) ≤ 4*3^s.count true := by
    rw [eq,dc]
    exact paid
  have long := (ReferenceExclude.exclude rise2 head cnt front tail same (lower r) ft).1
  obtain ⟨hw,base⟩ := (transfer_cleared (m := 972*k+67) head (by rw [cnt]; exact rise2)).mp front
  exact ⟨w,s,x,y,hw,base,tail,eq,long.trans_eq eq,dc.le.trans (ReferenceBudget.le_total paid)⟩

/-- An affordable prefix transfers to the reference. The double budget
forces equality at the minimum and rules out further doubles. -/
theorem truncate (hw : Valid w) (residue : x ≡ ref w [MOD 3^r])
    (path : Run x s y) (cnt : s.count true = e) (long : r ≤ e)
    (budget : w.count false + s.count false ≤ total e) (soon : e < first (best r+1)) :
    ∃ t, Minimizer r w t ∧ ∃ y', Run x (pureTail r t) y' := by
  obtain ⟨t,a,z,rfl,ct,pre,tail⟩ := RiseCount.split_run path (long.trans_eq cnt.symm)
  obtain ⟨z',refpath⟩ := ReferenceTail.transport (x' := ref w) pre (by rw [ct]; exact residue)
  have cost := lower r w t z' hw refpath ct
  have limit := before soon
  rw [List.count_append] at budget cnt
  have paid : first (best r) ≤ e := first_le (by omega)
  refine ⟨t,⟨hw,⟨z',refpath⟩,ct,by omega⟩,?_⟩
  obtain ⟨p,b,y',ha,pc,pt,_⟩ := RiseCount.split_run tail
    (by omega : first (best r)-r ≤ a.count true)
  rw [ha,List.count_append] at budget
  have all : p.count true = p.length := by
    have := List.count_true_add_count_false p
    omega
  have pure : p = List.replicate (first (best r)-r) true :=
    List.eq_replicate_iff.mpr ⟨all.symm.trans pc,fun b hb => (List.count_eq_length.mp all b hb).symm⟩
  rw [pureTail,← pure]
  exact ⟨y',RiseCount.chain pre pt⟩

theorem hit_of_run (base : x+1+RiseShadow.dist w = 2^w.count false*(2^(4*N+102)*u))
    (path : Run x t y) : Hit N u w t := by
  have shift := (run_shift path).add_left (2^t.length * RiseShadow.dist w)
  rw [← Nat.mul_add, add_comm (RiseShadow.dist w), base, ← mul_assoc _ _ u,
    ← mul_assoc _ _ u, ← pow_add, ← pow_add, show t.length + (w.count false + (4*N+102)) =
      4*N+102+(w.count false+t.length) by omega] at shift
  exact shift

/-- The minimizing pair here can be different from the pair used to
construct the buyer. No minimizing clock or height is assumed. -/
theorem early (fit : Fits N k) (scale : 972*k+68 = 2^(4*N+102)*u)
    (same : 972*k+67 ≡ 1039 [MOD 3^r]) (cap : 2*e ≤ 3*(N+5))
    (soon : e < first (best r+1)) (visit : Visit N k e) :
    ∃ w t, Minimizer r w t ∧ Hit N u w (pureTail r t) := by
  obtain ⟨w,s,x,y,hw,base,path,cnt,long,budget⟩ := decompose fit same cap visit
  have residue : x ≡ ref w [MOD 3^r] := by
    apply Nat.ModEq.add_right_cancel' 1
    apply Nat.ModEq.add_right_cancel' (RiseShadow.dist w)
    rw [base,(ref_spec hw).2]
    exact (same.add_right 1).mul_left _
  obtain ⟨t,minim,y',p⟩ := truncate hw residue path cnt long.le budget soon
  rw [scale] at base
  exact ⟨w,t,minim,hit_of_run base p⟩

/-- A fixed pair of words determines one class modulo the tail's odd power. -/
theorem unique_mod {v : ℕ} (a : Hit N u w t) (b : Hit N v w t) :
    u ≡ v [MOD 3^t.count true] :=
  Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _) (a.trans b.symm)

theorem three (pos : 0 < best r) (hh : 1 ≤ h) (ct : t.count true = r)
    (small : ∀ u ∈ U, u < 3^(first (best r+1)-h))
    (hits : ∀ u ∈ U, Hit N u w (pureTail r t)) : U.card ≤ 3 := by
  let d := (pureTail r t).count true
  have room : first (best r) ≤ d := by
    simp only [d,pureTail,List.count_append,ct,List.count_replicate,BEq.rfl,ite_true]
    omega
  have span : first (best r+1)-h ≤ d+1 := by have := gap pos; omega
  rw [← card_range 3]
  apply card_le_card_of_injOn (fun u => u / 3^d)
  · intro u hu
    change u / 3^d ∈ range 3
    rw [mem_range,Nat.div_lt_iff_lt_mul (by positivity),← pow_succ']
    exact (small u hu).trans_le (Nat.pow_le_pow_right (by decide) span)
  · intro u hu v hv eq
    have rem : u % 3^d = v % 3^d := unique_mod (hits u hu) (hits v hv)
    change u / 3^d = v / 3^d at eq
    calc
      _ = _ := (Nat.mod_add_div u (3^d)).symm
      _ = _ := by rw [rem,eq,Nat.mod_add_div]

theorem Minimizer.length (p : Minimizer r w t) :
    w.count false+t.length = r+best r := by
  have := List.count_true_add_count_false t
  obtain ⟨_,_,cnt,dbl⟩ := p
  omega

theorem adjust_lt (p : Minimizer r w t) :
    adjust w t < 1040*2^(r+best r) := by
  obtain ⟨z,path⟩ := p.2.1
  have eq : adjust w t + 3^t.count true*(z+1) = 1040*2^(r+best r) := by
    rw [adjust, add_assoc, ← run_affine path, ← Nat.mul_add, add_comm (RiseShadow.dist w),
      (ref_spec p.1).2, ← p.length, pow_add]
    ring
  have pos : 0 < 3^t.count true*(z+1) := by positivity
  omega

open Classical in
/-- Count distinct adjustment values even when different minimizing
words produce the same value. -/
noncomputable def pool (r : ℕ) : Finset ℕ :=
  (range (1040*2^(r+best r))).filter fun A =>
    ∃ w t, Minimizer r w t ∧ adjust w t = A

theorem mem_pool {A : ℕ} : A ∈ pool r ↔ ∃ w t, Minimizer r w t ∧ adjust w t = A := by
  classical
  rw [pool,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨w,t,p,rfl⟩ := h
  exact mem_range.mpr (adjust_lt p)

theorem pool_nonempty (r : ℕ) : (pool r).Nonempty := by
  obtain ⟨w,t,z,hw,path,ct,cb⟩ := realized r
  exact ⟨adjust w t,mem_pool.mpr ⟨w,t,⟨hw,⟨z,path⟩,ct,cb⟩,rfl⟩⟩

theorem adjust_append (w t s : List Bool) :
    adjust w (t++s) = 2^s.length*adjust w t + 3^t.count true*FitsShiftedInverse.shift s := by
  rw [adjust,adjust,List.length_append,pow_add,FitsShiftedInverse.shift_append]
  ring

/-- The earlier congruence depends on a minimizing pair only through
its adjustment. In fact this holds for every common continuation. -/
theorem same_hit {w' t' : List Bool} (p : Minimizer r w t) (p' : Minimizer r w' t')
    (eq : adjust w t = adjust w' t') :
    Hit N u w (t++s) ↔ Hit N u w' (t'++s) := by
  rw [Hit,Hit,List.length_append,List.length_append,
    ← Nat.add_assoc (w.count false) t.length, ← Nat.add_assoc (w'.count false) t'.length,
    p.length,p'.length,adjust_append,adjust_append,List.count_append,List.count_append,
    p.2.2.1,p'.2.2.1,eq]

/-- Each distinct adjustment can exclude at most three small lifts. -/
theorem union_bound (pos : 0 < best r) (hh : 1 ≤ h)
    (small : ∀ u ∈ U, u < 3^(first (best r+1)-h))
    (hits : ∀ u ∈ U, ∃ w t, Minimizer r w t ∧ Hit N u w (pureTail r t)) :
    U.card ≤ 3*(pool r).card := by
  classical
  let charged (A : ℕ) := U.filter fun u =>
    ∃ w t, Minimizer r w t ∧ adjust w t = A ∧ Hit N u w (pureTail r t)
  have cover : U ⊆ (pool r).biUnion charged := by
    intro u hu
    obtain ⟨w,t,p,hit⟩ := hits u hu
    exact mem_biUnion.mpr ⟨adjust w t,mem_pool.mpr ⟨w,t,p,rfl⟩,
      mem_filter.mpr ⟨hu,w,t,p,rfl,hit⟩⟩
  have bound : ∀ A ∈ pool r, (charged A).card ≤ 3 := by
    intro A hA
    obtain ⟨w,t,p,rfl⟩ := mem_pool.mp hA
    apply three (w := w) (N := N) pos hh p.2.2.1 (fun u hu => small u (mem_filter.mp hu).1)
    intro u hu
    obtain ⟨w',t',p',eq,hit⟩ := (mem_filter.mp hu).2
    exact (same_hit p' p eq).mp hit
  calc
    _ ≤ ((pool r).biUnion charged).card := card_le_card cover
    _ ≤ ∑ A ∈ pool r, (charged A).card := card_biUnion_le
    _ ≤ ∑ _ ∈ pool r, 3 := sum_le_sum bound
    _ = _ := by simp [mul_comm]

#print axioms early
#print axioms three
#print axioms mem_pool
#print axioms union_bound
end CollatzConjecture.FixedExclude

/-!
# Distinct slot numerators at a fixed threshold

The prefix enters the numerator only through its integer adjustment.
The fee keeps the entire numerator below the modulus. Its exact power
of two recovers the slot, after which the adjustment is determined.
-/
namespace CollatzConjecture.FixedNumerator
open ReferenceData ReferenceMinimum ReferenceBest FixedThreshold RiseShadow

def num (i r A s : ℕ) : ℕ := 2^(i-r+1)*A + 3^(i-s)*2^s

variable {w t : List Bool} {z i r A B s u : ℕ}

theorem adjust_identity (hw : Valid w) (path : Run (ref w) t z)
    (cnt : t.count true = r) (dbl : w.count false + t.count false = best r) :
    adjust w t + 3^r*(z+1) = 1040*2^(r+best r) := by
  have len : t.length + w.count false = r + best r := by
    rw [← List.count_false_add_count_true t]
    omega
  have h := run_affine path
  rw [cnt] at h
  rw [adjust, add_assoc, ← h, ← Nat.mul_add, add_comm (RiseShadow.dist w),
    (ref_spec hw).2, ← mul_assoc, ← pow_add, len, mul_comm]

theorem adjust_lt (hw : Valid w) (path : Run (ref w) t z)
    (cnt : t.count true = r) (dbl : w.count false + t.count false = best r) :
    adjust w t < 1040*2^(r+best r) := by
  rw [← adjust_identity hw path cnt dbl]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem adjust_tail (cnt : t.count true = r) (hs : 1 ≤ s) (hs' : s ≤ i-r) :
    adjust w (t ++ FitsSlot.tail i r s) = num i r (adjust w t) s := by
  have len : (FitsSlot.tail i r s).length = i-r+1 := by
    simp only [FitsSlot.tail, List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [num, adjust, adjust, List.length_append, len, FitsSlot.tail,
    ← List.append_assoc, FitsShiftedInverse.movable_D, cnt,
    show i-r-s+s+1 = i-r+1 by omega, show r+(i-r-s) = i-s by omega, pow_add]
  ring

private theorem last_term (hs : 1 ≤ s) (hs' : s ≤ i) :
    3*(3^(i-s)*2^s) ≤ 2*3^i := by
  have h : 3*2^s ≤ 2*3^s := by
    cases s with
    | zero => omega
    | succ n =>
      rw [pow_succ, pow_succ]
      linarith only [pow_le_pow_left₀ (by decide : (0:ℕ) ≤ 2) (by decide : 2 ≤ 3) n]
  calc
    _ = 3^(i-s)*(3*2^s) := by ring
    _ ≤ 3^(i-s)*(2*3^s) := Nat.mul_le_mul_left _ h
    _ = 2*3^i := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hs']

theorem num_lt_of_fee (fee : best r+1 ≤ ReferenceBudget.total i)
    (ha : A < 1040*2^(r+best r)) (hs : 1 ≤ s) (hs' : s ≤ i-r) :
    num i r A s < 3^i := by
  have paid := payable (by omega : 0 < best r+1) fee
  have head : 2^(i-r+1)*A < 1040*2^(i+(best r+1)) := by
    refine (Nat.mul_lt_mul_of_pos_left ha (by positivity : 0 < 2^(i-r+1))).trans_eq ?_
    rw [mul_left_comm, ← pow_add, show i-r+1+(r+best r) = i+(best r+1) by omega]
  unfold num
  linarith only [paid,head,last_term hs (show s ≤ i by omega),
    show 0 ≤ (2:ℕ)^(i+(best r+1)) by positivity]

theorem num_lt (hi : i = first (best r+1)) (ha : A < 1040*2^(r+best r))
    (hs : 1 ≤ s) (hs' : s ≤ i-r) : num i r A s < 3^i :=
  num_lt_of_fee (by rw [hi, total_first]) ha hs hs'

theorem exact_two (i r A s : ℕ) (hs : s ≤ i-r) :
    2^s ∣ num i r A s ∧ ¬ 2^(s+1) ∣ num i r A s := by
  have head : 2^(s+1) ∣ 2^(i-r+1)*A :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  unfold num
  constructor
  · exact dvd_add ((pow_dvd_pow 2 (Nat.le_succ s)).trans head) (dvd_mul_left _ _)
  · intro h
    have tail := (Nat.dvd_add_right head).mp h
    rw [pow_succ'] at tail
    have even := Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < 2^s) tail
    exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow even)

theorem num_eq (hs : s ≤ i-r) (hu : u ≤ i-r)
    (e : num i r A s = num i r B u) : A = B ∧ s = u := by
  obtain ⟨ds,ns⟩ := exact_two i r A s hs
  obtain ⟨du,nu⟩ := exact_two i r B u hu
  rw [e] at ds ns
  have su : s = u := by
    rcases lt_trichotomy s u with h|h|h
    · exact (ns ((pow_dvd_pow 2 h).trans du)).elim
    · exact h
    · exact (nu ((pow_dvd_pow 2 h).trans ds)).elim
  rw [su, num, num] at e
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel e), su⟩

theorem num_injective (hi : i = first (best r+1))
    (ha : A < 1040*2^(r+best r)) (hs : 1 ≤ s) (hs' : s ≤ i-r)
    (hb : B < 1040*2^(r+best r)) (hu : 1 ≤ u) (hu' : u ≤ i-r)
    (congr : num i r A s ≡ num i r B u [MOD 3^i]) : A = B ∧ s = u :=
  num_eq hs' hu' (congr.eq_of_lt_of_lt (num_lt hi ha hs hs') (num_lt hi hb hu hu'))

theorem injOn (hi : i = first (best r+1)) :
    Set.InjOn (fun p : ℕ × ℕ => num i r p.1 p.2 % 3^i)
      {p | p.1 < 1040*2^(r+best r) ∧ 1 ≤ p.2 ∧ p.2 ≤ i-r} := by
  rintro ⟨A,s⟩ ⟨ha,hs,hs'⟩ ⟨B,u⟩ ⟨hb,hu,hu'⟩ congr
  obtain ⟨e,f⟩ := num_injective hi ha hs hs' hb hu hu' congr
  exact Prod.ext e f

#print axioms adjust_lt
#print axioms adjust_tail
#print axioms num_lt
#print axioms num_injective
#print axioms injOn
end CollatzConjecture.FixedNumerator

/-!
# Distinct small lifts from each minimizing adjustment

Slots may depend on the prefix adjustment. We choose one lift for every
pair of an adjustment and one of its slots. Equal lifts would give equal
numerators modulo the odd power and hence identical pairs.
-/
namespace CollatzConjecture.FixedSupply
open ReferenceBest ReferenceBudget ReferenceData FixedThreshold FixedExclude
  FixedNumerator Finset

variable {N i r J h R s u A : ℕ} {w t : List Bool}

theorem of_num (hi : i = first (best r+1)) (p : Minimizer r w t)
    (hs : 1 ≤ s) (hs' : s ≤ i-r)
    (hit : 2^(4*N+102+i+total i)*u ≡ num i r (adjust w t) s [MOD 3^i]) :
    Hit N u w (t ++ FitsSlot.tail i r s) := by
  have cnt : (t ++ FitsSlot.tail i r s).count true = i := by
    simp [FitsSlot.tail, p.2.2.1]
    omega
  have len : 4*N+102+(w.count false+(t ++ FitsSlot.tail i r s).length) =
      4*N+102+i+total i := by
    have budget : total i = best r+1 := by rw [hi,total_first]
    have := p.length
    simp only [FitsSlot.tail, List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [Hit, cnt, len, adjust_tail p.2.2.1 hs hs']
  exact hit

private theorem small (ha : A ∈ pool r) : A < 1040*2^(r+best r) := by
  obtain ⟨w,t,p,rfl⟩ := mem_pool.mp ha
  exact FixedExclude.adjust_lt p

theorem supply (hi : i = first (best r+1)) (space : r+J ≤ i)
    (hits : ∀ A : ℕ, ∃ T : Finset ℕ, R+3 ≤ T.card ∧ ∀ s ∈ T, 1 ≤ s ∧ s ≤ J ∧
      ∃ u : ℕ, 0 < u ∧ u < 3^(i-h) ∧
        2^(4*N+102+i+total i)*u ≡ A + 3^(i-s)*2^s [MOD 3^i]) :
    ∃ U : Finset ℕ, (R+3)*(pool r).card ≤ U.card ∧
      ∀ u ∈ U, 0 < u ∧ u < 3^(i-h) ∧ ∃ w t s, Minimizer r w t ∧
        1 ≤ s ∧ s ≤ i-r ∧ Hit N u w (t ++ FitsSlot.tail i r s) := by
  classical
  choose T count slots using fun A : ℕ => hits (2^(i-r+1)*A)
  choose! f spec using fun A s hs => (slots A s hs).2.2
  have bounds (A s : ℕ) (hs : s ∈ T A) : 1 ≤ s ∧ s ≤ i-r :=
    ⟨(slots A s hs).1, (slots A s hs).2.1.trans (by omega)⟩
  let P : Finset (Σ _ : ℕ, ℕ) := (pool r).sigma T
  let pick : (Σ _ : ℕ, ℕ) → ℕ := fun p => f p.1 p.2
  have inj : Set.InjOn pick ↑P := by
    rintro ⟨A,s⟩ ha ⟨B,v⟩ hb eq
    obtain ⟨hA,hs⟩ := mem_sigma.mp ha
    obtain ⟨hB,hv⟩ := mem_sigma.mp hb
    obtain ⟨ls,us⟩ := bounds A s hs
    obtain ⟨lv,uv⟩ := bounds B v hv
    change f A s = f B v at eq
    have h₁ := (spec A s hs).2.2
    rw [eq] at h₁
    obtain ⟨e,g⟩ := num_injective hi (small hA) ls us (small hB) lv uv
      (h₁.symm.trans (spec B v hv).2.2)
    exact Sigma.ext e (heq_of_eq g)
  refine ⟨P.image pick, ?_, ?_⟩
  · rw [card_image_of_injOn inj, show P = (pool r).sigma T from rfl, card_sigma]
    calc
      _ = ∑ _ ∈ pool r, (R+3) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun a _ => count a
  · intro u hu
    obtain ⟨⟨A,s⟩,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨hA,hs⟩ := mem_sigma.mp hp
    obtain ⟨ls,us⟩ := bounds A s hs
    obtain ⟨pos,cap,hit⟩ := spec A s hs
    obtain ⟨w,t,p,e⟩ := mem_pool.mp hA
    refine ⟨pos,cap,w,t,s,p,ls,us,of_num hi p ls us ?_⟩
    change adjust w t = A at e
    rw [e]
    exact hit

#print axioms of_num
#print axioms supply
end CollatzConjecture.FixedSupply

/-!
# Fixed-level buyers after removing all earlier contacts

Earlier contacts cost at most three residues per distinct prefix
adjustment. A successful remaining lift has its very first contact
at the prescribed excess, without limiting the meeting height.
-/
namespace CollatzConjecture.FixedBuyer
open ReferenceData ReferenceBest ReferenceBudget ReferenceConstruct
open ReferenceShared FixedThreshold FixedExclude SparseCylinderFitsCount
open Finset

variable {N i r h R u : ℕ}

def Earlier (N r u : ℕ) : Prop :=
  ∃ w t, Minimizer r w t ∧ Hit N u w (pureTail r t)

def Works (N i r u : ℕ) : Prop :=
  ∃ w t s, Minimizer r w t ∧ 1 ≤ s ∧ s ≤ i-r ∧ Hit N u w (t++FitsSlot.tail i r s)

theorem buyer (hn : 100 ≤ N) (room : 3*h ≤ N) (hr : 100 ≤ r)
    (level : i = N+5+h) (price : i = first (best r+1))
    (pu : 0 < u) (su : u < 3^(i-h)) (ok : Works N i r u) (free : ¬ Earlier N r u) :
    ∃ k, Fits N k ∧ k%3^11=1 ∧ First N k i ∧ 972*k+68 = 2^(4*N+102)*u := by
  obtain ⟨w,t,s,minim,hs,space,hit⟩ := ok
  have len := minim.length
  obtain ⟨hw,⟨z,path⟩,ct,cb⟩ := minim
  rw [show i-h=N+5 by omega] at su
  obtain ⟨k,fit,addr,rep,same⟩ := address pu su (by omega) hw path hit
  rw [ct] at same
  have b : total i = best r+1 := by rw [price,total_first]
  have height : w.count true ≤ 4*N+102 := by
    have := record_height hw
    have := MarksBlock.total_le i
    omega
  have tail : (FitsSlot.tail i r s).length = i-r+1 := by
    simp [FitsSlot.tail]
    omega
  have odds : (t++FitsSlot.tail i r s).count true = i := by
    simp [FitsSlot.tail,ct]
    omega
  have paid : 5308443*2^(w.count false+(t++FitsSlot.tail i r s).length) ≤
      4*3^(t++FitsSlot.tail i r s).count true := by
    rw [odds,List.length_append,tail,show w.count false+(t.length+(i-r+1)) = i+total i by omega]
    exact fee (by omega)
  have meet := visit pu rep hw height hit paid
  rw [odds] at meet
  refine ⟨k,fit,addr,⟨meet,?_⟩,rep⟩
  intro e earlier
  by_contra! h
  exact free (early fit rep same (by omega) (by omega) earlier)

theorem count (hh : 1 ≤ h) (hn : 100 ≤ N) (room : 3*h ≤ N) (hr : 100 ≤ r)
    (level : i = N+5+h) (price : i = first (best r+1))
    (U : Finset ℕ) (big : (R+3)*(pool r).card ≤ U.card)
    (supply : ∀ u ∈ U, 0 < u ∧ u < 3^(i-h) ∧ Works N i r u) :
    Many N (i-1) i R := by
  classical
  let D := U.filter (Earlier N r)
  have loss : D.card ≤ 3*(pool r).card := by
    refine union_bound (N := N) (positive hr) hh ?_ ?_
    · intro u hu
      simpa only [← price] using (supply u (mem_filter.mp hu).1).2.1
    · exact fun u hu => (mem_filter.mp hu).2
  have size : R ≤ (U \ D).card := by
    have one : R ≤ R*(pool r).card := Nat.le_mul_of_pos_right R
      (card_pos.mpr (pool_nonempty r))
    rw [add_mul] at big
    exact le_trans (by omega : R ≤ U.card-D.card) (le_card_sdiff _ _)
  have valid : ∀ u ∈ U \ D, ∃ k, Fits N k ∧ k%3^11=1 ∧ First N k i ∧
      972*k+68 = 2^(4*N+102)*u := by
    intro u hu
    obtain ⟨mem,clean⟩ := mem_sdiff.mp hu
    obtain ⟨pu,su,ok⟩ := supply u mem
    exact buyer hn room hr level price pu su ok (fun e => clean (mem_filter.mpr ⟨mem,e⟩))
  choose! f hf using valid
  have inj : Set.InjOn f ↑(U \ D) := by
    intro u hu v hv eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(4*N+102))
      ((hf u hu).2.2.2.symm.trans (by rw [eq];exact (hf v hv).2.2.2))
  refine ⟨i,by omega,le_rfl,(U \ D).image f,by rw [card_image_of_injOn inj];exact size,?_⟩
  intro k hk
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
  exact ⟨(hf u hu).1,(hf u hu).2.1,(hf u hu).2.2.1⟩

#print axioms buyer
#print axioms count
end CollatzConjecture.FixedBuyer

/-!
# Repeated hits by one movable double

Test the slots at depths L+q, L+2q, ..., L+nq. Each new block of q
trits produces exactly one hit among its possible values, for every
fixed earlier unit and every prescribed bin. Halving the weight on
a hit therefore gives an exact geometric moment.
-/
namespace CollatzConjecture.FixedTrials
open BinDigits BinSlot Finset Filter Topology

variable {L q J : ℕ}

def hits (L q n u : ℕ) (b : G q) : Finset ℕ :=
  ((range n).image fun i => L+i*q+q).filter fun s => slot s q 0 u = b.val

private theorem depth {n s u : ℕ} {b : G q} (hs : s ∈ hits L q n u b) :
    L ≤ s ∧ s ≤ L+n*q ∧ slot s q 0 u = b.val := by
  obtain ⟨x,hb⟩ := mem_filter.mp hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp x
  have bound := Nat.mul_le_mul_right q (show i+1 ≤ n from mem_range.mp hi)
  rw [Nat.succ_mul] at bound
  exact ⟨by omega, by omega, hb⟩

private theorem stable (L q n u v : ℕ) (b : G q) :
    hits L q n (u+3^(L+n*q)*v) b = hits L q n u b := by
  ext s
  simp only [hits, mem_filter]
  refine and_congr_right fun hs => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  have bound := Nat.mul_le_mul_right q (show i+1 ≤ n from mem_range.mp hi)
  rw [Nat.succ_mul] at bound
  have rem : u+3^(L+n*q)*v ≡ u [MOD 3^(L+n*q)] := Nat.add_mul_mod_self_left _ _ _
  have eq := (rem.of_dvd (Nat.pow_dvd_pow 3
    (show L+i*q+q ≤ L+n*q by omega))).mul_left (2^(L+i*q+q+0))
  unfold slot
  unfold Nat.ModEq at eq
  rw [eq]

private theorem step_card (hq : 1 ≤ q) (L n u : ℕ) (b : G q) :
    (hits L q (n+1) u b).card = (hits L q n u b).card +
      if slot (L+n*q+q) q 0 u = b.val then 1 else 0 := by
  have fresh : L+n*q+q ∉ hits L q n u b := by
    intro h
    have := (depth h).2.1
    omega
  unfold hits at fresh ⊢
  rw [range_add_one, image_insert, filter_insert]
  split <;> simp [fresh]

noncomputable def factor (q : ℕ) : ℝ := 1 - 1/(2*3^q)

private noncomputable def weight (L q n u : ℕ) (b : G q) : ℝ :=
  (1/2:ℝ)^(hits L q n u b).card

private theorem fresh_sum (d q u : ℕ) (b : G q) :
    (∑ v : G q, if slot (d+q) q 0 (u+3^d*v.val) = b.val then (1/2:ℝ) else 1) =
      (3:ℝ)^q * factor q := by
  let σ := Equiv.ofBijective _ (bijective d q 0 u)
  let f (t : G q) : ℝ := 1 - (if t = b then 1/2 else 0)
  calc
    _ = ∑ v : G q, f (σ v) := by
      refine sum_congr rfl fun v _ => ?_
      change (if (σ v).val = b.val then (1/2:ℝ) else 1) = _
      simp only [Fin.val_inj]
      unfold f
      split <;> norm_num
    _ = ∑ t : G q, f t := σ.sum_comp f
    _ = _ := by
      simp [f, sum_sub_distrib, G, factor]
      field_simp

private theorem row (hq : 1 ≤ q) (L n u : ℕ) (b : G q) :
    (∑ v : G q, weight L q (n+1) (u+3^(L+n*q)*v.val) b) =
      weight L q n u b * ((3:ℝ)^q * factor q) := by
  rw [← fresh_sum (L+n*q) q u b, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [weight, step_card hq, stable, pow_add, weight]
  split <;> simp

private theorem mass (hL : 1 ≤ L) (hq : 1 ≤ q) (n : ℕ) (b : G q) :
    (∑ u : U (L+n*q), weight L q n u.val.val b) =
      (Fintype.card (U (L+n*q)):ℝ) * factor q ^ n := by
  induction n with
  | zero => simp [weight, hits]
  | succ n ih =>
    have hd : 1 ≤ L+n*q := by omega
    rw [show L+(n+1)*q = L+n*q+q by rw [Nat.succ_mul, add_assoc],
      ← Equiv.sum_comp (block hd q), Fintype.sum_prod_type, ← Fintype.card_congr (block hd q),
      Fintype.card_prod, Nat.cast_mul]
    change (∑ u : U (L+n*q), ∑ v : G q, weight L q (n+1) (u.val.val+3^(L+n*q)*v.val) b) = _
    simp_rw [row hq]
    rw [← sum_mul, ih, show Fintype.card (G q) = 3^q from Fintype.card_fin _,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring

private def fail (L q n R : ℕ) (b : G q) : Finset (U (L+n*q)) :=
  univ.filter fun u => (hits L q n u.val.val b).card < R+3

private theorem one_bin (hL : 1 ≤ L) (hq : 1 ≤ q) (n R : ℕ) (b : G q) :
    ((fail L q n R b).card:ℝ) ≤
      (2:ℝ)^(R+3) * (Fintype.card (U (L+n*q)) * factor q ^ n) := by
  rw [fail, natCast_card_filter, ← mass hL hq n b, mul_sum]
  refine sum_le_sum fun u _ => ?_
  unfold weight
  split
  · rename_i lt
    rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) lt.le
  · positivity

private theorem many_at (hL : 1 ≤ L) (hq : 1 ≤ q) (n R : ℕ) :
    ∃ bad : Finset (U (L+n*q)),
      (bad.card:ℝ) / Fintype.card (U (L+n*q)) ≤ (3:ℝ)^q * 2^(R+3) * factor q ^ n ∧
      ∀ u ∉ bad, ∀ b : G q, ∃ T : Finset ℕ, R+3 ≤ T.card ∧
        ∀ s ∈ T, 1 ≤ s ∧ s ≤ L+n*q ∧ slot s q 0 u.val.val = b.val := by
  let bad := univ.biUnion (fail L q n R)
  let _ : Nonempty (U (L+n*q)) := BinDigits.nonempty (by omega)
  refine ⟨bad,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ∑ b : G q, ((fail L q n R b).card:ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _b : G q, (2:ℝ)^(R+3) * (Fintype.card (U (L+n*q)) * factor q ^ n) :=
        sum_le_sum fun b _ => one_bin hL hq n R b
      _ = _ := by
        rw [sum_const, card_univ, show Fintype.card (G q) = 3^q from Fintype.card_fin _,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
  · intro u hu b
    refine ⟨hits L q n u.val.val b, ?_, fun s hs =>
      ⟨hL.trans (depth hs).1,(depth hs).2⟩⟩
    exact le_of_not_gt fun ht => hu
      (mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)

/-- An upper bound on the fraction of units for which some bin has
fewer than R+3 hits. The extra three allow deletions after the trials. -/
noncomputable def rate (q R J : ℕ) : ℝ :=
  (3:ℝ)^q * 2^(R+3) * factor q ^ ((J-1)/q)

theorem many (hJ : 1 ≤ J) (hq : 1 ≤ q) (R : ℕ) :
    ∃ bad : Finset (U J), (bad.card:ℝ) / Fintype.card (U J) ≤ rate q R J ∧
      ∀ u ∉ bad, ∀ b : G q, ∃ T : Finset ℕ, R+3 ≤ T.card ∧
        ∀ s ∈ T, 1 ≤ s ∧ s ≤ J ∧ slot s q 0 u.val.val = b.val := by
  unfold rate
  generalize hn : (J-1)/q = n
  have le : n*q ≤ J-1 := hn ▸ Nat.div_mul_le_self _ _
  obtain ⟨L,hL,rfl⟩ : ∃ L, 1 ≤ L ∧ J = L+n*q := ⟨J-n*q,by omega,by omega⟩
  exact many_at hL hq n R

theorem decay (hq : 1 ≤ q) (R : ℕ) : Tendsto (rate q R) atTop (𝓝 0) := by
  have pos : 0 ≤ factor q := by
    unfold factor
    exact sub_nonneg.mpr (div_le_self zero_le_one
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))
  have lt : factor q < 1 := sub_lt_self _ (by positivity)
  have grow : Tendsto (fun J : ℕ => (J-1)/q) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m*q+1)] with J hJ
    exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one pos lt).comp grow
  unfold rate
  simpa only [Function.comp_def, mul_zero] using
    tend.const_mul ((3:ℝ)^q * 2^(R+3))

#print axioms many
#print axioms decay
end CollatzConjecture.FixedTrials

/-!
# The translated size interval for a single movable double

At scale 3^i each target interval has length three bins. The translated
whole-bin index is chosen to be one modulo the bin count. The two
remaining fractional parts then place the residue strictly inside.
-/
namespace CollatzConjecture.FixedArc
open BinDigits BinSlot Finset

variable {J i s q h : ℕ}

private theorem scaled (hq : q ≤ i) (hs : s ≤ i) (v : ℕ) :
    (3^(i-s)*(2^s*v) / 3^(i-q)) % 3^q = slot s q 0 v := by
  have eq : 3^(i-s)*(2^s*v) / 3^(i-q) = 3^q*(2^s*v) / 3^s := by
    calc
      _ = 3^q*(3^(i-s)*(2^s*v)) / (3^q*3^(i-q)) :=
        (Nat.mul_div_mul_left _ _ (by positivity)).symm
      _ = 3^(i-s)*(3^q*(2^s*v)) / (3^(i-s)*3^s) := by
        rw [← pow_add, Nat.add_sub_of_le hq, ← pow_add, Nat.sub_add_cancel hs,
          mul_left_comm]
      _ = _ := Nat.mul_div_mul_left _ _ (by positivity)
  rw [eq, ← Nat.mod_mul_left_div_self, Nat.mul_mod_mul_left]
  rfl

private theorem target (q a : ℕ) : ∃ b : G q, a + b.val ≡ 1 [MOD 3^q] := by
  let Q := 3^q
  have lt : a % Q < Q := Nat.mod_lt _ (by unfold Q; positivity)
  refine ⟨⟨(Q-a%Q+1)%Q,Nat.mod_lt _ (by unfold Q; positivity)⟩,?_⟩
  change a + (Q-a%Q+1)%Q ≡ 1 [MOD Q]
  calc
    _ ≡ a%Q + (Q-a%Q+1) [MOD Q] :=
      (Nat.mod_modEq a Q).symm.add (Nat.mod_modEq _ _)
    _ = Q+1 := by omega
    _ ≡ 1 [MOD Q] := by simp [Nat.ModEq]

private theorem interior {W Q a x : ℕ} (hw : 0 < W)
    (hit : a/W + x/W ≡ 1 [MOD Q]) :
    ∃ w, 0 < w ∧ w < 3*W ∧ w ≡ a+x [MOD W*Q] := by
  refine ⟨a%W + x%W + W, by omega, ?_, ?_⟩
  · have := Nat.mod_lt a hw
    have := Nat.mod_lt x hw
    omega
  · have eq := (hit.symm.mul_left' W).add_left (a%W + x%W)
    rw [mul_one, mul_add, add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div] at eq
    exact eq

/-- The target depends on the translation a. Every trial hitting that
target has a representative in the strict size interval. -/
theorem translated (hi : h+1 ≤ i) (a v : ℕ) :
    ∃ b : G (h+1), ∀ s ≤ i, slot s (h+1) 0 v = b.val →
      ∃ w, 0 < w ∧ w < 3^(i-h) ∧ w ≡ a + 3^(i-s)*(2^s*v) [MOD 3^i] := by
  obtain ⟨b,hb⟩ := target (h+1) (a / 3^(i-(h+1)))
  refine ⟨b,?_⟩
  intro s hs hit
  have eq : 3^(i-s)*(2^s*v) / 3^(i-(h+1)) ≡ b.val [MOD 3^(h+1)] :=
    (scaled hi hs v).trans (hit.trans (Nat.mod_eq_of_lt b.isLt).symm)
  have inside := interior (by positivity) ((eq.add_left _).trans hb)
  rw [← pow_add, Nat.sub_add_cancel hi, ← pow_succ',
    show i-(h+1)+1 = i-h by omega] at inside
  exact inside

/-- The same exceptional set works for every translation A and every
admissible number i of inverse odd steps. -/
theorem many (hJ : 1 ≤ J) (h R : ℕ) :
    ∃ bad : Finset (U J), (bad.card:ℝ) / Fintype.card (U J) ≤ FixedTrials.rate (h+1) R J ∧
      ∀ u ∉ bad, ∀ i E A : ℕ, J ≤ i → h+1 ≤ i → 2^E*u.val.val ≡ 1 [MOD 3^J] →
      ∃ T : Finset ℕ, R+3 ≤ T.card ∧ ∀ s ∈ T, 1 ≤ s ∧ s ≤ J ∧
        ∃ w, 0 < w ∧ w < 3^(i-h) ∧ 2^E*w ≡ A + 3^(i-s)*2^s [MOD 3^i] := by
  obtain ⟨bad,size,good⟩ := FixedTrials.many hJ (by omega : 1 ≤ h+1) R
  refine ⟨bad,size,?_⟩
  intro u hu i E A hJi hi inv
  let v := (UnitTransfer.inverse (hJ.trans hJi) E).val.val
  have hv : 2^E*v ≡ 1 [MOD 3^i] := UnitTransfer.inverse_spec _ _
  obtain ⟨b,inside⟩ := translated hi (v*A) u.val.val
  obtain ⟨T,sizeT,spec⟩ := good u hu b
  refine ⟨T,sizeT,?_⟩
  intro s hs
  obtain ⟨pos,le,hit⟩ := spec s hs
  have si := le.trans hJi
  obtain ⟨w,wp,ws,eq⟩ := inside s si hit
  refine ⟨pos,le,w,wp,ws,(eq.mul_left _).trans ?_⟩
  have suffix := ((inv.of_dvd (Nat.pow_dvd_pow 3 le)).mul_left' (3^(i-s))).mul_right (2^s)
  rw [← pow_add, Nat.sub_add_cancel si, mul_one] at suffix
  rw [mul_add, ← mul_assoc (2^E) v, show 2^E * (3^(i-s)*(2^s*u.val.val)) =
    3^(i-s)*(2^E*u.val.val)*2^s by ring]
  exact (show 2^E*v*A ≡ A [MOD 3^i] by simpa using hv.mul_right A).add suffix

#print axioms translated
#print axioms many
end CollatzConjecture.FixedArc

/-!
# Lower density at a fixed offset

Each first level with one spare double gives one candidate. We discard
the candidates charged to a drift failure and those for which the inverse
multiplier misses a required interval of trits.
-/

namespace CollatzConjecture.FixedDensity
open Finset Filter Asymptotics ReferenceConstruct ReferenceBudget ReferenceBest
open FixedThreshold MarksFinish BinDigits

def Construction (h R : ℕ) : Prop :=
  ∀ N i r J : ℕ, 100 ≤ N → 3*h ≤ N → 100 ≤ r → i = N+5+h →
    i = first (best r+1) → r+J ≤ i →
    (∀ A : ℕ, ∃ T : Finset ℕ, R+3 ≤ T.card ∧ ∀ s ∈ T, 1 ≤ s ∧ s ≤ J ∧
      ∃ w, 0 < w ∧ w < 3^(i-h) ∧
        2^(4*N+102+i+total i)*w ≡ A + 3^(i-s)*2^s [MOD 3^i]) →
    Many N (i-1) i R

open Classical in
noncomputable def good (h R X : ℕ) : Finset ℕ :=
  (range X).filter fun N => Many N (N+5+h-1) (N+5+h) R

noncomputable def exponent (h N : ℕ) : ℕ :=
  4*N+102+(N+5+h)+total (N+5+h)

theorem strict (h : ℕ) : StrictMono (exponent h) := by
  intro a b ab
  have := total_mono (show a+5+h ≤ b+5+h by omega)
  unfold exponent
  omega

variable {X J h R : ℕ}

theorem space {i r : ℕ} (lo : 3^(24*J) ≤ X)
    (budget : total i = best r + 1) (drift : ReferenceBlock.Drift X r) :
    r+J ≤ i := by
  have paid := payable (Nat.succ_pos (best r)) budget.ge
  have overB : 5308443*2^(i+best r) ≤ 8*(4*3^i) := by
    have := (Nat.mul_le_mul_left 5308443 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i+best r ≤ i+(best r+1) by omega))).trans paid
    omega
  exact ReferenceSpare.spare overB le_rfl (ReferenceDemand.logsize lo) drift

theorem hits (h R : ℕ) (big : 100+h ≤ X) (large : 1000000 ≤ J) (lo : 3^(24*J) ≤ X) :
    ∃ missing : Finset ℕ, (missing.card:ℝ) ≤ 21*X*FixedTrials.rate (h+1) R J ∧
    ∀ N < X, N ∉ missing → J ≤ N+5+h → ∀ A : ℕ, ∃ T : Finset ℕ,
      R+3 ≤ T.card ∧ ∀ s ∈ T, 1 ≤ s ∧ s ≤ J ∧
        ∃ w, 0 < w ∧ w < 3^(N+5+h-h) ∧
          2^(exponent h N)*w ≡ A + 3^(N+5+h-s)*2^s [MOD 3^(N+5+h)] := by
  have hJ : 1 ≤ J := by omega
  let _ : Nonempty (U J) := BinDigits.nonempty hJ
  have pos : 0 < (Fintype.card (U J):ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨B,size,arc⟩ := FixedArc.many hJ h R
  let V := fun N => UnitTransfer.inverse hJ (exponent h N)
  let missing := (range X).filter fun N => V N ∈ B
  have small : ∀ N ∈ missing, exponent h N < 20*X := by
    intro N hn
    have := mem_range.mp (mem_filter.mp hn).1
    have := MarksBlock.total_le (N+5+h)
    unfold exponent
    omega
  have transfer := UnitTransfer.transfer hJ (MarksBlock.period large lo) missing
    (exponent h) V B (strict h).injective.injOn small
    (fun _ _ => UnitTransfer.inverse_spec hJ _) (fun _ hn => (mem_filter.mp hn).2)
  refine ⟨missing, ?_, ?_⟩
  · calc
      _ ≤ 21*(X:ℝ)*B.card / Fintype.card (U J) := by
        apply (le_div_iff₀ pos).mpr
        exact_mod_cast transfer
      _ = 21*(X:ℝ)*((B.card:ℝ) / Fintype.card (U J)) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left size (by positivity)
  · intro N hn outside depth A
    exact arc (V N) (fun hv => outside (mem_filter.mpr ⟨mem_range.mpr hn,hv⟩))
      _ _ A depth (by omega) (UnitTransfer.inverse_spec hJ _)

def cutoff (h : ℕ) := 105+4*h

noncomputable def cost (h : ℕ) : ℝ := 3*(max (cutoff h) (5+h) : ℕ) + 22

theorem quantitative (build : Construction h R)
    (big : 100+h ≤ X) (large : 1000000 ≤ J) (lo : 3^(24*J) ≤ X) :
    CrossLog.beta * X < 3*((good h R X).card:ℝ) + 63*X*FixedTrials.rate (h+1) R J +
      3*(driftBad X).card + cost h := by
  classical
  obtain ⟨missing,loss,hit⟩ := hits h R big large lo
  let charged := (driftBad X).image (fun r => first (best r + 1) - 5 - h)
  let S := shifted (cutoff h) h (X-1)
  have sub : S ⊆ good h R X ∪ missing ∪ charged := by
    intro N hn
    obtain ⟨nx,r,hr,ri,eq,budget,_⟩ := shifted_spec hn
    unfold cutoff at hr
    have nX : N < X := by omega
    simp only [mem_union]
    by_cases bad : r ∈ driftBad X
    · exact Or.inr (mem_image.mpr ⟨r,bad,by omega⟩)
    by_cases miss : N ∈ missing
    · exact Or.inl (Or.inr miss)
    have drift : ReferenceBlock.Drift X r := by
      by_contra fail
      exact bad (mem_driftBad.mpr ⟨by omega,fail⟩)
    have gap := space lo budget drift
    exact Or.inl (Or.inl (mem_filter.mpr ⟨mem_range.mpr nX,
      build N (N+5+h) r J (by omega) (by omega) (by omega) rfl eq.symm gap
        (hit N nX miss (by omega))⟩))
  have count : (S.card:ℝ) ≤ (good h R X).card + (missing.card:ℝ) + (driftBad X).card := by
    have c : S.card ≤ (good h R X).card + missing.card + (driftBad X).card :=
      (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) card_image_le))
    exact_mod_cast c
  have beta_pos : 0 < CrossLog.beta := by
    rw [CrossLog.beta, CrossLog.lam, sub_pos, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have density : CrossLog.beta * X < 3*(S.card:ℝ) + cost h := by
    have left : CrossLog.beta * X ≤ CrossLog.beta * ((X-1+5+h:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) beta_pos.le
    unfold cost
    rw [← add_assoc]
    exact left.trans_lt (shifted_density (cutoff h) h (X-1))
  linarith only [density, count, loss]

theorem eventually_lower (build : Construction h R)
    (sparse : (fun X => ((driftBad X).card:ℝ)) =o[atTop] fun X => (X:ℝ))
    {a : ℝ} (ha : a < CrossLog.beta/3) :
    ∀ᶠ X : ℕ in atTop, a < ((good h R X).card : ℝ) / X := by
  let δ := CrossLog.beta/3 - a
  have hd : 0 < δ := sub_pos.mpr ha
  have growth := MarksBlock.growth (j := MarksBlock.index)
    (MarksBlock.index_scale.mono fun _ h => h.2)
  have tiny := ((FixedTrials.decay (by omega : 1 ≤ h+1) R).comp growth).eventually
    (gt_mem_nhds (show 0 < δ/63 by positivity))
  have size := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (cost h/δ))
  filter_upwards [MarksBlock.index_scale, growth.eventually (eventually_ge_atTop 1000000),
    eventually_ge_atTop (100+h), tiny, sparse.bound (show 0 < δ/3 by positivity), size]
    with X scale large big rate rare cnt
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at rare
  change FixedTrials.rate (h+1) R (MarksBlock.index X) < δ/63 at rate
  have fixed := (div_le_iff₀ hd).mp cnt
  have small := mul_le_mul_of_nonneg_left rate.le (Nat.cast_nonneg (α:=ℝ) X)
  rw [lt_div_iff₀ (show 0 < (X:ℝ) by exact_mod_cast (show 0 < X by omega))]
  have bnd := quantitative build big large scale.1
  dsimp only [δ] at fixed small rare
  linarith only [fixed, small, rare, bnd]

/-- Lower density among the integers N in [0,X), at fixed offset and multiplicity. -/
theorem lower_density (build : Construction h R)
    (sparse : (fun X => ((driftBad X).card:ℝ)) =o[atTop] fun X => (X:ℝ)) :
    CrossLog.beta/3 ≤ liminf (fun X => ((good h R X).card:ℝ) / X) atTop := by
  classical
  refine (le_liminf_iff ?_ ?_).mpr (fun _ ha => eventually_lower build sparse ha)
  · apply isCoboundedUnder_ge_of_eventually_le _ (x := 1)
    filter_upwards [eventually_gt_atTop 0] with X hX
    apply (div_le_iff₀ (Nat.cast_pos.mpr hX)).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (card_range X))
  · refine ⟨0, ?_⟩
    change ∀ᶠ X : ℕ in atTop, 0 ≤ ((good h R X).card:ℝ) / X
    exact Eventually.of_forall fun _ => by positivity

#print axioms quantitative
#print axioms lower_density
end CollatzConjecture.FixedDensity

/-!
# The least excess as an integer minimum on the actual shortcut orbit

For a Fits buyer the algebraic rise vertices are the iterates beginning
two steps after 9B−1. Every affordable contact has strictly positive
excess, so the natural-valued minimum includes every possible contact.
-/
namespace CollatzConjecture.FirstOrbit
open Function SparseCylinderFitsCount ReferenceActual ReferenceShared

variable {N k q j y mq e : ℕ}

theorem preamble (k : ℕ) : shortcutStep^[2] (9*(10+144*k)-1) = 972*k+67 := by
  have odd : ¬ Even (9*(10+144*k)-1) := by rw [Nat.even_iff]; omega
  have first : shortcutStep (9*(10+144*k)-1) = 134+1944*k := by
    rw [shortcutStep, ite_eq_right odd]
    omega
  have even : Even (134+1944*k) := by rw [Nat.even_iff]; omega
  change shortcutStep (shortcutStep (9*(10+144*k)-1)) = _
  rw [first, shortcutStep, ite_eq_left even]
  omega

theorem vertex (fit : Fits N k) (hq : q ≤ 4*N+102) :
    2^q*(shortcutStep^[q+2] (9*(10+144*k)-1)+1) = 3^q*(972*k+68) := by
  induction q with
  | zero => rw [zero_add,preamble,pow_zero,pow_zero]
  | succ q ih =>
    have prev := ih (by omega)
    have base : 2^(q+1) ∣ 972*k+68 := by
      rw [show 972*k+68 = 972*k+67+1 by omega, (RiseCount.data fit).1]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
    have even : 2 ∣ shortcutStep^[q+2] (9*(10+144*k)-1)+1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos q)
      rw [← pow_succ,prev]
      exact dvd_mul_of_dvd_right base _
    have odd : ¬ Even (shortcutStep^[q+2] (9*(10+144*k)-1)) := by
      rw [Nat.even_iff]
      omega
    have step : 2*(shortcutStep (shortcutStep^[q+2] (9*(10+144*k)-1))+1) =
        3*(shortcutStep^[q+2] (9*(10+144*k)-1)+1) := by
      rw [shortcutStep, ite_eq_right odd]
      omega
    rw [show q+1+2 = q+2+1 by omega, iterate_succ_apply', pow_succ 2, pow_succ 3,
      mul_assoc, step, mul_left_comm, prev]
    ring

theorem vertex_iff (fit : Fits N k) (hq : q ≤ 4*N+102) :
    2^q*(mq+1) = 3^q*(972*k+68) ↔ mq = shortcutStep^[q+2] (9*(10+144*k)-1) := by
  rw [← vertex fit hq]
  exact ⟨fun eq => Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos q) eq),
    fun eq => by rw [eq]⟩

theorem odd_gt (fit : Fits N k) (hq : q ≤ 4*N+102) (_hy : 0 < y)
    (pay : 196609*y ≤ 10+144*k)
    (meet : shortcutStep^[j] y = shortcutStep^[q+2] (9*(10+144*k)-1)) :
    q < shortcutOddCount j y := by
  by_contra! early
  obtain ⟨w,path,cnt⟩ := RiseCount.reversePath j y
  rw [meet] at path
  obtain ⟨height,pos,_⟩ := RiseCount.data fit
  have rise : 2^q*(shortcutStep^[q+2] (9*(10+144*k)-1)+1) =
      3^q*(972*k+67+1) := vertex fit hq
  have := (ReferencePrice.fits height pos rise path (by omega) (by omega)).1
  omega

theorem visit_iff (fit : Fits N k) :
    Visit N k e ↔ ∃ q j y : ℕ, q ≤ 4*N+102 ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
      shortcutStep^[j] y = shortcutStep^[q+2] (9*(10+144*k)-1) ∧
      shortcutOddCount j y = q+e := by
  constructor
  · rintro ⟨q,j,y,mq,hq,⟨rise,hy,pay,meet⟩,cnt⟩
    exact ⟨q,j,y,hq,hy,pay,meet.trans ((vertex_iff fit hq).mp rise),cnt⟩
  · rintro ⟨q,j,y,hq,hy,pay,meet,cnt⟩
    exact ⟨q,j,y,_,hq,⟨vertex fit hq,hy,pay,meet⟩,cnt⟩

theorem first_iff (fit : Fits N k) :
    First N k e ↔
      (∃ q j y : ℕ, q ≤ 4*N+102 ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
        shortcutStep^[j] y = shortcutStep^[q+2] (9*(10+144*k)-1) ∧
        shortcutOddCount j y = q+e) ∧
      ∀ q j y : ℕ, q ≤ 4*N+102 → 0 < y → 196609*y ≤ 10+144*k →
        shortcutStep^[j] y = shortcutStep^[q+2] (9*(10+144*k)-1) →
        q+e ≤ shortcutOddCount j y := by
  rw [First,visit_iff fit]
  apply and_congr_right
  intro _
  constructor
  · intro least q j y hq hy pay meet
    have pos := odd_gt fit hq hy pay meet
    have := least (shortcutOddCount j y-q)
      ((visit_iff fit).mpr ⟨q,j,y,hq,hy,pay,meet,by omega⟩)
    omega
  · intro least f visit
    obtain ⟨q,j,y,hq,hy,pay,meet,cnt⟩ := (visit_iff fit).mp visit
    have := least q j y hq hy pay meet
    omega

theorem first_iff_int (fit : Fits N k) :
    First N k e ↔ IsLeast {d : ℤ | ∃ q j y : ℕ, q ≤ 4*N+102 ∧ 0 < y ∧
      196609*y ≤ 10+144*k ∧ shortcutStep^[j] y = shortcutStep^[q+2] (9*(10+144*k)-1) ∧
      (shortcutOddCount j y : ℤ) - q = d} (e:ℤ) := by
  rw [first_iff fit]
  constructor
  · rintro ⟨⟨q,j,y,hq,hy,pay,meet,cnt⟩,least⟩
    refine ⟨⟨q,j,y,hq,hy,pay,meet,by omega⟩,?_⟩
    rintro d ⟨q',j',y',hq',hy',pay',meet',cnt'⟩
    have := least q' j' y' hq' hy' pay' meet'
    omega
  · rintro ⟨⟨q,j,y,hq,hy,pay,meet,cnt⟩,least⟩
    refine ⟨⟨q,j,y,hq,hy,pay,meet,by omega⟩,?_⟩
    intro q' j' y' hq' hy' pay' meet'
    have h : (e:ℤ) ≤ (shortcutOddCount j' y' : ℤ)-q' :=
      least ⟨q',j',y',hq',hy',pay',meet',rfl⟩
    omega

#print axioms vertex
#print axioms odd_gt
#print axioms first_iff
#print axioms first_iff_int
end CollatzConjecture.FirstOrbit

/-!
# First affordable excess at a prescribed fixed offset

These buyers have a first affordable meeting at exactly N+5+h.
The lower density concerns the levels with at least R such buyers.
-/
namespace CollatzConjecture.FixedMinimum
open FixedDensity ReferenceConstruct ReferenceShared SparseCylinderFitsCount
open Filter Finset Asymptotics

theorem construction {h : ℕ} (hh : 1 ≤ h) (R : ℕ) : Construction h R := by
  intro N i r J hn room hr level price space hits
  obtain ⟨U,size,supply⟩ := FixedSupply.supply price space hits
  exact FixedBuyer.count hh hn room hr level price U size supply

theorem buyers {N X h R : ℕ} :
    N ∈ good h R X ↔ N < X ∧ ∃ V : Finset ℕ, R ≤ V.card ∧
      ∀ k ∈ V, Fits N k ∧ k%3^11=1 ∧ First N k (N+5+h) := by
  classical
  rw [good, Finset.mem_filter, Finset.mem_range, Many]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e,lo,hi,v⟩
    have eq : e=N+5+h := by omega
    exact eq ▸ v
  · exact fun v => ⟨N+5+h,by omega,le_rfl,v⟩

theorem fixed {h : ℕ} (hh : 1 ≤ h) (R : ℕ) :
    CrossLog.beta/3 ≤ liminf (fun X => ((good h R X).card:ℝ) / X) atTop :=
  lower_density (construction hh R) DriftMinimum.sparse

theorem both :
    ((fun X => ((MarksFinish.failing X).card:ℝ)) =o[atTop] fun X => (X:ℝ)) ∧
    ∀ h R : ℕ, 1 ≤ h →
      CrossLog.beta/3 ≤ liminf (fun X => ((good h R X).card:ℝ)/X) atTop :=
  ⟨DriftMinimum.growing,fun _ R hh => fixed hh R⟩

#print axioms construction
#print axioms buyers
#print axioms fixed
#print axioms both
end CollatzConjecture.FixedMinimum

/-!
# Logarithmically many first payments at a fixed offset

For q = h+1, a block of 2·3^q fresh trials cuts the exceptional fraction
by at least half. This offsets the factor two charged per required hit.
Leaving at least one additional trial per hit yields geometric decay.
-/
namespace CollatzConjecture.FixedLog
open Filter Finset FixedTrials MarksBlock ReferenceConstruct ReferenceShared
open SparseCylinderFitsCount
open scoped Topology

def quota (q J : ℕ) := J / (4*q*3^q)

def wanted (h N : ℕ) := quota (h+1) (index N)

theorem wanted_mono (h : ℕ) : Monotone (wanted h) :=
  fun _ _ ab => Nat.div_le_div_right (Nat.log_mono_right ab)

theorem quota_growth {q : ℕ} (hq : 1 ≤ q) : Tendsto (quota q) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n*(4*q*3^q))] with J hJ
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr hJ

theorem wanted_growth (h : ℕ) : Tendsto (wanted h) atTop atTop :=
  (quota_growth (Nat.succ_pos h)).comp (growth (index_scale.mono fun _ a => a.2))

private theorem bounds (q : ℕ) : 0 ≤ factor q ∧ factor q < 1 := by
  unfold factor
  exact ⟨sub_nonneg.mpr (div_le_self zero_le_one
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))),
    sub_lt_self _ (by positivity)⟩

theorem half (q : ℕ) : 2 * factor q ^ (2*3^q) ≤ 1 := by
  let x : ℝ := 1/(2*3^q)
  have hx : 0 ≤ x := by unfold x; positivity
  have hf := (bounds q).1
  have two : (2:ℝ) ≤ (1+x)^(2*3^q) := by
    have h := one_add_mul_le_pow (show -2 ≤ x by linarith) (2*3^q)
    have eq : ((2*3^q:ℕ):ℝ) * x = 1 := by
      unfold x
      push_cast
      field_simp
    linarith only [h, eq]
  calc
    _ ≤ (1+x)^(2*3^q) * factor q ^ (2*3^q) :=
      mul_le_mul_of_nonneg_right two (by positivity)
    _ = ((1+x)*factor q)^(2*3^q) := (mul_pow _ _ _).symm
    _ ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      change (1+x)*(1-x) ≤ 1
      nlinarith [sq_nonneg x]

theorem trials {q : ℕ} (hq : 1 ≤ q) (J : ℕ) :
    (2*3^q+1)*quota q J ≤ (J-1)/q := by
  rcases Nat.eq_zero_or_pos (quota q J) with z | pos
  · simp [z]
  have n : 2 ≤ 2*3^q := Nat.le_mul_of_pos_right _ (by positivity)
  have less : (2*3^q+1)*quota q J*q < 2*(2*3^q)*quota q J*q :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) pos) hq
  have le : 2*(2*3^q)*quota q J*q ≤ J := by
    rw [show 2*(2*3^q)*quota q J*q = quota q J*(4*q*3^q) by ring]
    exact Nat.div_mul_le_self _ _
  exact (Nat.le_div_iff_mul_le hq).mpr (by omega)

theorem rate_bound {q : ℕ} (hq : 1 ≤ q) (J : ℕ) :
    rate q (quota q J) J ≤ (3:ℝ)^q * 2^3 * factor q ^ quota q J := by
  obtain ⟨pos, lt⟩ := bounds q
  have single : 2 * factor q ^ (2*3^q+1) ≤ factor q := by
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (half q) pos).trans_eq (one_mul _)
  unfold rate
  calc
    _ ≤ (3:ℝ)^q * 2^(quota q J+3) * factor q ^ ((2*3^q+1)*quota q J) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos lt.le (trials hq J)) (by positivity)
    _ = (3:ℝ)^q * 2^3 * (2 * factor q ^ (2*3^q+1)) ^ quota q J := by
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) single _) (by positivity)

theorem decay {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun J => rate q (quota q J) J) atTop (𝓝 0) := by
  obtain ⟨pos, lt⟩ := bounds q
  have seq := (tendsto_pow_atTop_nhds_zero_of_lt_one pos lt).comp (quota_growth hq)
  have upper := seq.const_mul ((3:ℝ)^q * 2^3)
  rw [mul_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper ?_ (rate_bound hq)
  intro J
  change 0 ≤ rate q (quota q J) J
  unfold rate
  positivity

open Classical in
noncomputable def levels (h X : ℕ) : Finset ℕ :=
  (range X).filter fun N => ∃ V : Finset ℕ, wanted h N ≤ V.card ∧
    ∀ k ∈ V, Fits N k ∧ k%3^11=1 ∧ First N k (N+5+h)

theorem sub (h X : ℕ) : FixedDensity.good h (wanted h X) X ⊆ levels h X := by
  classical
  intro N hn
  obtain ⟨lt,V,size,all⟩ := FixedMinimum.buyers.mp hn
  exact mem_filter.mpr ⟨mem_range.mpr lt,V,(wanted_mono h lt.le).trans size,all⟩

theorem eventually_lower {h : ℕ} (hh : 1 ≤ h) {a : ℝ} (ha : a < CrossLog.beta/3) :
    ∀ᶠ X : ℕ in atTop, a < ((levels h X).card:ℝ) / X := by
  let δ := CrossLog.beta/3 - a
  have hd : 0 < δ := sub_pos.mpr ha
  have rise := growth (j := index) (index_scale.mono fun _ h => h.2)
  have tiny := ((decay (Nat.succ_pos h)).comp rise).eventually
    (gt_mem_nhds (show 0 < δ/63 by positivity))
  have size := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (FixedDensity.cost h/δ))
  filter_upwards [index_scale, rise.eventually (eventually_ge_atTop 1000000),
    eventually_ge_atTop (100+h), tiny, DriftMinimum.sparse.bound (show 0 < δ/3 by positivity), size]
    with X scale large big rt rare cnt
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at rare
  change rate (h+1) (wanted h X) (index X) < δ/63 at rt
  have fixed := (div_le_iff₀ hd).mp cnt
  have small := mul_le_mul_of_nonneg_left rt.le (Nat.cast_nonneg (α:=ℝ) X)
  rw [lt_div_iff₀ (show 0 < (X:ℝ) by exact_mod_cast (show 0 < X by omega))]
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (card_le_card (sub h X)))
  have bnd := FixedDensity.quantitative (FixedMinimum.construction hh (wanted h X))
    big large scale.1
  dsimp only [δ] at fixed small rare
  linarith only [fixed, small, rare, bnd]

/-- At least floor(log_{3^24}(N)/(4(h+1)3^(h+1))) distinct buyers
have their first payment at N+5+h on a set of lower density at least β/3. -/
theorem logarithmic {h : ℕ} (hh : 1 ≤ h) :
    CrossLog.beta/3 ≤ liminf (fun X => ((levels h X).card:ℝ) / X) atTop := by
  classical
  refine (le_liminf_iff ?_ ?_).mpr (fun _ ha => eventually_lower hh ha)
  · apply isCoboundedUnder_ge_of_eventually_le _ (x := 1)
    filter_upwards [eventually_gt_atTop 0] with X hX
    apply (div_le_iff₀ (Nat.cast_pos.mpr hX)).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (card_range X))
  · refine ⟨0, ?_⟩
    change ∀ᶠ X : ℕ in atTop, 0 ≤ ((levels h X).card:ℝ) / X
    exact Eventually.of_forall fun _ => by positivity

#print axioms wanted_growth
#print axioms rate_bound
#print axioms logarithmic
end CollatzConjecture.FixedLog

/-!
# A common set of first excesses for a growing range of offsets

For each selected M, many buyers first pay at excess M+5 on every level
N=M-h for 1 ≤ h ≤ width M. This also treats any eventually admissible
nondecreasing choice of offset h(N), by counting the gaps in N+h(N).
-/
namespace CollatzConjecture.FixedRange
open Filter Finset FixedTrials FixedThreshold FixedDensity MarksBlock MarksFinish
open ReferenceBest ReferenceShared SparseCylinderFitsCount

def width (X : ℕ) := Nat.log 3 (index X) / 2

theorem mono : Monotone width :=
  fun _ _ ab => Nat.div_le_div_right (Nat.log_mono_right (Nat.log_mono_right ab))

theorem rise : Tendsto width atTop atTop := by
  have t := growth (j := index) (index_scale.mono fun _ a => a.2)
  apply tendsto_atTop.2
  intro n
  filter_upwards [t.eventually (eventually_ge_atTop (3^(n*2)))] with X hX
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < 3) hX)

variable {J H h X : ℕ}

private theorem ample (big : 20 ≤ H) : 36*(H+1)*2^H < 3^H := by
  induction H, big using Nat.le_induction with
  | base => decide
  | succ H big ih =>
    rw [pow_succ, pow_succ]
    have := Nat.mul_le_mul_right (2^H) big
    nlinarith only [ih, this, show 0 < (2:ℕ)^H by positivity]

theorem trials (big : 20 ≤ H) (room : 3^(2*H) ≤ J) (hh : h ≤ H) :
    2*3^(h+1)*(2^H+5*H) ≤ (J-1)/(h+1) := by
  have total : 2*3^(h+1)*(2^H+5*H)*(h+1) < J := by
    calc
      _ ≤ 2*3^(H+1)*(6*2^H)*(H+1) := by
        have lt : H < 2^H := Nat.lt_two_pow_self
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)) (by omega)
      _ = 36*(H+1)*2^H*3^H := by rw [pow_succ]; ring
      _ < 3^H*3^H := Nat.mul_lt_mul_of_pos_right (ample big) (by positivity)
      _ = 3^(2*H) := by rw [two_mul, pow_add]
      _ ≤ J := room
  exact (Nat.le_div_iff_mul_le (show 0 < h+1 by omega)).mpr (Nat.le_sub_one_of_lt total)

theorem uniform_rate (big : 20 ≤ H) (room : 3^(2*H) ≤ J) (hh : h ≤ H) :
    rate (h+1) (2^H) J ≤ 24*(1/8:ℝ)^H := by
  let q := h+1
  have pos : 0 ≤ factor q := sub_nonneg.mpr (div_le_self zero_le_one
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))
  have small : factor q ≤ 1 := sub_le_self _ (by positivity)
  have half : factor q ^ (2*3^q) ≤ 1/2 := by linarith only [FixedLog.half q]
  have power : factor q ^ ((J-1)/q) ≤ (1/2:ℝ)^(2^H+5*H) := by
    refine (pow_le_pow_of_le_one pos small (trials big room hh)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) half _
  have simplify : (2:ℝ)^(2^H+3) * (1/2:ℝ)^(2^H+5*H) = 8*(1/32:ℝ)^H := by
    calc
      _ = ((2:ℝ)*(1/2))^(2^H:ℕ) * 2^3 * ((1/2:ℝ)^5)^H := by
        rw [pow_add, pow_add, pow_mul, mul_pow]
        ring
      _ = _ := by norm_num
  have bins : (3:ℝ)^q ≤ 3*4^H := by
    calc
      _ ≤ (3:ℝ)^(H+1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hh)
      _ = 3*3^H := pow_succ' _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  unfold rate
  calc
    _ ≤ (3:ℝ)^q * 2^(2^H+3) * (1/2)^(2^H+5*H) :=
      mul_le_mul_of_nonneg_left power (by positivity)
    _ = (3:ℝ)^q * (8*(1/32:ℝ)^H) := by rw [mul_assoc, simplify]
    _ ≤ (3*4^H) * (8*(1/32:ℝ)^H) := mul_le_mul_of_nonneg_right bins (by positivity)
    _ = 24*(1/8:ℝ)^H := by
      rw [show (1/8:ℝ) = 4*(1/32) by norm_num, mul_pow]
      ring

def Buyers (N h R : ℕ) : Prop :=
  ∃ V : Finset ℕ, R ≤ V.card ∧ ∀ k ∈ V, Fits N k ∧ k%3^11=1 ∧ First N k (N+5+h)

open Classical in
noncomputable def centers (X : ℕ) : Finset ℕ :=
  (range X).filter fun M => width M ≤ M ∧
    ∀ h, 1 ≤ h → h ≤ width M → Buyers (M-h) h (2^width M)

open Classical in
noncomputable def levels (f : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (range X).filter fun N => Buyers N (f N) (2^width N)

private theorem cost_union {missing : ℕ → Finset ℕ}
    (big : 20 ≤ H) (room : 3^(2*H) ≤ J)
    (size : ∀ h ∈ range (H+1),
      ((missing h).card:ℝ) ≤ 21*X*rate (h+1) (2^H) J) :
    (((range (H+1)).biUnion (fun h => (missing h).image (fun n => n+h))).card:ℝ)
      ≤ 504*X*(1/4:ℝ)^H := by
  calc
    _ ≤ ∑ h ∈ range (H+1), ((missing h).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
    _ ≤ ∑ _h ∈ range (H+1), 21*(X:ℝ)*(24*(1/8:ℝ)^H) := by
      refine sum_le_sum fun h hh => (size h hh).trans ?_
      exact mul_le_mul_of_nonneg_left (uniform_rate big room (Nat.le_of_lt_succ (mem_range.mp hh)))
        (by positivity)
    _ ≤ (2:ℝ)^H * (21*X*(24*(1/8:ℝ)^H)) := by
      rw [sum_const, nsmul_eq_mul, card_range]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show H+1 ≤ 2^H from Nat.lt_two_pow_self)
    _ = _ := by
      rw [show (1/4:ℝ) = 2*(1/8) by norm_num, mul_pow]
      ring

theorem quantitative (big : 20 ≤ H) (room : 3^(2*H) ≤ J)
    (large : 1000000 ≤ J) (lo : 3^(24*J) ≤ X) (hx : 100+H ≤ X) (wide : width X ≤ H) :
    CrossLog.beta * X < 3*((centers X).card:ℝ) + 1512*X*(1/4:ℝ)^H +
      3*(driftBad X).card + (12*H+337) := by
  classical
  have small : ∀ h ∈ range (H+1), 100+h ≤ X := by
    intro h hh
    have := mem_range.mp hh
    omega
  choose! missing size work using fun h hh =>
    FixedDensity.hits h (2^H) (small h hh) large lo
  let bad := (range (H+1)).biUnion (fun h => (missing h).image (fun n => n+h))
  have loss : (bad.card:ℝ) ≤ 504*X*(1/4:ℝ)^H := cost_union big room size
  let charged := (driftBad X).image (fun r => first (best r + 1) - 5)
  let S := shifted (cutoff H) 0 (X-1)
  have sub : S ⊆ centers X ∪ bad ∪ charged := by
    intro M hm
    obtain ⟨mx,r,hr,ri,eq,budget,_⟩ := shifted_spec hm
    unfold cutoff at hr
    have mX : M < X := by omega
    have span := (mono mX.le).trans wide
    simp only [mem_union]
    by_cases dr : r ∈ driftBad X
    · exact Or.inr (mem_image.mpr ⟨r,dr,by omega⟩)
    by_cases miss : M ∈ bad
    · exact Or.inl (Or.inr miss)
    have drift : ReferenceBlock.Drift X r := by
      by_contra fail
      exact dr (mem_driftBad.mpr ⟨by omega,fail⟩)
    have gap := space lo budget drift
    refine Or.inl (Or.inl (mem_filter.mpr ⟨mem_range.mpr mX,by omega,?_⟩))
    intro h hh hw
    have he : h ∈ range (H+1) := mem_range.mpr (by omega)
    have free : M-h ∉ missing h := fun ha =>
      miss (mem_biUnion.mpr ⟨h,he,mem_image.mpr ⟨M-h,ha,by omega⟩⟩)
    have nX : M-h < X := by omega
    have mk := FixedMinimum.construction hh (2^H) (M-h) (M-h+5+h) r J
      (by omega) (by omega) (by omega) rfl (by omega) (by omega)
      (work h he (M-h) nX free (by omega))
    have good : M-h ∈ FixedDensity.good h (2^H) X :=
      mem_filter.mpr ⟨mem_range.mpr nX,mk⟩
    obtain ⟨_,V,sz,spec⟩ := FixedMinimum.buyers.mp good
    exact ⟨V,(Nat.pow_le_pow_right (by decide) span).trans sz,spec⟩
  have count : (S.card:ℝ) ≤ (centers X).card + (bad.card:ℝ) + (driftBad X).card := by
    have c : S.card ≤ (centers X).card + bad.card + (driftBad X).card :=
      (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) card_image_le))
    exact_mod_cast c
  have beta_pos : 0 < CrossLog.beta := by
    rw [CrossLog.beta, CrossLog.lam, sub_pos, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have left : CrossLog.beta * X ≤ CrossLog.beta * ((X-1+5+0:ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) beta_pos.le
  have density := left.trans_lt (shifted_density (cutoff H) 0 (X-1))
  rw [max_eq_left (show 5+0 ≤ cutoff H by unfold cutoff; omega)] at density
  change CrossLog.beta * X < 3*(S.card:ℝ) + 3*(↑(105+4*H:ℕ):ℝ) + 22 at density
  push_cast at density
  linarith only [density,count,loss]

theorem compare {f : ℕ → ℕ} (inc : Monotone f) {C : ℕ}
    (ok : ∀ n ≥ C, 1 ≤ f n ∧ f n ≤ width n) (cx : C ≤ X) :
    (centers X).card ≤ (levels f X).card + width X + C := by
  classical
  let F : ℕ → ℕ := fun n => n+f n
  have strict : StrictMono F := fun _ _ ab => Nat.add_lt_add_of_lt_of_le ab (inc ab.le)
  let A := (range X).image F
  have cardA : A.card = X := (card_image_of_injective _ strict.injective).trans (card_range X)
  have uni : (centers X ∪ A).card ≤ X+width X := by
    rw [← card_range (X+width X)]
    apply card_le_card
    intro M hm
    apply mem_range.mpr
    rcases mem_union.mp hm with hc|ha
    · have := mem_range.mp (mem_filter.mp hc).1
      omega
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
      have := mem_range.mp hn
      exact Nat.add_lt_add_of_lt_of_le this ((inc this.le).trans (ok X cx).2)
  have sub : centers X ∩ A ⊆ (levels f X ∪ range C).image F := by
    intro M hm
    obtain ⟨hc,ha⟩ := mem_inter.mp hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨n,mem_union.mpr ?_,rfl⟩
    by_cases low : n < C
    · exact Or.inr (mem_range.mpr low)
    have w : width n ≤ width (F n) := mono (Nat.le_add_right _ _)
    obtain ⟨one,lim⟩ := ok n (by omega)
    have pay := (mem_filter.mp hc).2.2 (f n) one (lim.trans w)
    rw [show F n - f n = n by unfold F; omega] at pay
    obtain ⟨V,size,spec⟩ := pay
    exact Or.inl (mem_filter.mpr ⟨hn,V,(Nat.pow_le_pow_right (by decide) w).trans size,spec⟩)
  have le := (card_le_card sub).trans (card_image_le.trans (card_union_le _ _))
  rw [card_range] at le
  have := card_union_add_card_inter (centers X) A
  omega

private theorem negligible (x : 3^(2*H) ≤ X) : (H:ℝ) ≤ X*(1/4:ℝ)^H := by
  have ht : H*4^H ≤ X := by
    calc
      _ ≤ 2^H*4^H := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = (2*4)^H := (mul_pow _ _ _).symm
      _ ≤ (3^2)^H := Nat.pow_le_pow_left (by decide) H
      _ = 3^(2*H) := (pow_mul _ _ _).symm
      _ ≤ X := x
  rw [div_pow, one_pow, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  exact_mod_cast ht

theorem density {S : ℕ → Finset ℕ} (upper : ∀ X, S X ⊆ range X) (C : ℕ)
    (loss : ∀ X ≥ C, (centers X).card ≤ (S X).card + width X + C) :
    CrossLog.beta/3 ≤ liminf (fun X => ((S X).card:ℝ) / X) atTop := by
  refine (le_liminf_iff ?_ ?_).mpr ?_
  · apply isCoboundedUnder_ge_of_eventually_le _ (x := 1)
    filter_upwards [eventually_gt_atTop 0] with X hX
    apply (div_le_iff₀ (Nat.cast_pos.mpr hX)).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr ((card_le_card (upper X)).trans_eq (card_range X))
  · refine ⟨0, ?_⟩
    change ∀ᶠ X : ℕ in atTop, 0 ≤ ((S X).card:ℝ) / X
    exact Eventually.of_forall fun _ => by positivity
  intro a ha
  let δ := CrossLog.beta/3 - a
  have hd : 0 < δ := sub_pos.mpr ha
  have growing := growth (j := index) (index_scale.mono fun _ h => h.2)
  have tiny := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).comp rise).eventually (gt_mem_nhds (show 0 < δ/1527 by positivity))
  have size := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((337+3*(C:ℝ))/δ))
  filter_upwards [index_scale, growing.eventually (eventually_ge_atTop 1000000),
    rise.eventually (eventually_ge_atTop 100), eventually_ge_atTop C, tiny,
    DriftMinimum.sparse.bound (show 0 < δ/3 by positivity), size]
    with X scale large big cx rt rare cnt
  have room : 3^(2*width X) ≤ index X :=
    (Nat.pow_le_pow_right (by decide) (show 2*width X ≤ Nat.log 3 (index X)
      by unfold width; omega)).trans (Nat.pow_log_le_self _ (by omega))
  have le := room.trans (base scale.1)
  have lim : 100 + width X ≤ X := by
    have := (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (2*width X))).trans_le le
    omega
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at rare
  change (1/4:ℝ)^width X < δ/1527 at rt
  have fixed := (div_le_iff₀ hd).mp cnt
  have small := mul_le_mul_of_nonneg_left rt.le (Nat.cast_nonneg (α:=ℝ) X)
  have bnd := quantitative (by omega : 20 ≤ width X) room large scale.1 lim le_rfl
  have sub : ((centers X).card:ℝ) ≤ (S X).card + (width X:ℝ) + (C:ℝ) := by
    exact_mod_cast loss X cx
  dsimp only [δ] at fixed small rare
  rw [lt_div_iff₀ (show 0 < (X:ℝ) by exact_mod_cast (show 0 < X by omega))]
  linarith only [fixed,small,rare,bnd,sub,negligible le]

/-- Every offset is available at the same excess M+5 on its own shifted level M-h. -/
theorem simultaneous :
    CrossLog.beta/3 ≤ liminf (fun X => ((centers X).card:ℝ) / X) atTop := by
  classical
  exact density (S := centers) (fun _ => filter_subset _ _) 0 (by intros; omega)

/-- The chosen offset may increase with the level, including the full width. -/
theorem varying {f : ℕ → ℕ} (inc : Monotone f)
    (ok : ∀ᶠ n in atTop, 1 ≤ f n ∧ f n ≤ width n) :
    CrossLog.beta/3 ≤ liminf (fun X => ((levels f X).card:ℝ) / X) atTop := by
  classical
  obtain ⟨C,hC⟩ := eventually_atTop.mp ok
  exact density (S := levels f) (fun _ => filter_subset _ _) C (fun _ => compare inc hC)

theorem growing :
    CrossLog.beta/3 ≤ liminf (fun X => ((levels width X).card:ℝ) / X) atTop :=
  varying mono ((rise.eventually (eventually_ge_atTop 1)).mono fun _ a => ⟨a,le_rfl⟩)

/-- The method cannot use three successive first thresholds at one fixed level. -/
theorem no_three_first (i : ℕ) :
    ¬ (∀ d : ℕ, 1 ≤ d → d ≤ 3 → ∃ b, i+d = first b) := by
  intro all
  have jump : ∀ j b, j+1 = first b → ReferenceBudget.total j < ReferenceBudget.total (j+1) := by
    intro j b eq
    rw [eq, total_first]
    exact before (by omega)
  obtain ⟨a,ha⟩ := all 1 (by decide) (by decide)
  obtain ⟨b,hb⟩ := all 2 (by decide) (by decide)
  obtain ⟨c,hc⟩ := all 3 (by decide) (by decide)
  have one := jump i a ha
  have two : ReferenceBudget.total (i+1) < ReferenceBudget.total (i+2) := jump (i+1) b hb
  have three : ReferenceBudget.total (i+2) < ReferenceBudget.total (i+3) := jump (i+2) c hc
  have paid := payable (show 0 < ReferenceBudget.total i+3 by omega)
    (show ReferenceBudget.total i+3 ≤ ReferenceBudget.total (i+3) by omega)
  rw [show i+3+(ReferenceBudget.total i+3) = i+(ReferenceBudget.total i+1)+5 by omega,
    pow_add 2 _ 5, pow_add 3 i 3] at paid
  linarith only [paid, ReferenceBudget.strict_next i, show 0 ≤ (3:ℕ)^i by positivity]

#print axioms uniform_rate
#print axioms simultaneous
#print axioms varying
#print axioms growing
#print axioms no_three_first
end CollatzConjecture.FixedRange
