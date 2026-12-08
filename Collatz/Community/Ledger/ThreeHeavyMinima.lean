import Collatz.Ledger.CycleFormula
import Mathlib
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Collatz.Community.Ledger.PrimitiveCycleReduction
import Collatz.Community.Ledger.GeneralMatchingCycles
import Mathlib.Data.Finset.Sort

namespace CollatzConjecture.HeavyEpisode

private theorem run_identity {a x y : ℕ} (ha : 1 ≤ a) (m : ℕ)
    (p : AffineWord (List.replicate m 1 ++ [a]) x y) :
    2^(m+1)*(2^(a-1)*y+1)=3^(m+1)*(x+1) := by
  induction m generalizing x with
  | zero =>
    change AffineWord [a] x y at p
    cases p with
    | cons hs ht =>
      cases ht
      have he : 2^a = 2^(a-1)*2 := by
        conv_lhs => rw [show a = (a-1)+1 by omega, pow_succ]
      rw [he] at hs
      norm_num
      nlinarith only [hs]
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append] at p
    cases p with
    | @cons _ _ _ z _ hs ht =>
      have he : 2*(z+1)=3*(x+1) := by norm_num at hs; omega
      calc
        2^(m+1+1)*(2^(a-1)*y+1) = 2*(2^(m+1)*(2^(a-1)*y+1)) := by ring
        _ = 3^(m+1)*(2*(z+1)) := by rw [ih ht]; ring
        _ = 3^(m+1+1)*(x+1) := by rw [he]; ring

/-- The orbit across a run of ordinary odd rises followed by a heavy gap. -/
theorem shifted_identity {r a x y : ℕ} (hr : 1 ≤ r) (ha : 2 ≤ a)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) :
    2^r*(2^(a-1)*y+1)=3^r*(x+1) := by
  have h := run_identity (by omega : 1 ≤ a) (r-1) p
  rwa [show r-1+1=r by omega] at h

/-- The length of the preceding run is controlled by the dyadic valuation of its first state plus one. -/
theorem start_dvd {r a x y : ℕ} (hr : 1 ≤ r) (ha : 2 ≤ a)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) : 2^r ∣ x+1 := by
  apply ((by decide : Nat.Coprime 2 3).pow r r).dvd_of_dvd_mul_left
  exact ⟨_,(shifted_identity hr ha p).symm⟩

/-- The logarithmic output cost across a heavy gap. -/
theorem log_episode_bound {r a x y : ℕ} (hr : 1 ≤ r) (ha : 2 ≤ a)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) :
    Real.log ((2:ℝ)^(a-1)*y+1) ≤ (Real.log 3 / Real.log 2) * Real.log ((x:ℝ)+1) := by
  have hrw : (2:ℝ)^r ≤ (x:ℝ)+1 := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < x+1) (start_dvd hr ha p)
  have hclock := Real.log_le_log (by positivity : (0:ℝ)<2^r) hrw
  rw [Real.log_pow] at hclock
  have he : (2:ℝ)^r*(2^(a-1)*y+1)=3^r*(x+1) := by exact_mod_cast shifted_identity hr ha p
  have hlog := congrArg Real.log he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at hlog
  have h23 := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)
  have hmul := mul_le_mul_of_nonneg_right hclock (sub_nonneg.mpr h23.le)
  rw [div_mul_eq_mul_div,(le_div_iff₀ (by positivity : (0:ℝ)<Real.log 2))]
  linear_combination hmul + Real.log 2 * hlog

/-- A positive episode cannot increase its shifted height beyond the sharp
bare exponent log(3)/log(2), including the complete heavy-gap factor. -/
theorem shifted_rpow_le {r a x y : ℕ} (hr : 1 ≤ r) (ha : 2 ≤ a)
    (p : AffineWord (List.replicate (r-1) 1 ++ [a]) x y) :
    (2:ℝ)^(a-1)*y+1 ≤ ((x:ℝ)+1)^(Real.log 3 / Real.log 2) := by
  have h := log_episode_bound hr ha p
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (by positivity) _)).mp
  rwa [Real.log_rpow (by positivity)]

end CollatzConjecture.HeavyEpisode

/-! Joint bounds for successive shifted heavy-edge costs, at an arbitrary
positive real floor. A complete episode gives a saving charged to its
starting height and a cost charged to its destination. -/
namespace CollatzConjecture.TripleCost

noncomputable def p : ℝ := Real.log 3 / Real.log 2
noncomputable def g (x : ℝ) : ℝ := Real.log (x+1) - Real.log x
noncomputable def h (x : ℝ) : ℝ := p * Real.log (x+1) - Real.log ((x+1)^p-1)
noncomputable def F (x : ℝ) : ℝ := g x - h x
noncomputable def cost (a : ℕ) (y : ℝ) : ℝ :=
  Real.log ((y+1) / (y+1/(2:ℝ)^(a-1)))

theorem p_gt_one : 1 < p := by
  apply (one_lt_div (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  exact Real.log_lt_log (by norm_num) (by norm_num)

private theorem pow_gt_one {x : ℝ} (hx : 0 < x) : 1 < (x+1)^p :=
  Real.one_lt_rpow (by linarith) (zero_lt_one.trans p_gt_one)

theorem g_eq_log {x : ℝ} (hx : 0 < x) : g x = Real.log (1+1/x) := by
  unfold g
  rw [←Real.log_div (by linarith : x+1 ≠ 0) hx.ne']
  congr 1
  field_simp

theorem h_eq_log {x : ℝ} (hx : 0 < x) :
    h x = Real.log (1+1/((x+1)^p-1)) := by
  have hp := pow_gt_one hx
  unfold h
  rw [←Real.log_rpow (by linarith : 0 < x+1),
    ←Real.log_div (by positivity : (x+1)^p ≠ 0) (by linarith : (x+1)^p-1 ≠ 0)]
  congr 1
  field_simp
  ring

theorem h_pos {x : ℝ} (hx : 0 < x) : 0 < h x := by
  rw [h_eq_log hx]
  apply Real.log_pos
  have hp := pow_gt_one hx
  exact lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))

theorem g_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : g y ≤ g x := by
  rw [g_eq_log (hx.trans_le hxy),g_eq_log hx]
  have hy := hx.trans_le hxy
  apply Real.log_le_log (by positivity)
  exact add_le_add_right (one_div_le_one_div_of_le hx hxy) _

/-- The actual saving is strictly positive for all real positive floors. -/
theorem F_strictAntiOn : StrictAntiOn F (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt F ((p/((x+1)^p-1)-1/x)/(x+1)) x := by
    have hx1 : 0 < x+1 := by linarith
    have hu : 0 < (x+1)^p-1 := sub_pos.mpr (pow_gt_one hx)
    have ider := hasDerivAt_id x
    have xa : HasDerivAt (fun t : ℝ => t+1) 1 x := ider.add_const 1
    have la := xa.log hx1.ne'
    have lx := ider.log hx.ne'
    have ua := xa.rpow_const (p:=p) (Or.inl hx1.ne')
    have lu := (ua.sub_const 1).log hu.ne'
    have raw := (la.sub lx).sub ((la.const_mul p).sub lu)
    convert raw using 1
    · rfl
    · simp only [id_eq]
      rw [show (x+1)^(p-1) = (x+1)^p/(x+1) by
        rw [Real.rpow_sub hx1, Real.rpow_one]]
      field_simp
      ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0:ℝ))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
  have hu := pow_gt_one hx'
  rw [(hd x hx').deriv]
  apply div_neg_of_neg_of_pos _ (by linarith)
  apply sub_neg.mpr
  apply (div_lt_div_iff₀ (by linarith : 0 < (x+1)^p-1) hx').mpr
  have hb := one_add_mul_self_lt_rpow_one_add (by linarith : -1 ≤ x) hx'.ne' p_gt_one
  rw [add_comm 1 x] at hb
  linarith

private theorem exact_saving (a : ℕ) {y : ℝ} (hy : 0 < y) :
    g y - cost a y = Real.log (1+1/((2:ℝ)^(a-1)*y)) := by
  have hpow : 0 < (2:ℝ)^(a-1) := by positivity
  unfold g cost
  rw [Real.log_div (by positivity) (by positivity)]
  rw [show Real.log (y+1)-Real.log y-(Real.log (y+1)-Real.log (y+1/2^(a-1))) =
      Real.log (y+1/2^(a-1))-Real.log y by ring,
      ←Real.log_div (by positivity) hy.ne']
  congr 1
  field_simp

theorem cost_le_g (a : ℕ) {y : ℝ} (hy : 0 < y) : cost a y ≤ g y := by
  have hs := exact_saving a hy
  have hpos : 0 < (1:ℝ)/((2:ℝ)^(a-1)*y) := by positivity
  have hlog := Real.log_nonneg (show 1 ≤ 1+1/((2:ℝ)^(a-1)*y) by linarith)
  linarith

/-- The episode shifts the saving from the final heavy edge to the
preceding heavy destination using its run-product inequality. -/
theorem episode_cost_le {a : ℕ} {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (he : (2:ℝ)^(a-1)*y+1 ≤ (x+1)^p) : cost a y ≤ g y - h x := by
  have hs := exact_saving a hy
  have hinv := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(a-1)*y)
      (show (2:ℝ)^(a-1)*y ≤ (x+1)^p-1 by linarith)
  have hm := Real.log_le_log (show 0 < 1+1/((x+1)^p-1) by
    have hpow := pow_gt_one hx
    exact add_pos zero_lt_one (one_div_pos.mpr (by linarith)))
      (show 1+1/((x+1)^p-1) ≤ 1+1/((2:ℝ)^(a-1)*y) by linarith)
  rw [←h_eq_log hx, ←hs] at hm
  linarith

theorem triple_cost_bound {a b c : ℕ} {M x y z : ℝ} (hM : 0<M)
    (hx : M≤x) (hy : M≤y) (hz : M≤z)
    (hxy : (2:ℝ)^(b-1)*y+1 ≤ (x+1)^p)
    (hyz : (2:ℝ)^(c-1)*z+1 ≤ (y+1)^p) :
    cost a x + cost b y + cost c z ≤ 3*g M-2*h M := by
  have h1 := cost_le_g a (hM.trans_le hx)
  have h2 := episode_cost_le (hM.trans_le hx) (hM.trans_le hy) hxy
  have h3 := episode_cost_le (hM.trans_le hy) (hM.trans_le hz) hyz
  have fx := F_strictAntiOn.antitoneOn hM (hM.trans_le hx) hx
  have fy := F_strictAntiOn.antitoneOn hM (hM.trans_le hy) hy
  have gz := g_antitone hM hz
  unfold F at fx fy
  linarith

/-- On a cycle each preceding height occurs once as a destination, so
the saving is charged once per heavy edge, including the wrap-around. -/
theorem cyclic_cost_bound {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (a : ι → ℕ) (y : ι → ℝ) {M : ℝ} (hM : 0<M) (hy : ∀ i, M≤y i)
    (he : ∀ i, (2:ℝ)^(a i-1)*y i+1 ≤ (y (σ i)+1)^p) :
    ∑ i, cost (a i) (y i) ≤ (Fintype.card ι : ℝ)*F M := by
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => episode_cost_le (hM.trans_le (hy (σ i))) (hM.trans_le (hy i)) (he i))
  have hperm : (∑ i, h (y (σ i))) = ∑ i, h (y i) := Equiv.sum_comp σ (fun i => h (y i))
  rw [Finset.sum_sub_distrib, hperm, ←Finset.sum_sub_distrib] at hsum
  apply hsum.trans
  have hf := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => F_strictAntiOn.antitoneOn hM (hM.trans_le (hy i)) (hy i))
  simpa only [F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hf

/-- The elementary exact shifted destination cost in the original edge convention. -/
theorem cost_eq_shifted {a : ℕ} (ha : 1 ≤ a) (y : ℝ) :
    cost a y = Real.log ((y+1)/(y+2/(2:ℝ)^a)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  unfold cost
  rw [Nat.succ_sub_one, pow_succ]
  congr 3
  field_simp

theorem h_eq_neg_log {x : ℝ} (hx : 0 < x) :
    h x = -Real.log (1-1/(x+1)^p) := by
  have hb := pow_gt_one hx
  have hb' : 0 < (x+1)^p - 1 := by linarith
  have hb'' : 0 < (x+1)^p := by linarith
  unfold h
  rw [←Real.log_rpow (by linarith : 0 < x+1),
    show 1-1/(x+1)^p = ((x+1)^p-1)/(x+1)^p by field_simp,
    Real.log_div hb'.ne' hb''.ne']
  ring

/-- The floor function in a single logarithm. -/
theorem F_eq_log {x : ℝ} (hx : 0 < x) :
    F x = Real.log ((1+1/x)*(1-1/(x+1)^p)) := by
  have hb := pow_gt_one hx
  have hb' : 1/(x+1)^p < 1 := (div_lt_one (by linarith)).mpr hb
  rw [F, g_eq_log hx, h_eq_neg_log hx, sub_neg_eq_add,
    Real.log_mul (by positivity) (by linarith)]

end CollatzConjecture.TripleCost

namespace CollatzConjecture.HeavyCyclic

open BinaryAlphabet MatchingBlocks

/-- The actual phases with exponent at least two, in their original cyclic order. -/
def heavy (w : List ℕ) : Finset (Fin w.length) :=
  Finset.univ.filter (fun i => 2 ≤ phaseExponent w i)

private def enumerate (w : List ℕ) : Fin (heavy w).card ≃o ↥(heavy w) :=
  (heavy w).orderIsoOfFin rfl

def edge (w : List ℕ) (i : Fin (heavy w).card) : Fin w.length :=
  ((enumerate w) i).val

def endpoint (w : List ℕ) (i : Fin (heavy w).card) : ℕ :=
  phaseHeight w (finRotate w.length (edge w i))

def exponent (w : List ℕ) (i : Fin (heavy w).card) : ℕ :=
  phaseExponent w (edge w i)

theorem exponent_heavy (w : List ℕ) (i : Fin (heavy w).card) : 2 ≤ exponent w i := by
  exact (Finset.mem_filter.mp ((enumerate w) i).property).2

private theorem rot_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val+1)%n := by
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  simp [finRotate_apply, Fin.val_add, Nat.add_mod]

private def lift (n : ℕ) (hn : 0 < n) (t : ℕ) : Fin n := ⟨t%n,Nat.mod_lt _ hn⟩

private theorem lift_succ {n : ℕ} (hn : 0<n) (t : ℕ) :
    lift n hn (t+1) = finRotate n (lift n hn t) := by
  ext
  rw [rot_val]
  exact (Nat.mod_add_mod t n 1).symm

private def finish {n m : ℕ} (e : Fin m → Fin n) (i : Fin m) : ℕ :=
  if i.val+1< m then (e (finRotate m i)).val else n+(e (finRotate m i)).val

private theorem finish_lift {n m : ℕ} (e : Fin m → Fin n) (i : Fin m) (hn : 0<n) :
    lift n hn (finish e i) = e (finRotate m i) := by
  ext
  simp only [lift,finish]
  split <;> simp only [Nat.add_mod_left,Nat.mod_eq_of_lt (e (finRotate m i)).isLt]

private theorem val_lt_finish {n m : ℕ} (e : Fin m ↪o Fin n) (i : Fin m) :
    (e i).val < finish e i := by
  unfold finish
  split
  next hs =>
    apply e.strictMono
    show i.val < (finRotate m i).val
    rw [rot_val,Nat.mod_eq_of_lt hs]; omega
  next => have := (e i).isLt; omega

/-- A position strictly between consecutive marks in the cyclic ordered enumeration
cannot itself be a mark, including in the interval wrapping from last to first. -/
private theorem gap_unmarked {n m : ℕ} (e : Fin m ↪o Fin n) (i k : Fin m) {t : ℕ}
    (hl : (e i).val < t) (hu : t < finish e i) : t % n ≠ (e k).val := by
  intro eq
  have hin := i.isLt
  have hkn := k.isLt
  have hei := (e i).isLt
  have hek := (e k).isLt
  have hez := (e (finRotate m i)).isLt
  unfold finish at hu
  split at hu
  next hs =>
    have htn : t < n := hu.trans hez
    rw [Nat.mod_eq_of_lt htn] at eq
    have hik : i < k := (e.lt_iff_lt).mp (show e i < e k by change (e i).val < (e k).val; omega)
    have hkj : k < finRotate m i := (e.lt_iff_lt).mp
      (show e k < e (finRotate m i) by change (e k).val < (e (finRotate m i)).val; omega)
    change i.val < k.val at hik
    change k.val < (finRotate m i).val at hkj
    rw [rot_val,Nat.mod_eq_of_lt hs] at hkj
    omega
  next hs =>
    have hlast : i.val+1=m := by omega
    have hj0 : (finRotate m i).val = 0 := by rw [rot_val,hlast,Nat.mod_self]
    by_cases ht : t < n
    · rw [Nat.mod_eq_of_lt ht] at eq
      have hik : i < k := (e.lt_iff_lt).mp (show e i < e k by change (e i).val < (e k).val; omega)
      change i.val < k.val at hik
      omega
    · have hsub : t-n<n := by omega
      rw [Nat.mod_eq_sub_mod (by omega : n≤t), Nat.mod_eq_of_lt hsub] at eq
      have hkj : k < finRotate m i := (e.lt_iff_lt).mp
        (show e k < e (finRotate m i) by change (e k).val < (e (finRotate m i)).val; omega)
      change k.val < (finRotate m i).val at hkj
      omega

private def edges (w : List ℕ) : Fin (heavy w).card ↪o Fin w.length :=
  (enumerate w).toOrderEmbedding.trans (OrderEmbedding.subtype _)

/-- Number of odd phases strictly after the indexed heavy source through its
successor heavy source, inclusive. For a single heavy phase this is the whole period. -/
def episodeLength (w : List ℕ) (i : Fin (heavy w).card) : ℕ :=
  finish (edges w) i - (edge w i).val

theorem episodeLength_pos (w : List ℕ) (i : Fin (heavy w).card) :
    0 < episodeLength w i := by
  have h := val_lt_finish (edges w) i
  exact Nat.sub_pos_of_lt h

theorem sum_episodeLength (w : List ℕ) (hne : (heavy w).Nonempty) :
    ∑ i, episodeLength w i = w.length := by
  have hn := Finset.card_pos.mpr hne
  let last : Fin (heavy w).card := ⟨(heavy w).card-1, by omega⟩
  have hs (i : Fin (heavy w).card) : episodeLength w i + (edge w i).val =
      (edge w (finRotate _ i)).val + (if i=last then w.length else 0) := by
    have ht := val_lt_finish (edges w) i
    change (edge w i).val < finish (edges w) i at ht
    rw [episodeLength, Nat.sub_add_cancel ht.le]
    dsimp only [finish]
    have hin := i.isLt
    have hv : last.val = (heavy w).card-1 := rfl
    split
    next h =>
      have hne' : i ≠ last := fun e => by have := congrArg Fin.val e; omega
      simp [hne']; rfl
    next h =>
      have heq : i = last := by apply Fin.ext; omega
      simp [heq,Nat.add_comm]
      rfl
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (heavy w).card)) = Finset.univ)
    (fun i _ => hs i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Equiv.sum_comp (finRotate (heavy w).card) (fun i => (edge w i).val)] at hsum
  omega

/-- Actual consecutive heavy phases delimit a word of ones followed by the
new heavy exponent. The initial and final states are their destinations. -/
theorem consecutive_episode (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (i : Fin (heavy w).card) :
    AffineWord (List.replicate (episodeLength w i-1) 1 ++ [exponent w (finRotate _ i)])
        (endpoint w i) (endpoint w (finRotate _ i)) := by
  let e := edges w
  let b := finish e i
  let a := (e i).val
  have hn : 0 < w.length := by have := (e i).isLt; omega
  let Y (t : ℕ) := phaseHeight w (lift _ hn t)
  let A (t : ℕ) := phaseExponent w (lift _ hn t)
  have step (t : ℕ) : 2^A t * Y (t+1) = 3*Y t+1 := by
    simpa only [A,Y,lift_succ,hi] using phaseHeight_edge w hd (lift _ hn t)
  have hgap (t : ℕ) (hlt : a < t) (htb : t < b) : A t = 1 := by
    have hp := phaseExponent_pos w ha (lift _ hn t)
    change 0 < A t at hp
    by_contra! hf
    have hh : 2≤A t := by omega
    have hm : lift w.length hn t ∈ heavy w := by simpa [A,heavy] using hh
    let k := (enumerate w).symm ⟨_,hm⟩
    have hk : e k = lift w.length hn t := by
      change ((enumerate w) ((enumerate w).symm ⟨_,hm⟩)).val = _
      simp
    exact gap_unmarked e i k hlt htb (congrArg Fin.val hk.symm)
  have hab : a < b := val_lt_finish e i
  have run (k : ℕ) (t : ℕ) (hat : a < t) (htk : t+k=b) :
      AffineWord (List.replicate k 1 ++ [A b]) (Y t) (Y (b+1)) := by
    induction k generalizing t with
    | zero =>
      have ht : t=b := by omega
      subst t
      exact AffineWord.cons (step b) (AffineWord.nil _)
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append]
      apply AffineWord.cons (y:=Y (t+1))
      · simpa only [hgap t hat (by omega)] using step t
      · apply ih <;> omega
  have p := run (b-(a+1)) (a+1) (by omega) (by omega)
  have hA : lift _ hn a=e i := by ext; exact Nat.mod_eq_of_lt (e i).isLt
  have hB : lift _ hn b=e (finRotate _ i) := finish_lift e i hn
  change AffineWord (List.replicate (b-a-1) 1 ++ _) _ _
  rw [show b-a-1=b-(a+1) by omega]
  have ee (j) : e j = edge w j := rfl
  simpa only [A,Y,lift_succ,hA,hB,ee,endpoint,exponent] using p

theorem episode_rpow (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (i : Fin (heavy w).card) :
    (2:ℝ)^(exponent w (finRotate _ i)-1)*(endpoint w (finRotate _ i):ℝ)+1 ≤
      ((endpoint w i:ℝ)+1)^TripleCost.p :=
  HeavyEpisode.shifted_rpow_le (episodeLength_pos w i) (exponent_heavy w _)
    (consecutive_episode w ha hd hi i)

theorem triple_cost_bound (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) {M : ℝ} (hM : 0<M)
    (hf : ∀ i, M ≤ (endpoint w i:ℝ)) (i : Fin (heavy w).card) :
    let j := finRotate _ i
    let k := finRotate _ j
    TripleCost.cost (exponent w i) (endpoint w i) +
      TripleCost.cost (exponent w j) (endpoint w j) +
      TripleCost.cost (exponent w k) (endpoint w k) ≤ 3*TripleCost.g M-2*TripleCost.h M :=
  TripleCost.triple_cost_bound hM (hf _) (hf _) (hf _)
    (episode_rpow w ha hd hi i) (episode_rpow w ha hd hi (finRotate _ i))

theorem sum_cost_bound (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) {M : ℝ} (hM : 0<M)
    (hf : ∀ i, M ≤ (endpoint w i:ℝ)) :
    ∑ i, TripleCost.cost (exponent w i) (endpoint w i) ≤
      ((heavy w).card:ℝ)*TripleCost.F M := by
  have h := TripleCost.cyclic_cost_bound (finRotate (heavy w).card).symm (exponent w)
    (fun i => (endpoint w i:ℝ)) hM hf (fun i => by
      simpa only [Equiv.apply_symm_apply] using
        (episode_rpow w ha hd hi ((finRotate _).symm i)))
  simpa only [Fintype.card_fin] using h

theorem endpoint_odd (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) (i : Fin (heavy w).card) :
    Odd (endpoint w i) :=
  Nat.not_even_iff_odd.mp (PrimitiveCycleReduction.phaseHeight_not_even w ha hd hi _)

theorem card_heavy (w : List ℕ) :
    (heavy w).card = w.countP (fun a => decide (2 ≤ a)) := by
  rw [Finset.card_eq_sum_ones,heavy,Finset.sum_filter]
  simp only [phaseExponent_eq_getElem]
  induction w with
  | nil => simp
  | cons a w ih =>
    let f (i : Fin (w.length+1)) : ℕ := if 2 ≤ (a::w)[i.val] then 1 else 0
    exact (Fin.sum_univ_succ f).trans (by
      simp only [f, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        List.countP_cons, ih]
      by_cases h : 2 ≤ a <;> simp [h,Nat.add_comm])

theorem sum_edges {R : Type*} [AddCommMonoid R] (w : List ℕ) (f : Fin w.length → R) :
    ∑ i, f (edge w i) = ∑ j ∈ heavy w, f j :=
  ((enumerate w).toEquiv.sum_comp (fun j => f j.val)).trans ((heavy w).sum_coe_sort f)

private theorem cost_on_step {a : ℕ} {x y : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (he : (2:ℝ)^a*y=3*x+1) :
    TripleCost.cost a y = (a:ℝ)*Real.log 2 + Real.log (y+1) -
      Real.log (x+1) - Real.log 3 := by
  have hp : (2:ℝ)^a=2^(a-1)*2 := by
    nth_rw 1 [show a = a-1+1 by omega]
    rw [pow_succ]
  have hsmall : 0 < (2:ℝ)^(a-1) := by positivity
  have hden : y+1/(2:ℝ)^(a-1)=3*(x+1)/(2:ℝ)^a := by
    apply (eq_div_iff (by positivity : (2:ℝ)^a ≠ 0)).mpr
    rw [add_mul,mul_comm y,he, hp]
    field_simp
    ring
  unfold TripleCost.cost
  rw [Real.log_div (by positivity) (by positivity),hden,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  ring

/-- The global logarithmic defect is exactly the sum over the actual heavy destinations. -/
theorem defect_eq_sum_cost (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 =
      ∑ i, TripleCost.cost (exponent w i) (endpoint w i) := by
  let Y (i : Fin w.length) : ℝ := phaseHeight w i
  let f (i : Fin w.length) := TripleCost.cost (phaseExponent w i) (Y (finRotate _ i))
  have hp (i) : 0 < Y i := by dsimp only [Y]; exact_mod_cast phaseHeight_pos w hd i
  have he (i : Fin w.length) : (2:ℝ)^(phaseExponent w i)*Y (finRotate _ i) = 3*Y i+1 := by
    have h := phaseHeight_edge w hd i
    rw [hi] at h
    dsimp only [Y]
    exact_mod_cast h
  have hcost (i) := cost_on_step (phaseExponent_pos w ha i) (hp i) (hp (finRotate _ i)) (he i)
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin w.length)) = Finset.univ)
    (fun i _ => hcost i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ←Finset.sum_mul, ←Nat.cast_sum,
    sum_phaseExponent, Equiv.sum_comp (finRotate w.length) (fun i => Real.log (Y i+1)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change _ = ∑ i, f (edge w i)
  rw [sum_edges]
  have hf : ∑ j ∈ heavy w, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hnot
    have hpos := phaseExponent_pos w ha j
    have hne : ¬2 ≤ phaseExponent w j := by simpa [heavy] using hnot
    have hone : phaseExponent w j=1 := by omega
    unfold f TripleCost.cost
    rw [hone]
    simp only [Nat.sub_self, pow_zero, div_one, div_self (by positivity : Y (finRotate _ j)+1 ≠ 0),
      Real.log_one]
  rw [hf]
  simpa [f] using hsum.symm

theorem defect_le_heavy_F (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    {M : ℝ} (hM : 0<M) (hf : ∀ i, M ≤ (endpoint w i:ℝ)) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      (w.countP (fun a => decide (2 ≤ a)) : ℝ) * TripleCost.F M := by
  simpa only [←defect_eq_sum_cost w ha hd hi,card_heavy] using sum_cost_bound w ha hd hi hM hf

end CollatzConjecture.HeavyCyclic
