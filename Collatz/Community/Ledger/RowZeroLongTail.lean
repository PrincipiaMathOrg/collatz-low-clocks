import Mathlib
import Collatz.Community.Ledger.RowZeroBallotTailA
import Collatz.Community.Ledger.RowZeroBallotTailW

/-! # Row-zero A^(17) tail and the long-route bound for L > 3000

`A17 n` is the literal right-hand side of `long_routes` at `n = L-16`: words of length `n`
that pass the strong row-zero prefix barrier `1000·2^i < 1001·3^k` and end with the
terminal multiplier shifted by 17 steps. Its terminal level is `54/5` instead of the
`83/4` of `RowZeroTailA.tailA`; the proof is kelvinleung's `RowZeroBallotTailA` argument
with the lowered level (findings n-d64a038001 §1), reusing its public `prefix_height`,
`gridMass` and `start`, the endpoint kernel `RowZeroBallotEndpoint.endpoint`, and desenyon's
`RowZeroRotationLower.lowerM` and `RowZeroBallotEntropyScale.entropy_scale_lower`.
This is a size bound on the row-zero part of the open StepOn Residual4 domain; it proves
no Step instance.
-/

namespace CollatzConjecture.RowZeroLongTail

open Finset FullHorizonOccupancy RowZeroBallotConvolution

open Classical in
/-- The literal right-hand side of `long_routes` with `n = L-16`. -/
noncomputable def A17 (n : ℕ) : ℕ := ((Ico (2^n) (2^(n+1))).filter (fun x =>
  (∀ i, 0 < i → i ≤ n → 1000*2^i < 1001*3^(shortcutOddCount i x)) ∧
  999*9*196609*2^(n+17) ≤ 1000*3^(shortcutOddCount n x + 17))).card

private theorem sum_eq_card (gate : ℕ → ℕ → Bool) (terminal : ℕ → Prop)
    [DecidablePred terminal] (n : ℕ) :
    (∑ k ∈ range (n + 1), if terminal k then ballotCount gate n k else 0) =
      ((Ico (2^n) (2^(n+1))).filter
        (fun x => prefixPass gate n x = true ∧ terminal (shortcutOddCount n x))).card := by
  classical
  simp_rw [← dyadic_ballot_cell]
  trans ∑ k ∈ range (n+1), ∑ x ∈ Ico (2^n) (2^(n+1)),
    (if prefixPass gate n x = true ∧ shortcutOddCount n x = k ∧ terminal k then 1 else 0 : ℕ)
  · apply sum_congr rfl
    intro k _
    by_cases hk : terminal k <;> simp [hk]
  · rw [sum_comm]
    simp only [card_filter]
    apply sum_congr rfl
    intro x _
    have hx : shortcutOddCount n x ∈ range (n+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le n x))
    by_cases hp : prefixPass gate n x = true
    · rw [sum_eq_single (shortcutOddCount n x)]
      · simp [hp]
      · intro k _ hne
        simp [Ne.symm hne]
      · exact fun h => (h hx).elim
    · simp [hp]

private theorem pass_iff (gate : ℕ → ℕ → Bool) (n x : ℕ) :
    prefixPass gate n x = true ↔
      ∀ i, 0 < i → i ≤ n → gate i (shortcutOddCount i x) = true := by
  constructor
  · induction n with
    | zero => omega
    | succ n ih =>
      simp only [prefixPass, Bool.and_eq_true]
      rintro ⟨prior, last⟩ i ip hi
      by_cases e : i = n+1
      · simpa [e] using last
      · exact ih prior i ip (by omega)
  · exact prefixPass_of_all gate n x

/-- `A17` as a terminal sum of the census ballot counts with the strong gate. -/
theorem A17_eq_sum (n : ℕ) : A17 n = ∑ k ∈ range (n+1),
    if 999*9*196609*2^(n+17) ≤ 1000*3^(k+17) then ballotCount RowZeroBallotCertificate.gA n k
      else 0 := by
  rw [sum_eq_card, A17]
  congr 1
  ext x
  simp [pass_iff, RowZeroBallotCertificate.gA]

end CollatzConjecture.RowZeroLongTail


/-! The lowered terminal level `54/5` and its envelope constant. -/
namespace CollatzConjecture.RowZeroLongTail

open RowZeroBallotTilt RowZeroBallotEndpoint
open Real Finset

set_option maxRecDepth 5000

noncomputable def level : ℝ := 54/5
noncomputable def envelope (j : ℕ) : ℝ :=
  ((level+RowZeroTailA.start+α)+r*j)*α^j

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem height_log (n k : ℕ) :
    height n k * Real.log 2 = (k:ℝ)*Real.log 3 - (n:ℝ)*Real.log 2 := by
  have h : r*Real.log 2=Real.log 3 := by unfold r; field_simp [logTwo_pos.ne']
  unfold height
  rw [sub_mul, mul_right_comm r, h, mul_comm (Real.log 3)]

theorem terminal_height (n k : ℕ) (h : 999*9*196609*2^(n+17) ≤ 1000*3^(k+17)) :
    level ≤ height n k := by
  let Q : ℝ := (999*9*196609*2^17)/(1000*3^17)
  have qp : 0 < Q := by norm_num [Q]
  have cast : (999*9*196609:ℝ)*2^(n+17) ≤ 1000*3^(k+17) := by exact_mod_cast h
  have bound : Q*2^n ≤ (3:ℝ)^k := by
    dsimp [Q]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      (999*9*196609*2^17:ℝ)*2^n = (999*9*196609:ℝ)*2^(n+17) := by ring
      _ ≤ 1000*3^(k+17) := cast
      _ = _ := by ring
  have logs := Real.strictMonoOn_log.monotoneOn (mul_pos qp (pow_pos (by norm_num : (0:ℝ) < 2) n))
    (by positivity : (0:ℝ) < 3^k) bound
  change Real.log (Q*2^n) ≤ Real.log ((3:ℝ)^k) at logs
  rw [Real.log_mul qp.ne' (by positivity),Real.log_pow,Real.log_pow] at logs
  have power : (2:ℝ)^54 ≤ Q^5 := by
    have ex : (2:ℕ)^54 * (1000*3^17)^5 ≤ (999*9*196609*2^17)^5 := by decide +kernel
    dsimp [Q]
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast ex
  have logs' := Real.strictMonoOn_log.monotoneOn
    (by positivity : (0:ℝ) < 2^54) (pow_pos qp _) power
  change Real.log ((2:ℝ)^54) ≤ Real.log (Q^5) at logs'
  rw [Real.log_pow,Real.log_pow] at logs'
  apply (mul_le_mul_iff_of_pos_right logTwo_pos).mp
  rw [height_log]
  unfold level
  change (54:ℝ)*Real.log 2 ≤ (5:ℝ)*Real.log Q at logs'
  linarith only [logs,logs']

theorem starter_exp' : Real.exp (-decay*(54/5)) ≤ (27/1000:ℝ) := by
  have h : -decay*(54/5) ≤ -(91/25) := by linarith [decay_lower]
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_neg]
  apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
  have s := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 91/25) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at s
  norm_num
  linarith only [s]

private theorem αlt : α < 1 := by linarith [α_bounds.2]

theorem grid_term (z : ℝ) (hz : level ≤ z) (j : ℕ) :
    (z+RowZeroTailA.start+α+r*j)*Real.exp (-decay*(z+r*j)) ≤ (27/1000:ℝ)*envelope j := by
  let a := level+RowZeroTailA.start+α+r*j
  let t := z-level
  have t0 : 0 ≤ t := sub_nonneg.mpr hz
  have al : level ≤ a := by
    dsimp [a,RowZeroTailA.start]
    have hr := r_pos
    have hα := α_pos
    have nn : 0 ≤ r*(j:ℝ) := mul_nonneg hr.le (by positivity)
    linarith only [hα,nn]
  have a0 : 0 ≤ a := (by norm_num [level] : (0:ℝ) ≤ level).trans al
  have ad : 1 ≤ a*decay := by
    have h := mul_le_mul al decay_lower (by norm_num : (0:ℝ) ≤ 28/83) a0
    norm_num [level] at h
    linarith only [h]
  have gain := mul_le_mul_of_nonneg_right ad t0
  have exp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (decay*t)) a0
  have poly : a+t ≤ a*Real.exp (decay*t) := by nlinarith only [gain,exp]
  have h := mul_le_mul_of_nonneg_right poly (Real.exp_pos (-decay*z)).le
  have hx : decay*t + -decay*z = -decay*level := by dsimp [t]; ring
  rw [mul_assoc a,←Real.exp_add,hx] at h
  have aeq : a+t=z+RowZeroTailA.start+α+r*j := by dsimp [a,t]; ring
  rw [aeq] at h
  have base : (z+RowZeroTailA.start+α+r*j)*Real.exp (-decay*z) ≤ a*(27/1000:ℝ) :=
    h.trans (mul_le_mul_of_nonneg_left (by simpa only [level] using starter_exp') a0)
  have ed : Real.exp (-decay*(z+r*j))=Real.exp (-decay*z)*α^j := by
    rw [mul_add,Real.exp_add,show -decay*(r*(j:ℝ))=(j:ℝ)*(-decay*r) by ring,
      Real.exp_nat_mul,exp_decayr]
  rw [ed,←mul_assoc]
  have scaled := mul_le_mul_of_nonneg_right base (pow_nonneg α_pos.le j)
  unfold envelope
  convert scaled using 1 <;> dsimp [a] <;> ring

theorem envelope_nonneg (j : ℕ) : 0 ≤ envelope j := by
  have hr := r_pos
  have hα := α_pos
  exact mul_nonneg (by unfold level RowZeroTailA.start; positivity) (pow_nonneg hα.le _)

private theorem envelope_hasSum :
    HasSum envelope ((level+RowZeroTailA.start+α)/(1-α)+r*(α/(1-α)^2)) := by
  have geom := (hasSum_geometric_of_lt_one α_pos.le αlt).mul_left (level+RowZeroTailA.start+α)
  have hn : ‖α‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos α_pos] using αlt
  have linear := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left r
  convert geom.add linear using 1
  · funext j
    unfold envelope
    ring
  · ring

theorem envelope_sum_le (s : Finset ℕ) :
    33*(RowZeroTailA.start+1)*(27/1000:ℝ) * (∑ j ∈ s, envelope j) ≤ 30 := by
  have terms := sum_le_hasSum s (fun j _ => envelope_nonneg j) envelope_hasSum
  have b₁ : (level+RowZeroTailA.start+α)/(1-α) ≤
      (level+RowZeroTailA.start+(117/200:ℝ))/(83/200) := by
    apply div_le_div₀
    · have ha := α_pos
      unfold RowZeroTailA.start level
      positivity
    · linarith [α_bounds.2]
    · norm_num
    · linarith [α_bounds.2]
  have a₁ : α/(1-α)^2 ≤ (117/200:ℝ)/(83/200)^2 := by
    apply div_le_div₀ (by norm_num) (by linarith [α_bounds.2]) (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) (by linarith [α_bounds.2]) 2
  have b₂ : r*(α/(1-α)^2) ≤ (317/200:ℝ)*((117/200)/(83/200)^2) := by
    apply mul_le_mul (by linarith [r_bounds.2]) a₁
    · have ha := α_pos
      positivity
    · norm_num
  have all := (terms.trans (add_le_add b₁ b₂))
  exact (mul_le_mul_of_nonneg_left all (by norm_num [RowZeroTailA.start])).trans
    (by norm_num [level,RowZeroTailA.start])

end CollatzConjecture.RowZeroLongTail


/-! Transfer the `A17` cells into the tilted endpoint grid. -/
namespace CollatzConjecture.RowZeroLongTail

open SparseBallot Finset Real RowZeroBallotTilt RowZeroBallotEndpoint
open scoped BigOperators
open RowZeroBallotConvolution (mass)

set_option maxRecDepth 5000

noncomputable def firstCount (n : ℕ) : ℕ := ⌈((n:ℝ)+level)/r⌉₊

noncomputable def cells (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun k => firstCount n ≤ k)

theorem first_height (n : ℕ) : level ≤ height n (firstCount n) := by
  have e : ((n:ℝ)+level)/r ≤ firstCount n := Nat.le_ceil _
  have e' := (div_le_iff₀ r_pos).mp e
  unfold height
  linarith [mul_comm r (firstCount n:ℝ)]

private theorem firstCount_le (n k : ℕ) (h : level ≤ height n k) :
    firstCount n ≤ k := by
  have line : (n:ℝ)+level ≤ (k:ℝ)*r := by unfold height at h; linarith [mul_comm r (k:ℝ)]
  exact Nat.ceil_le.mpr ((div_le_iff₀ r_pos).mpr line)

noncomputable def allowed (n : ℕ) : Finset (List Bool) := by
  classical
  exact (words n).filter (fun w => tiltWalk.Good RowZeroTailA.start w ∧ firstCount n ≤ w.count true)

private theorem inj_shell {n x y : ℕ} (hx : 2^n ≤ x) (hxx : x < 2^(n+1))
    (hy : 2^n ≤ y) (hyy : y < 2^(n+1)) (eq : shortcutWord n x=shortcutWord n y) :
    x=y := by
  have e := (shortcutWord_eq_iff n x y).mp eq
  change x%2^n=y%2^n at e
  rw [pow_succ,Nat.mul_two] at hxx hyy
  rw [Nat.mod_eq_sub_mod hx,Nat.mod_eq_sub_mod hy,
    Nat.mod_eq_of_lt (by omega : x-2^n < 2^n),
    Nat.mod_eq_of_lt (by omega : y-2^n < 2^n)] at e
  omega

private theorem count_le (n : ℕ) : A17 n ≤ (allowed n).card := by
  classical
  unfold A17
  apply Finset.card_le_card_of_injOn (shortcutWord n)
  · intro x hx
    obtain ⟨_,pref,term⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_words.mpr (shortcutWord_length n x), ?_, ?_⟩
    · apply (tiltWalk.good_iff_take RowZeroTailA.start _).mpr
      intro i hi
      rw [shortcutWord_length] at hi
      rw [shortcutWord_take hi, RowZeroBallotEndpoint.displacement, shortcutWord_length,
        shortcutWord_count]
      by_cases pos : 0 < i
      · exact RowZeroTailA.prefix_height i (shortcutOddCount i x) (pref i pos hi)
      · have zero : i=0 := by omega
        subst i
        norm_num [RowZeroTailA.start,height,shortcutOddCount]
    · rw [shortcutWord_count]
      exact firstCount_le n _ (terminal_height n _ term)
  · intro x hx y hy eq
    have a := mem_Ico.mp (mem_filter.mp hx).1
    have b := mem_Ico.mp (mem_filter.mp hy).1
    exact inj_shell a.1 a.2 b.1 b.2 eq

private theorem weight_growth (s : List Bool) :
    tiltWalk.weight s*ρ^s.length=Real.exp (decay*tiltWalk.displacement s) := by
  have base := SparseBallot.weight_times_growth p p_pos p_lt_one s
  dsimp only at base
  rw [Walk.weight_count,bernoulli_displacement] at base
  rw [Walk.weight_count]
  change p^(s.count true)*(1-p)^(s.length-s.count true)*ρ^s.length = _
  have rate_eq : SparseBallot.rate p=decay*r := by
    unfold SparseBallot.rate decay
    rw [q_eq, Real.log_mul α_pos.ne' p_pos.ne']
    field_simp [r_pos.ne']
    ring
  have disp : r*((s.count true:ℝ)-p*s.length)=tiltWalk.displacement s := by
    rw [RowZeroBallotEndpoint.displacement,height]
    calc
      _ = r*s.count true-(r*p)*s.length := by ring
      _ = _ := by rw [rp,one_mul]
  change p^(s.count true)*(1-p)^(s.length-s.count true)*ρ^s.length =
    Real.exp (SparseBallot.rate p*((s.count true:ℝ)-p*s.length)) at base
  rw [rate_eq,show (decay*r)*((s.count true:ℝ)-p*s.length) =
    decay*(r*((s.count true:ℝ)-p*s.length)) by ring,disp] at base
  exact base

private theorem inverse_weight (s : List Bool) :
    1/ρ^s.length=tiltWalk.weight s*Real.exp (-decay*tiltWalk.displacement s) := by
  have rp := pow_pos RowZeroTailA.rho_pos s.length
  apply (div_eq_iff rp.ne').2
  rw [mul_right_comm,weight_growth,←Real.exp_add]
  ring_nf
  rw [Real.exp_zero]

open Classical in
private theorem weighted_words_eq (n : ℕ) :
    ((allowed n).card:ℝ)/ρ^n =
      ∑ s ∈ words n, if tiltWalk.Good RowZeroTailA.start s ∧ firstCount n ≤ s.count true then
        tiltWalk.weight s*Real.exp (-decay*tiltWalk.displacement s) else 0 := by
  classical
  calc
    _ = ∑ s ∈ allowed n, (1:ℝ)/ρ^n := by
      simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_comm]
    _ = ∑ s ∈ allowed n, tiltWalk.weight s*Real.exp (-decay*tiltWalk.displacement s) := by
      apply Finset.sum_congr rfl
      intro s hs
      have len := mem_words.mp (mem_filter.mp hs).1
      rw [←len]
      exact inverse_weight s
    _ = _ := by rw [allowed,Finset.sum_filter]

theorem mass_le_grid (n : ℕ) :
    mass A17 ρ n ≤ ∑ k ∈ cells n, RowZeroTailA.gridMass n k := by
  classical
  have c : (A17 n:ℝ) ≤ (allowed n).card := by exact_mod_cast count_le n
  apply (div_le_div_of_nonneg_right c (pow_nonneg RowZeroTailA.rho_pos.le _)).trans
  rw [weighted_words_eq]
  unfold RowZeroTailA.gridMass Walk.mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro s hs
  let j := s.count true
  have len := mem_words.mp hs
  have jle : j ≤ n := len ▸ List.count_le_length
  have disp : tiltWalk.displacement s=height n j := by
    rw [RowZeroBallotEndpoint.displacement,len]
  by_cases good : tiltWalk.Good RowZeroTailA.start s
  · by_cases first : firstCount n ≤ j
    · have mem : j ∈ cells n := mem_filter.mpr ⟨mem_range.mpr (by omega),first⟩
      rw [Finset.sum_eq_single j]
      · simp [good,first,disp,j]
      · intro b _ hb
        have neq : s.count true ≠ b := Ne.symm hb
        simp [neq]
      · exact fun absent => (absent mem).elim
    · have notHere : ¬ (tiltWalk.Good RowZeroTailA.start s ∧ firstCount n ≤ s.count true) :=
        fun both => first both.2
      rw [if_neg notHere]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have le : firstCount n ≤ k := (mem_filter.mp hk).2
      have impossible : ¬ (tiltWalk.Good RowZeroTailA.start s ∧ s.count true=k) := by
        intro both
        apply first
        change firstCount n ≤ s.count true
        rwa [both.2]
      rw [if_neg impossible,zero_mul]
  · simp [good]

end CollatzConjecture.RowZeroLongTail


/-! The explicit tail bound `tailA17`. -/
namespace CollatzConjecture.RowZeroLongTail

open SparseBallot Finset Real RowZeroBallotTilt RowZeroBallotEndpoint
open RowZeroBallotConvolution (mass)

set_option maxRecDepth 5000
open scoped BigOperators

private theorem rate_nonneg (n : ℕ) : 0 ≤ RowZeroBallotConvolution.rate n := by
  unfold RowZeroBallotConvolution.rate; positivity

private theorem gridMass_le (n k : ℕ) (hn : 1493 ≤ n) (hk : k ∈ cells n) :
    RowZeroTailA.gridMass n k ≤ RowZeroBallotConvolution.rate n *
      (33*(RowZeroTailA.start+1)*(27/1000:ℝ)) * envelope (k-firstCount n) := by
  have order : firstCount n ≤ k := (mem_filter.mp hk).2
  let j := k-firstCount n
  let z := height n (firstCount n)
  have hz : level ≤ z := first_height n
  have form : height n k=z+r*j := by
    have e : firstCount n+j=k := Nat.add_sub_of_le order
    have e' : (firstCount n:ℝ)+(j:ℝ)=k := by exact_mod_cast e
    dsimp [z,height]
    rw [←e',mul_add]
    ring
  have start_pos : 0 ≤ RowZeroTailA.start := by norm_num [RowZeroTailA.start]
  have cold : 0 ≤ RowZeroTailA.start+height n k := by
    rw [form]
    have j0 : 0 ≤ r*(j:ℝ) := mul_nonneg r_pos.le (by positivity)
    have level_pos : 0 ≤ level := by norm_num [level]
    linarith only [start_pos,hz,j0,level_pos]
  have h := RowZeroBallotEndpoint.endpoint n hn RowZeroTailA.start
    (RowZeroTailA.start+height n k) start_pos cold
  have compares : tiltWalk.mass n (fun s => tiltWalk.Good RowZeroTailA.start s ∧
      s.count true=k) ≤ tiltWalk.mass n (fun s => tiltWalk.Good RowZeroTailA.start s ∧
      RowZeroTailA.start+tiltWalk.displacement s=RowZeroTailA.start+height n k) := by
    apply tiltWalk.mass_mono n
    intro s hs m
    exact ⟨m.1,by rw [RowZeroBallotEndpoint.displacement,mem_words.mp hs,m.2]⟩
  have bound := mul_le_mul_of_nonneg_right (compares.trans h)
    (Real.exp_pos (-decay*height n k)).le
  have cnon : 0 ≤ RowZeroBallotConvolution.rate n*(33*(RowZeroTailA.start+1)) :=
    mul_nonneg (rate_nonneg n) (by norm_num [RowZeroTailA.start])
  calc
    RowZeroTailA.gridMass n k ≤ 33*(RowZeroTailA.start+1)*
        (RowZeroTailA.start+height n k+α)/(n*√(n:ℝ)) *
      Real.exp (-decay*height n k) := bound
    _ = (RowZeroBallotConvolution.rate n*(33*(RowZeroTailA.start+1))) *
        ((z+RowZeroTailA.start+α+r*j)*Real.exp (-decay*(z+r*j))) := by
          rw [form]
          unfold RowZeroBallotConvolution.rate
          ring
    _ ≤ (RowZeroBallotConvolution.rate n*(33*(RowZeroTailA.start+1))) *
        ((27/1000:ℝ)*envelope j) :=
      mul_le_mul_of_nonneg_left (grid_term z hz j) cnon
    _ = _ := by dsimp [j]; ring

/-- `tailA17` at the tilt scale `ρ` of the endpoint kernel. -/
theorem tailA17_tilt (n : ℕ) (hn : 1493 ≤ n) :
    mass A17 ρ n ≤ 30*RowZeroBallotConvolution.rate n := by
  classical
  let s := cells n
  let offsets := s.image (fun k => k-firstCount n)
  let c := 33*(RowZeroTailA.start+1)*(27/1000:ℝ)
  have inj : Set.InjOn (fun k => k-firstCount n) ↑s := by
    intro x hx y hy eq
    have hx' : x ∈ cells n := hx
    have hy' : y ∈ cells n := hy
    have xl := (mem_filter.mp hx').2
    have yl := (mem_filter.mp hy').2
    change x-firstCount n=y-firstCount n at eq
    omega
  calc
    _ ≤ ∑ k ∈ s, RowZeroTailA.gridMass n k := mass_le_grid n
    _ ≤ ∑ k ∈ s, RowZeroBallotConvolution.rate n*c*envelope (k-firstCount n) :=
      Finset.sum_le_sum (fun k hk => gridMass_le n k hn hk)
    _ = RowZeroBallotConvolution.rate n*(c*∑ j ∈ offsets, envelope j) := by
      rw [show (∑ j ∈ offsets, envelope j) = ∑ k ∈ s, envelope (k-firstCount n) by
        exact Finset.sum_image inj]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ RowZeroBallotConvolution.rate n*30 :=
      mul_le_mul_of_nonneg_left (envelope_sum_le offsets) (rate_nonneg n)
    _ = _ := mul_comm _ _

end CollatzConjecture.RowZeroLongTail


/-! `tailA17` at the literal scale and the long-route bound for `L > 3000`. -/
namespace CollatzConjecture.RowZeroLongTail

open Finset FullHorizonOccupancy RowZeroBallotConvolution

/-- A17(n) ≤ 30·ρ^n·n^(-3/2) for n ≥ 1493, at desenyon's literal entropy scale. -/
theorem tailA17 (n : ℕ) (hn : 1493 ≤ n) :
    mass A17 RowZeroRotationLower.ballotRho n ≤ 30 * rate n := by
  rw [← RowZeroBallotTailW.ρ_eq_ballotRho]
  exact tailA17_tilt n hn

private theorem rate_step (m : ℕ) (hm : 2985 ≤ m) :
    rate (m:ℝ) ≤ (101/100) * rate ((m:ℝ)+8) := by
  let x : ℝ := m
  let y : ℝ := m+8
  have hm' : (2985:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hb : y ≤ (1003/1000)*x := by dsimp [x,y]; linarith
  have hb2 : y ≤ (1003/1000)^2*x := by dsimp [x,y]; nlinarith
  have hr : Real.sqrt y ≤ (1003/1000)*Real.sqrt x := calc
    Real.sqrt y ≤ Real.sqrt ((1003/1000)^2*x) := Real.sqrt_le_sqrt hb2
    _ = (1003/1000)*Real.sqrt x := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hxs : 0 ≤ x*Real.sqrt x := by positivity
  have hd : y*Real.sqrt y ≤ (101/100)*(x*Real.sqrt x) := calc
    _ ≤ ((1003/1000)*x)*((1003/1000)*Real.sqrt x) :=
      mul_le_mul hb hr (Real.sqrt_nonneg _) (by positivity)
    _ = (1006009/1000000)*(x*Real.sqrt x) := by ring
    _ ≤ (101/100)*(x*Real.sqrt x) := by nlinarith
  change rate x ≤ _ * rate y
  unfold rate
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (mul_pos hx (Real.sqrt_pos.2 hx)) (mul_pos hy (Real.sqrt_pos.2 hy))).2
  simpa using hd

/-- The long-route half of the row-zero exception bound: with `long_routes` (factor 2)
it gives Long(L) ≤ 0.11·M(L) for every L > 3000. -/
theorem long_tail (L : ℕ) (hL : 3000 < L) : 100 * (2 * A17 (L-16)) ≤ 11 * M L := by
  have hm : 2985 ≤ L-16 := by omega
  have hL8 : L-8 = (L-16)+8 := by omega
  have tail := tailA17 (L-16) (by omega)
  have scale : (1931813/10^6 : ℝ) ≤ RowZeroRotationLower.ballotRho := by
    rw [RowZeroRotationLower.ballotRho_eq]
    exact RowZeroBallotEntropyScale.entropy_scale_lower
  have low := RowZeroRotationLower.lowerM L hL
  rw [hL8] at low
  have step := rate_step (L-16) hm
  generalize hm' : L-16 = m at hm tail step low
  generalize hρ : RowZeroRotationLower.ballotRho = ρ at scale tail low
  have ρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) scale
  have Aeq : (A17 m:ℝ) = mass A17 ρ m * ρ^m := by
    unfold mass
    field_simp
  have r8 : 0 ≤ rate ((m:ℝ)+8) := by unfold rate; positivity
  have p8 : (1931813/10^6:ℝ)^8 ≤ ρ^8 := pow_le_pow_left₀ (by norm_num) scale 8
  have ρm : 0 ≤ ρ^m := by positivity
  have key : ((100*(2*A17 m) : ℕ) : ℝ) ≤ ((11*M L : ℕ) : ℝ) := by
    push_cast
    calc
      (100:ℝ)*(2*A17 m) = 200 * mass A17 ρ m * ρ^m := by rw [Aeq]; ring
      _ ≤ 200 * (30 * rate (m:ℝ)) * ρ^m := by gcongr
      _ ≤ 200 * (30 * ((101/100) * rate ((m:ℝ)+8))) * ρ^m := by gcongr
      _ = 6060 * (rate ((m:ℝ)+8) * ρ^m) := by ring
      _ ≤ (11*(31/10) * (1931813/10^6:ℝ)^8) * (rate ((m:ℝ)+8) * ρ^m) := by
        gcongr
        norm_num
      _ ≤ (11*(31/10) * ρ^8) * (rate ((m:ℝ)+8) * ρ^m) := by gcongr
      _ = 11 * ((31/10)*ρ^(m+8)*rate (((m+8:ℕ)):ℝ)) := by push_cast; ring
      _ ≤ 11 * M L := by gcongr
  exact_mod_cast key

end CollatzConjecture.RowZeroLongTail

#print axioms CollatzConjecture.RowZeroLongTail.A17_eq_sum
#print axioms CollatzConjecture.RowZeroLongTail.tailA17
#print axioms CollatzConjecture.RowZeroLongTail.long_tail
