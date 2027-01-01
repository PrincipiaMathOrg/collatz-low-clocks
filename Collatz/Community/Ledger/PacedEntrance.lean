import Collatz.Community.Ledger.AnyDateVisit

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
# First entries with a smaller cost per target and moments through ten

Uses FirstEntranceSquare and AnyDateVisit. Based on Eric Hou's
equal-date argument (n-470c81cb72), the community trit estimates,
and Anton Shakov's moment question n-4f04f92c49.

* paced_sample. Take 2^(h-1) <= H <= 2^h and 175*n+1 <= h.
  Mark inputs by any predicate preserved under T for inputs >= H.
  Write b for the number of marked integers in [H/2,H).
  For arbitrary N, among positive x <= N with 2x >= H the number
  marked, divided by N, is at most an absolute constant times

      (n+1)^3 2^floor(n/2) b/H + 2^(-5n).

  This includes marking the first landing below H, with or without
  missing trajectories. No time bound or upper bound on N.

* paced_moment. Take any subset S of [N,2N), H <= 2N, with first
  landings strictly below H by shortcut date t. Let w_y count inputs
  in S landing at y. For 0 <= q <= 9, 350*n+1 <= h, i <= n and
  |S| 2^(10*i) <= N,

      (H^q / N^(q+1)) sum_y w_y^(q+1)
        << (i+1)^(3q) 2^(-(10-q)i) + (t+1)^(2q) 2^(-10n).

  In particular i = 0 always works. A bound on the number of rows
  selected can be used without knowing anything about the selection.
  Constants are absolute. The normalization is still N, not |S|.

Proof. To bound marked mass it suffices to do so on octaves
up to 30*2^n extra bits above the threshold, with an additive cost
of order 2^(-5n). This is near_density, the same short-history
average as FirstEntranceSquare with an arbitrary near-sample bound.

On these octaves throw away O(N 2^(-5n)) starts. Use clear_frequency
to pay only O(n) steps at the lowest scale in the correction to
the affine slope. The cost at a fixed date and value falls from
O((t+1)N/H) to O(n N/H). Next impose a two-sided parity count test
at every record. It costs a few powers of 2^n to transfer the tests
to the original rows, paid for by a two-sided exponential moment.
Break the descent into O(n) stages, long enough to make progress,
short enough for the period bound. This confines the admissible
dates per target to a window of width O(n^2 2^floor(n/2)).

Finally apply the resulting estimate to the heaviest columns and
sum geometric layers. The very last layer still has to be paid for
using the unconditional peak, which explains the time term.
This does not assume the paper comparisons or answer the signed
inequality after a low landing.
-/

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

/-!
## A quantitative two-sided shortcut count estimate

Use the same tilt at all dates up to an upper time U squared.
-/

noncomputable def paceTilt (U : ℕ) : ℝ := 1+1/(U:ℝ)

lemma paceTilt_ge (U : ℕ) : 1 ≤ paceTilt U :=
  le_add_of_nonneg_right (by positivity)

lemma paceTilt_pos (U : ℕ) : 0 < paceTilt U := zero_lt_one.trans_le (paceTilt_ge _)

lemma paceTilt_lower (p : 0 < U) : 2 ≤ paceTilt U ^ U := by
  have v := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/U by
    have := (by positivity : 0 ≤ (1:ℝ)/U);linarith) U
  rw [mul_one_div,div_self (by positivity)] at v
  exact le_trans (by norm_num) v

lemma paceTilt_rate (p : 0 < U) :
    1+paceTilt U^2 ≤ 2*paceTilt U*(1+1/(U:ℝ)^2) := by
  unfold paceTilt
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) U]

lemma paceTilt_scale (p : 0 < U) (l : t ≤ U^2) :
    (1+paceTilt U^2)^t ≤ 2^t*paceTilt U^t*4 := by
  have f : (1+1/(U:ℝ)^2)^(U^2) ≤ 4 := by
    have e : (1+1/(U:ℝ)^2)^(U^2) ≤ (Real.exp (1/(U:ℝ)^2))^(U^2) :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm];exact Real.add_one_le_exp _) _
    rw [← Real.exp_nat_mul,Nat.cast_pow,mul_one_div,div_self (by positivity)] at e
    exact e.trans (by linarith [Real.exp_one_lt_d9])
  refine (pow_le_pow_left₀ (by positivity) (paceTilt_rate p) t).trans ?_
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ (by simp) l).trans f)
    (mul_nonneg (by positivity) (pow_nonneg (paceTilt_pos _).le _))

def InPace (e t x : ℕ) := 2*odds t x ≤ t+e ∧ t ≤ 2*odds t x+e

noncomputable def paceMoment (U t x : ℕ) : ℝ :=
  (paceTilt U ^ 2) ^ odds t x + (paceTilt U ^ 2)^t * ((paceTilt U^2)⁻¹)^odds t x

lemma paceMoment_nn (U t x : ℕ) : 0 ≤ paceMoment U t x := by
  unfold paceMoment
  positivity

lemma paceMoment_tail (l : ¬ InPace e t x) (U : ℕ) :
    paceTilt U^(t+e) ≤ paceMoment U t x := by
  unfold InPace at l
  unfold paceMoment
  by_cases a : t+e ≤ 2*odds t x
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ (paceTilt_ge _) a).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by have := paceTilt_pos U;positivity),
    ← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (paceTilt_ge _) (by omega)

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

lemma paceMoment_sum (U t n : ℕ) :
    ∑ x ∈ range (2^t*n), paceMoment U t x = 2*n*(1+paceTilt U^2)^t := by
  have p := paceTilt_pos U
  have z : paceTilt U^2*(1+(paceTilt U^2)⁻¹) = 1+paceTilt U^2 := by
    rw [mul_add,mul_one,mul_inv_cancel₀ (by positivity),add_comm]
  unfold paceMoment
  simp_rw [odds_count]
  rw [sum_add_distrib,← mul_sum,sum_shortcutOddCount_pow_dyadic,
    sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul,nsmul_eq_mul,
    mul_left_comm ((paceTilt U^2)^t),← mul_pow,z]
  ring

theorem pace_tail (u : 0 < U) (l : t ≤ U^2) (z : U*(m+3) ≤ e)
    (v : S ⊆ range (2^t*n)) (f : ∀ x ∈ S, ¬InPace e t x) :
    (S.card:ℝ)*2^m ≤ 2^t*n := by
  have p := paceTilt_pos U
  have a : (S.card:ℝ)*paceTilt U^(t+e) ≤ 2*n*(1+paceTilt U^2)^t := by
    rw [← paceMoment_sum,← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (s:=S) fun x q => paceMoment_tail (f x q) U).trans
      (sum_le_sum_of_subset_of_nonneg v fun _ _ _ => paceMoment_nn ..)
  have b : (2:ℝ)^m*8 ≤ paceTilt U^e := by
    rw [show (8:ℝ)=2^3 by norm_num,← pow_add]
    refine (pow_le_pow_left₀ (by norm_num) (paceTilt_lower u) (m+3)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (paceTilt_ge _) z
  have c := a.trans (mul_le_mul_of_nonneg_left (paceTilt_scale u l) (by positivity))
  rw [pow_add] at c
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < paceTilt U^t*8 by positivity)
  linarith only [c,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (S.card:ℝ)*paceTilt U^t)]

def paceEnd (n : ℕ) := 400000*2^n

def paceRoot (n : ℕ) := 2048*2^(n/2)

def paceDev (n : ℕ) := paceRoot n * (16*n+3)

lemma pace_square (n : ℕ) : paceEnd n ≤ paceRoot n^2 := by
  have z : 2^n ≤ 2^(1+2*(n/2)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add,pow_one,mul_comm 2 (n/2),pow_mul] at z
  unfold paceEnd paceRoot
  rw [mul_pow]
  omega

lemma pace_half (n : ℕ) :
    paceRoot n ≤ 2048*2^n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

noncomputable def paceSites (n k t : ℕ) :=
  (Ico (2^k) (2^(k+1))).filter fun y => t ≤ k ∧ ¬InPace (paceDev n) t y

lemma pace_sites_cost (l : t ≤ paceEnd n) (k : ℕ) :
    targetFee (paceSites n k t)*2^(16*n) ≤ 2 := by
  by_cases e : t ≤ k
  · have a : 2^t*2^(k+1-t) = 2^(k+1) := by
      rw [← pow_add,show t+(k+1-t) = k+1 by omega]
    have v : paceSites n k t ⊆ range (2^t*2^(k+1-t)) := by
      rw [a]
      exact fun _ q => mem_range.mpr (mem_Ico.mp (mem_filter.mp q).1).2
    have d := pace_tail (show 0 < paceRoot n by unfold paceRoot;positivity)
      (l.trans (pace_square n)) (show paceRoot n*(16*n+3) ≤ paceDev n from le_rfl)
      v (fun _ q => (mem_filter.mp q).2.2)
    have r : targetFee (paceSites n k t) ≤ ∑ _y ∈ paceSites n k t, 1/(2:ℝ)^k :=
      sum_le_sum fun y p => one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_Ico.mp (mem_filter.mp p).1).1)
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at r
    refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact d.trans_eq (by push_cast;rw [← pow_add,show t+(k+1-t)=k+1 by omega,pow_succ'])
  have z : paceSites n k t = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ q => e (mem_filter.mp q).2.1
  simp [z,targetFee]

noncomputable def paceDiscard (N n k t : ℕ) :=
  (Ico N (2*N)).filter fun x =>
    ∃ i ≤ paceEnd n, ∃ y ∈ paceSites n k t, RecordAt i x y

lemma pace_end_le (n : ℕ) : paceEnd n+1 ≤ 400001*2^n := by
  unfold paceEnd
  have : 0 < (2:ℕ)^n := by positivity
  omega

lemma pace_discard_cost (l : t ≤ paceEnd n) (k N : ℕ) :
    ((paceDiscard N n k t).card:ℝ)*2^(14*n) ≤ 12*400001^2*N := by
  have v := records_charge (S:=paceDiscard N n k t) (N:=N) (filter_subset ..)
    (B:=paceSites n k t) (fun _ q => lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^k)
      (mem_Ico.mp (mem_filter.mp q).1).1) (D:=paceEnd n) (fun _ q => (mem_filter.mp q).2)
  have f : (paceEnd n:ℝ)+1 ≤ 400001*2^n := by exact_mod_cast pace_end_le n
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(2*n) by positivity)
  rw [mul_assoc,← pow_add,show 14*n+2*n=16*n by omega]
  refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
  rw [mul_assoc _ (targetFee _)]
  refine (mul_le_mul ?_ (pace_sites_cost l k) (mul_nonneg (targetFee_nn _)
    (by positivity)) (by positivity : 0 ≤ 6*(400001*2^n:ℝ)^2*N)).trans_eq ?_
  · gcongr
  rw [mul_comm 2 n,pow_mul]
  ring

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

/-- Test fresh bits only at records, with a single exceptional set. -/
def OnPace (d n x : ℕ) :=
  ∀ i ≤ paceEnd n, ∀ y, RecordAt i x y → 2^d ≤ y →
    ∀ t ≤ paceEnd n, 2^t ≤ y → InPace (paceDev n) t y

noncomputable def offPace (N d n : ℕ) :=
  (Ico N (2*N)).filter fun x => ¬OnPace d n x

lemma off_cover (v : 2*N ≤ 2^L) (d n : ℕ) :
    offPace N d n ⊆ (Ico d L).biUnion fun k =>
      (range (paceEnd n+1)).biUnion fun t => paceDiscard N n k t := by
  intro x r
  obtain ⟨l,g⟩ := mem_filter.mp r
  change ¬OnPace d n x at g
  unfold OnPace at g
  push Not at g
  obtain ⟨i,u,y,f,w,t,p,a,b⟩ := g
  have z : 0 < y := lt_of_lt_of_le (by positivity) w
  have h := Nat.log_lt_of_lt_pow z.ne' (f.start.trans_lt ((mem_Ico.mp l).2.trans_le v))
  refine mem_biUnion.mpr ⟨Nat.log 2 y,mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) w,h⟩,
    mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),mem_filter.mpr ⟨l,i,u,y,?_,f⟩⟩⟩
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self _ z.ne',
    Nat.lt_pow_succ_log_self (by decide) _⟩,Nat.le_log_of_pow_le (by decide) a,b⟩

lemma off_cost {d : ℕ} (v : 2*N ≤ 2^L) (q : L ≤ d+32*2^n) :
    ((offPace N d n).card:ℝ)*2^(5*n) ≤ 32*12*400001^3*N := by
  have f : (offPace N d n).card ≤
      ∑ k ∈ Ico d L, ∑ t ∈ range (paceEnd n+1), (paceDiscard N n k t).card :=
    (card_le_card (off_cover v d n)).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ => card_biUnion_le))
  have g : ((offPace N d n).card:ℝ)*2^(14*n) ≤
      ∑ _k ∈ Ico d L, ∑ _t ∈ range (paceEnd n+1), 12*400001^2*(N:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr f) (by positivity)) ?_
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [Nat.cast_sum,sum_mul]
    exact sum_le_sum fun t l => pace_discard_cost (Nat.le_of_lt_succ (mem_range.mp l)) k N
  rw [sum_const,sum_const,card_range,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul] at g
  have a : (↑(L-d):ℝ) ≤ 32*2^n := by exact_mod_cast (show L-d ≤ 32*2^n by omega)
  have b : (↑(paceEnd n+1):ℝ) ≤ 400001*2^n := by exact_mod_cast pace_end_le n
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(2*n) by positivity)
  rw [mul_assoc,← pow_add]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (show 5*n+2*n ≤ 14*n by omega)) (by positivity)) (g.trans ?_)
  rw [mul_comm 2 n,pow_mul]
  refine le_trans (b:=(32*(2:ℝ)^n)*(400001*2^n*(12*400001^2*N))) ?_ (le_of_eq (by ring))
  gcongr

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

/-!
## A smaller path loss at the final landing

Only the short last segment needs to be charged at the bottom scale.
-/

lemma pace_stop (q : 2^k ≤ H) (p : 1 ≤ n) (b : 175*n ≤ k)
    (g : ClearPath k n x) (v : DropsBelow H t x y)
    (w : T^[s] x < 2^L) (a : s ≤ t) :
    t ≤ s + 151*(L-k)+175*n := by
  obtain ⟨i,u,e⟩ := g.any_date p b le_rfl (fun i r => q.trans
    (v.2.2 i (r.trans_le a))) w
  rw [← Function.iterate_add_apply] at e
  have f : t ≤ i+s := le_of_not_gt fun h => e.not_ge (q.trans (v.2.2 _ h))
  have := bandExtra_le k L
  unfold bandBits at u
  omega

lemma pace_loss (q : 2^k ≤ H) (l : H ≤ 2^(k+1)) (p : 1 ≤ n) (b : 175*n ≤ k)
    (g : ClearPath k n x) (v : DropsBelow H t x y) (a : t ≤ 400000*2^n) :
    (1-pathWeight x t)*(y:ℝ) ≤ 400477*n := by
  have d : y*2^n < 2^(k+1+n) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (v.2.1.trans_le l) (by positivity)
  have e : T^[t] x < 2^(k+1+n) := by
    rw [v.1]
    exact (v.2.1.trans_le l).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,w,z,r⟩ := drops_by e
  have f : (1-pathWeight x i)*(y:ℝ) ≤ 400000 := by
    have m := path_loss (t:=i) (x:=x) (y:=y*2^n) (fun u c => d.trans_le (r.2.2 _ c))
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc] at m
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^n by positivity)
    exact m.trans (by exact_mod_cast w.trans a)
  have h : T^[i] x < 2^(k+1+n) := r.1 ▸ r.2.1
  have u := pace_stop q p b g v h w
  have j : ((t-i:ℕ):ℝ) ≤ 477*n := by exact_mod_cast (show t-i ≤ 477*n by omega)
  have m := path_loss (t:=t-i) (x:=T^[i] x) (y:=y) (fun s a => by
    rw [← Function.iterate_add_apply]
    exact v.record.2 _ (by omega))
  have d := sub_nonneg.mpr (path_range x i).2
  have c := sub_nonneg.mpr (path_range (T^[i] x) (t-i)).2
  have h : (1:ℝ) ≤ n := by exact_mod_cast p
  have z : pathWeight x t = pathWeight x i * pathWeight (T^[i] x) (t-i) := by
    simpa only [Nat.add_sub_of_le w] using path_later x i (t-i)
  rw [z]
  linarith only [f,h,m.trans j,mul_nonneg (mul_nonneg d c) (Nat.cast_nonneg (α:=ℝ) y)]

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

lemma pace_floor (u : 2^k ≤ H) (p : 1 ≤ n) (b : 175*n ≤ k)
    (l : t ≤ 400000*2^n) (w : H ≤ 2*y) : 3*t < y := by
  have g : 2^22*2^n ≤ 2^k := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have f : 0 < (2:ℕ)^n := by positivity
  omega

lemma pace_width (q : 2^k ≤ H) (l : H ≤ 2^(k+1)) (p : 1 ≤ n) (b : 175*n ≤ k)
    (g : ClearPath k n x) (v : DropsBelow H t x y) (a : t ≤ 400000*2^n)
    (w : RecordAt t z y) (o : H ≤ 2*y) (u : x ≤ 2*z) (r : z ≤ 2*x) :
    (y:ℝ)*z ≤ y*(x:ℝ) + 400477*n*z := by
  have f := pace_floor q p b a o
  have i := le_antisymm (v.record.odd_le w u f) (w.odd_le v.record r f)
  have e : pathWeight x t*(z:ℝ) = pathWeight z t*(x:ℝ) := by
    apply mul_right_cancel₀ (show (2:ℝ)^t*y ≠ 0 from
      (mul_pos (by positivity) (by exact_mod_cast (show 0<y by omega))).ne')
    rw [mul_right_comm,← v.record.scale,mul_right_comm (pathWeight z t),← w.scale,i]
    ring
  have m := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) x) (path_range z t).2
  rw [← e] at m
  linarith only [mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) y),
    mul_le_mul_of_nonneg_right (pace_loss q l p b g v a) (Nat.cast_nonneg (α:=ℝ) z)]

lemma pace_count (q : 2^k ≤ H) (l : H ≤ 2^(k+1)) (p : 1 ≤ n) (b : 175*n ≤ k)
    (v : S ⊆ Ico N (2*N)) (o : H ≤ 2*y) (a : t ≤ 400000*2^n)
    (e : ∀ x ∈ S, ClearPath k n x ∧ DropsBelow H t x y) :
    (S.card:ℝ)*H ≤ 1601912*n*N := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_mul];positivity
  let z := S.min' h
  let u := S.max' h
  have r : z ∈ S := min'_mem S h
  have f : u ∈ S := max'_mem S h
  have i := mem_Ico.mp (v r)
  have j := mem_Ico.mp (v f)
  have d : z ≤ u := min'_le S u f
  have w := pace_width q l p b (e z r).1 (e z r).2 a (e u f).2.record o (by omega) (by omega)
  have s : S ⊆ Icc z u := fun x g => mem_Icc.mpr ⟨min'_le S x g,le_max' S x g⟩
  have c := card_le_card s
  rw [Nat.card_Icc] at c
  have h : (S.card:ℝ)+z ≤ u+1 := by exact_mod_cast (show S.card+z ≤ u+1 by omega)
  have m : (u:ℝ) ≤ 2*N := by exact_mod_cast j.2.le
  have yb : (y:ℝ) ≤ 2*N := (Nat.cast_le.mpr (e u f).2.record.start).trans m
  have yq : (H:ℝ) ≤ 2*y := by exact_mod_cast o
  have np : (1:ℝ) ≤ n := by exact_mod_cast p
  linarith only [w,yb,mul_le_mul_of_nonneg_left yq (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) y),
    mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right np (Nat.cast_nonneg (α:=ℝ) N)]

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

lemma pace_numbers (v : (2:ℝ)^t*3^i ≤ 3*2^s*3^j) (l : 2*j ≤ t+e) (g : s ≤ 2*i+e) :
    t ≤ s+10*(e+1) := by
  by_contra! h
  have d := pow_le_pow_left₀ (by positivity) v 6
  rw [mul_pow,mul_pow,mul_pow,← pow_mul (3:ℝ) i,← pow_mul (3:ℝ) j,
      ← pow_mul (2:ℝ) t,← pow_mul (2:ℝ) s] at d
  have a : (2:ℝ)^(t*6) ≤ (2:ℝ)^(s*6)*3^(3*(t-s+2*e+2)) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 3^(i*6) by positivity)
    refine le_trans d ?_
    rw [mul_comm ((3:ℝ)^6),mul_assoc,← pow_add,mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have f : (3:ℝ)^(3*(t-s+2*e+2)) ≤ 2^(5*(t-s+2*e+2)) := by
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have p := a.trans (mul_le_mul_of_nonneg_left f (by positivity))
  rw [← pow_add,pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)] at p
  omega

lemma pace_slope (f : RecordAt t x y) (g : RecordAt s z y) (l : 3*t < y)
    (u : x ≤ 2*z) :
    (2:ℝ)^t*3^odds s z ≤ 3*2^s*3^odds t x := by
  have p : (0:ℝ) < y := by exact_mod_cast (show 0<y by omega)
  have w : (0:ℝ) < z := by exact_mod_cast (show 0<z from lt_of_lt_of_le (by omega) g.start)
  apply le_of_mul_le_mul_right _ w
  have b : (x:ℝ) ≤ 2*z := by exact_mod_cast u
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (3:ℝ)^odds t x)
  rw [f.scale] at c
  have d := mul_le_mul_of_nonneg_right (path_range z s).2 (by positivity : 0 ≤ (2:ℝ)^s*y)
  rw [← g.scale] at d
  linarith only [mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (2:ℝ)^s),
    mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (2:ℝ)^t),
    mul_le_mul_of_nonneg_right (f.large l).le (by positivity : 0 ≤ (2:ℝ)^s*2^t*y)]

lemma pace_dates (f : RecordAt t x y) (g : RecordAt s z y) (l : 3*t < y)
    (u : x ≤ 2*z) (p : InPace e t x) (q : InPace e s z) :
    t ≤ s+10*(e+1) :=
  pace_numbers (pace_slope f g l u) p.1 q.2

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

structure PaceReady (k n x : ℕ) : Prop where
  positive : 1 ≤ n
  base : 175*n ≤ k
  bound : x < 2^(k+32*2^n)
  clear : ClearPath k n x
  step : OnPace k n x

lemma PaceReady.by_end (a : PaceReady k n x) (q : 2^k ≤ H)
    (v : DropsBelow H t x y) : t ≤ paceEnd n := by
  have p := pace_stop q a.positive a.base a.clear v (s:=0) a.bound (Nat.zero_le _)
  have f : n < 2^n := Nat.lt_two_pow_self
  unfold paceEnd
  omega

lemma InPace.join (p : InPace e s x) (a : T^[s] x = y) (q : InPace w t y) :
    InPace (e+w) (t+s) x := by
  have f : odds (t+s) x = odds s x + odds t y := by
    rw [add_comm t,odds_count,shortcutOddCount_iterate_add,odds_count,odds_count,← a]
    rfl
  unfold InPace at *
  omega

lemma InPace.trivial (k x : ℕ) : InPace k k x := by
  have := odds_le k x
  unfold InPace
  omega

def PacedTo (x L e : ℕ) :=
  ∃ t y, DropsBelow (2^L) t x y ∧ InPace e t x

lemma PacedTo.more (v : PacedTo x L e) (l : e ≤ w) : PacedTo x L w := by
  obtain ⟨t,y,a,u⟩ := v
  refine ⟨t,y,a,?_⟩
  unfold InPace at *
  omega

lemma PacedTo.step (a : PaceReady k n x) (u : k ≤ R) (h : R ≤ L)
    (g : 150*(L-R)+bandBits k n L ≤ R) (v : PacedTo x L e) :
    PacedTo x R (e+paceDev n) := by
  obtain ⟨s,y,f,p⟩ := v
  have q := Nat.pow_le_pow_right (by decide : 0 < 2) u
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rcases lt_or_ge y (2^R) with r|r
  · have z : PacedTo x R e := ⟨s,y,⟨f.1,r,fun i w => l.trans (f.2.2 i w)⟩,p⟩
    exact z.more (by omega)
  obtain ⟨j,o,b⟩ := a.clear.cross a.positive a.base u f
  obtain ⟨t,d,z,c⟩ := drops_by b
  have m := passage_chain f c l
  have w := a.by_end q m
  have e := a.step s (by omega) y f.record (q.trans r) t (by omega)
    ((Nat.pow_le_pow_right (by decide) (d.trans (o.trans g))).trans r)
  exact ⟨_,_,m,p.join f.1 e⟩

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

lemma pace_bits (l : L ≤ k+2400*2^u) :
    bandBits k n L ≤ 175*n+700*2^u := by
  have g : bandExtra k L ≤ u+4 := by
    have q : 1+(L-k)/175 < 2^(u+4) := by
      have : 0 < (2:ℕ)^u := by positivity
      rw [pow_add]
      omega
    exact (Nat.log_lt_of_lt_pow (by omega) q).le
  have z : u < 2^u := Nat.lt_two_pow_self
  unfold bandBits
  omega

lemma pace_short (p : 175*n ≤ k) (v : 1200 ≤ r) (w : r < 2400) (u : ℕ) :
    150*((k+(r+1)*2^u)-(k+r*2^u))+bandBits k n (k+(r+1)*2^u) ≤ k+r*2^u := by
  have e := Nat.mul_le_mul_right (2^u) v
  have d := Nat.mul_le_mul_right (2^u) w
  have g := pace_bits (n:=n) (k:=k) (u:=u)
    (show k+(r+1)*2^u ≤ k+2400*2^u from Nat.add_le_add_left d _)
  rw [add_mul r,one_mul] at g ⊢
  omega

lemma pace_steps (a : PaceReady k n x) (u : ℕ) (l : i ≤ 1200)
    (v : PacedTo x (k+2400*2^u) e) :
    PacedTo x (k+(2400-i)*2^u) (e+i*paceDev n) := by
  induction i with
  | zero => simpa only [Nat.sub_zero,zero_mul,add_zero] using v
  | succ i ih =>
    let r := 2400-(i+1)
    have h : 2400-i = r+1 := by unfold r;omega
    have f := ih (by omega)
    rw [h] at f
    have q := f.step a (show k ≤ k+r*2^u by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ r)) _)
      (pace_short a.base (by unfold r;omega) (by unfold r;omega) u)
    rw [Nat.succ_mul,← add_assoc]
    exact q

lemma pace_half_steps (a : PaceReady k n x) (u : ℕ)
    (v : PacedTo x (k+1200*2^(u+1)) e) :
    PacedTo x (k+1200*2^u) (e+1200*paceDev n) := by
  rw [pow_succ',← mul_assoc,show (1200:ℕ)*2=2400 by decide] at v
  exact pace_steps a u le_rfl v

lemma pace_all_steps (a : PaceReady k n x) (u : ℕ)
    (v : PacedTo x (k+1200*2^u) e) :
    PacedTo x (k+1200) (e+u*(1200*paceDev n)) := by
  induction u generalizing e with
  | zero => simpa using v
  | succ u ih =>
    rw [Nat.succ_mul,add_comm (u*_ ),← add_assoc]
    exact ih (pace_half_steps a u v)

lemma pace_bottom (a : PaceReady k n x) :
    PacedTo x (k+1200) (n*(1200*paceDev n)) := by
  have p : x < 2^(k+1200*2^n) :=
    a.bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have v : PacedTo x (k+1200*2^n) 0 :=
    ⟨0,x,⟨rfl,p,fun _ l => by omega⟩,InPace.trivial ..⟩
  simpa only [zero_add] using pace_all_steps a n v

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

def paceRadius (n : ℕ) := n*(1200*paceDev n)+200000*n

lemma paceRadius_bound (n : ℕ) :
    paceRadius n + 1 ≤ 50000000*(n+1)^2*2^(n/2) := by
  unfold paceRadius paceDev paceRoot
  have v : 1 ≤ (2:ℕ)^(n/2) := Nat.succ_le_of_lt (by positivity)
  have q : n ≤ n*2^(n/2) := Nat.le_mul_of_pos_right _ v
  nlinarith only [v,q,Nat.zero_le (n^2*2^(n/2))]

theorem near_arrival (a : PaceReady k n x) (q : 2^k ≤ H) (l : H ≤ 2^(k+1)) :
    ∃ t ≤ paceEnd n, ∃ y, DropsBelow H t x y ∧ InPace (paceRadius n) t x := by
  obtain ⟨s,w,f,g⟩ := pace_bottom a
  obtain ⟨i,p,e⟩ := a.clear.cross a.positive a.base le_rfl f
  obtain ⟨t,u,y,v⟩ := drops_by (e.trans_le q)
  have m := passage_chain f v (l.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨t+s,a.by_end q m,y,m,?_⟩
  have r := g.join f.1 (InPace.trivial t w)
  have b := bandExtra_le k (k+1200)
  have := a.positive
  unfold bandBits at p
  unfold paceRadius InPace at *
  omega

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

/-- Good starts, grouped by the first value below H and its visit date. -/
noncomputable def paceSheet (k n H N t y : ℕ) :=
  (Ico N (2*N)).filter fun x =>
    ClearPath k n x ∧ DropsBelow H t x y ∧ t ≤ paceEnd n ∧ InPace (paceRadius n) t x

noncomputable def paceColumn (k n H N y : ℕ) :=
  (range (paceEnd n+1)).biUnion fun t => paceSheet k n H N t y

lemma paceSheet_cost (q : 2^k ≤ H) (l : H ≤ 2^(k+1)) (p : 1 ≤ n) (b : 175*n ≤ k)
    (o : H ≤ 2*y) (N t : ℕ) :
    ((paceSheet k n H N t y).card:ℝ)*H ≤ 1601912*n*N := by
  by_cases a : t ≤ paceEnd n
  · exact pace_count q l p b (filter_subset ..) o a fun _ r =>
      ⟨(mem_filter.mp r).2.1,(mem_filter.mp r).2.2.1⟩
  have v : paceSheet k n H N t y = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ w => a (mem_filter.mp w).2.2.2.1
  rw [v,card_empty,Nat.cast_zero,zero_mul]
  positivity

lemma paceSheet_spread (q : 2^k ≤ H) (p : 1 ≤ n) (b : 175*n ≤ k)
    (o : H ≤ 2*y) (u : x ∈ paceSheet k n H N t y) (a : z ∈ paceSheet k n H N s y) :
    t ≤ s+10*(paceRadius n+1) := by
  obtain ⟨e,_,v,w,r⟩ := mem_filter.mp u
  obtain ⟨f,_,j,_,d⟩ := mem_filter.mp a
  obtain ⟨_,l⟩ := mem_Ico.mp e
  have := (mem_Ico.mp f).1
  exact pace_dates v.record j.record (pace_floor q p b w o) (by omega) r d

lemma paceColumn_window (q : 2^k ≤ H) (p : 1 ≤ n) (b : 175*n ≤ k)
    (o : H ≤ 2*y) (N : ℕ) :
    ∃ a : ℕ, paceColumn k n H N y ⊆
      (Icc a (a+10*(paceRadius n+1))).biUnion fun t => paceSheet k n H N t y := by
  by_cases e : ∃ t, ∃ z, z ∈ paceSheet k n H N t y
  · obtain ⟨z,a⟩ := Nat.find_spec e
    refine ⟨Nat.find e,fun x u => ?_⟩
    obtain ⟨t,_,g⟩ := mem_biUnion.mp u
    exact mem_biUnion.mpr ⟨t,mem_Icc.mpr
      ⟨Nat.find_min' e ⟨x,g⟩,paceSheet_spread q p b o g a⟩,g⟩
  refine ⟨0,fun x u => ?_⟩
  obtain ⟨t,_,g⟩ := mem_biUnion.mp u
  exact (e ⟨t,x,g⟩).elim

noncomputable def paceRate (n : ℕ) : ℝ := ((n:ℝ)+1)^3*2^(n/2)

lemma paceRate_pos (n : ℕ) : 0 < paceRate n := by unfold paceRate;positivity

theorem paceColumn_cost (q : 2^k ≤ H) (l : H ≤ 2^(k+1)) (p : 1 ≤ n) (b : 175*n ≤ k)
    (o : H ≤ 2*y) (N : ℕ) :
    ((paceColumn k n H N y).card:ℝ)*H ≤ 10^15*paceRate n*N := by
  obtain ⟨a,u⟩ := paceColumn_window q p b o N
  let I := Icc a (a+10*(paceRadius n+1))
  have g : (↑I.card:ℝ) ≤ 550000000*((n:ℝ)+1)^2*2^(n/2) := by
    exact_mod_cast (show I.card ≤ 550000000*(n+1)^2*2^(n/2) by
      unfold I
      rw [Nat.card_Icc]
      have := paceRadius_bound n
      simp only [mul_assoc] at this ⊢
      omega)
  have f : ((paceColumn k n H N y).card:ℝ)*H ≤ ∑ _t ∈ I, 1601912*(n:ℝ)*N := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card u).trans card_biUnion_le)) (by positivity)) ?_
    rw [Nat.cast_sum,sum_mul]
    exact sum_le_sum fun t _ => paceSheet_cost q l p b o N t
  rw [sum_const,nsmul_eq_mul] at f
  refine f.trans ((mul_le_mul_of_nonneg_right g (by positivity)).trans ?_)
  unfold paceRate
  have r : 550000000*1601912*(n:ℝ) ≤ 10^15*(n+1:ℝ) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  linarith only [mul_le_mul_of_nonneg_right r
    (show (0:ℝ) ≤ ((n:ℝ)+1)^2*2^(n/2)*N by positivity)]

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

/-!
## Reuse the averaged first-entrance proof with an arbitrary near-sample bound
-/

def NearSample (h m : ℕ) (P : ℕ → Prop) (B : ℝ) :=
  0 ≤ B ∧ ∀ j, h ≤ j → j+1 ≤ h+15*m →
    ((upperMarks (2^j) P).card:ℝ) ≤ (2:ℝ)^j*B

theorem near_initial (r : NearSample h m P B)
    (l : h ≤ j) (g : j ≤ h+15*m) :
    ((localRows h j P).card:ℝ) ≤ (2:ℝ)^j*B := by
  induction j,l using Nat.le_induction with
  | base =>
    simpa [localRows] using mul_nonneg (by positivity : 0 ≤ (2:ℝ)^h) r.1
  | succ j l ih =>
    have t : localRows h (j+1) P ⊆ localRows h j P ∪ upperMarks (2^j) P := by
      intro x f
      obtain ⟨e,w⟩ := mem_filter.mp f
      obtain ⟨i,u⟩ := mem_Ico.mp e
      rw [pow_succ'] at u
      rcases lt_or_ge x (2^j) with k|k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨i,k⟩,w⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨k,u⟩,w⟩)
    have z := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card t).trans (card_union_le ..))
    rw [Nat.cast_add] at z
    refine z.trans ((add_le_add (ih (by omega)) (r.2 j l g)).trans_eq ?_)
    rw [pow_succ']
    ring

lemma near_local (r : NearSample h m P B) (p : 1 ≤ m) (q : j ≤ m) :
    ((upperMarks (bandHeight h m j) P).card:ℝ) ≤
      4*bandHeight h m j*B := by
  let W := bandHeight h m j
  let k := Nat.log 2 (2*W)
  have f : 0 < W := by unfold W bandHeight;positivity
  have e : 2^h ≤ W := (band_between h q).1
  have g : h ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have u : 2^k ≤ 2*W := Nat.pow_log_le_self _ (by omega)
  have b : k ≤ h+10*m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (u.trans ((Nat.mul_le_mul_left 2 (band_between h q).2).trans (local_width _ p)))
  have t : 2*W < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have s : upperMarks W P ⊆ localRows h (k+1) P := by
    intro x v
    obtain ⟨l,d⟩ := mem_filter.mp v
    obtain ⟨w,o⟩ := mem_Ico.mp l
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨e.trans w,o.trans t⟩,d⟩
  have z : (2:ℝ)^(k+1) ≤ 4*W := by
    exact_mod_cast (show 2^(k+1) ≤ 4*W by rw [pow_succ];omega)
  exact ((Nat.cast_le.mpr (card_le_card s)).trans (near_initial r (by omega)
    (by omega))).trans (mul_le_mul_of_nonneg_right z r.1)

theorem near_time (a : ScaledRule h H P) (r : NearSample h m P B) (p : 1 ≤ m)
    (l : t ≤ 7*m) (M : ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, ∑ y ∈ upperMarks (bandHeight h m j) P,
      traceRow M t j y/(bandHeight h m j:ℝ) ≤ 4*B := by
  let A := localRows h (h+7*m+t+1) P
  have v (j) : (∑ y ∈ upperMarks (bandHeight h m j) P,
        traceRow M t j y/(bandHeight h m j:ℝ)) =
      ∑ x ∈ active M, bandStep h m t x P j := by
    simp only [traceRow,sum_div]
    exact sum_comm
  simp_rw [v]
  rw [sum_comm]
  refine (sum_le_sum (fun x (_ : x ∈ active M) => band_one_sum a l x S)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have f : (active M).filter (· ∈ A) ⊆ A := fun _ q => (mem_filter.mp q).2
  have e := (Nat.cast_le.mpr (card_le_card f)).trans (near_initial r (by omega) (by omega))
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

theorem near_average (a : ScaledRule h H P) (r : NearSample h m P B) (p : 1 ≤ m)
    (M : ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, bandTimeSum h m M P j ≤ ((7*m:ℝ)+1)*(4*B) := by
  have v (j) : bandTimeSum h m M P j =
      ∑ t ∈ range (7*m+1), ∑ y ∈ upperMarks (bandHeight h m j) P,
        traceRow M t j y/(bandHeight h m j:ℝ) := by
    unfold bandTimeSum throughTime
    simp_rw [sum_div]
    exact sum_comm
  simp_rw [v]
  rw [sum_comm]
  refine (sum_le_sum (fun t l => near_time a r p (Nat.le_of_lt_succ (mem_range.mp l)) M S)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl

theorem near_depth (a : ScaledRule h H P) (r : NearSample h (2*m) P B) (p : 1 ≤ m) (M : ℕ) :
    ∃ j, m ≤ j ∧ j ≤ 2*m ∧ bandTimeSum h (2*m) M P j ≤ 60*B := by
  let S := Ico m (2*m)
  have f : S.card = m := by rw [show S=Ico m (2*m) from rfl,Nat.card_Ico];omega
  have v : S.Nonempty := card_pos.mp (by omega)
  by_contra! e
  have q : ∑ _j ∈ S, 60*B < ∑ j ∈ S, bandTimeSum h (2*m) M P j :=
    sum_lt_sum_of_nonempty v fun j l => e _ (mem_Ico.mp l).1 (mem_Ico.mp l).2.le
  rw [sum_const,f,nsmul_eq_mul] at q
  have w := q.trans_le (near_average a r (by omega : 1 ≤ 2*m) M S)
  have g : (1:ℝ) ≤ m := by exact_mod_cast p
  push_cast at w
  linarith only [w,mul_le_mul_of_nonneg_right g r.1]

lemma near_compare_depth (r : NearSample h m P B) (p : 1 ≤ j) (q : j ≤ m)
    (v : 2^(7*m)*(2*localHeight h m) ≤ M) :
    (∑ y ∈ upperMarks (bandHeight h m j) P, TaoDensity.h (j+1) y)/(bandHeight h m j:ℝ) ≤
      bandTimeSum h m M P j + 8*B := by
  let W := bandHeight h m j
  let A := upperMarks W P
  have f : ∀ y ∈ A, TaoDensity.h (j+1) y ≤ throughTime M (7*m) j y + 2 := by
    intro y l
    have e : y ≤ 2*localHeight h m :=
      (mem_Ico.mp (mem_filter.mp l).1).2.le.trans (Nat.mul_le_mul_left _ (band_between h q).2)
    exact (h_by_time (7*m) j y (fun _ => by omega) ((Nat.mul_le_mul_left _ e).trans v)).trans
      (add_le_add le_rfl (rem_higher q))
  have g : 0 < W := by unfold W bandHeight;positivity
  refine (div_le_div_of_nonneg_right (sum_le_sum f) (by positivity : 0 ≤ (W:ℝ))).trans ?_
  rw [sum_add_distrib,add_div,sum_div,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr ?_)
  exact (mul_le_mul_of_nonneg_right (near_local r (by omega) q) (by norm_num :
    (0:ℝ) ≤ 2)).trans_eq (by unfold W;ring)

theorem near_window (a : ScaledRule h H P) (r : NearSample h (2*m) P B) (p : 1 ≤ m) :
    ∃ j, m ≤ j ∧ j ≤ 2*m ∧
      (∑ y ∈ upperMarks (bandHeight h (2*m) j) P, TaoDensity.h (j+1) y)/
        (bandHeight h (2*m) j:ℝ) ≤ 68*B := by
  obtain ⟨j,l,q,e⟩ := near_depth a r p (2^(7*(2*m))*(2*localHeight h (2*m)))
  refine ⟨j,l,q,(near_compare_depth r (p.trans l) q le_rfl).trans ?_⟩
  linarith only [e]

theorem near_density (z : 1 ≤ h) (a : ScaledRule h H P) (r : NearSample h (2*m) P B) (p : 1 ≤ m)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) (c : DepthBound C) :
    scale*d ≤ 68*B + 39*C/((m:ℝ)+1)^6 + boundaryError C (5*m) := by
  obtain ⟨j,l,q,e⟩ := near_window a r p
  have g := law_band_floor z l
  have b : 3^(j+1) ≤ bandHeight h (2*m) j :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j+1 ≤ 5*m)).trans (by omega)
  have f := marks_domination (HighComponentPower.AboveRule.stronger a.high (band_between h q).1) u ⟨c.1,fun k p => c.2 k _ p (Nat.le_succ _)⟩ (by omega : 1 ≤ 5*m) g
  refine f.trans (add_le_add
    ((window_compare (S:=upperMarks _ P) (by omega : 1 ≤ j+1) c b (filter_subset ..)).trans
      (add_le_add e ?_)) le_rfl)
  have v := c.1
  rw [Nat.cast_succ]
  gcongr

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

noncomputable def paceFailures (N k n : ℕ) :=
  population (fun x => ¬ClearPath k n x) (2*N) ∪ offPace N k n

lemma paceFailures_cost :
    ∃ B : ℝ, 0 < B ∧ ∀ k n N L : ℕ, 1 ≤ n → 175*n ≤ k → 2*N ≤ 2^L → L ≤ k+32*2^n →
      ((paceFailures N k n).card:ℝ)*2^(5*n) ≤ B*N := by
  obtain ⟨B,p,b⟩ := clear_frequency
  refine ⟨2*B+32*12*400001^3,by positivity,fun k n N L q u v w => ?_⟩
  have g := b k n (2*N) q u
  rw [Nat.cast_mul,Nat.cast_ofNat] at g
  unfold paceFailures
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..))
    (by positivity)) ?_
  rw [Nat.cast_add,add_mul]
  exact (add_le_add g (off_cost v w)).trans_eq (by ring)

lemma pace_not_failed (q : 1 ≤ n) (u : 175*n ≤ k) (v : 2*N ≤ 2^L) (w : L ≤ k+32*2^n)
    (e : x ∈ Ico N (2*N)) (f : x ∉ paceFailures N k n) : PaceReady k n x := by
  obtain ⟨g,b⟩ := mem_Ico.mp e
  refine ⟨q,u,b.trans_le (v.trans (Nat.pow_le_pow_right (by decide) w)),?_,?_⟩
  · exact of_not_not fun r => f (mem_union_left _
      (in_pop.mpr ⟨mem_Icc.mpr ⟨by omega,b.le⟩,r⟩))
  exact of_not_not fun r => f (mem_union_right _ (mem_filter.mpr ⟨e,r⟩))

lemma pace_rows_cover (a : ScaledRule h H P) (r : 175*n+1 ≤ h) (p : 1 ≤ n)
    (l : h ≤ j) (g : j+1 ≤ h+30*2^n) :
    upperMarks (2^j) P ⊆ paceFailures (2^j) (h-1) n ∪
      (lowerMarks H P).biUnion (paceColumn (h-1) n H (2^j)) := by
  intro x u
  obtain ⟨v,b⟩ := mem_filter.mp u
  by_cases f : x ∈ paceFailures (2^j) (h-1) n
  · exact mem_union_left _ f
  have m : 0 < (2:ℕ)^n := by positivity
  have z := pace_not_failed p (show 175*n ≤ h-1 by omega)
    (show 2*2^j ≤ 2^(j+1) by rw [pow_succ']) (by omega) v f
  have d : H ≤ 2^(h-1+1) := by rw [show h-1+1=h by omega];exact a.upper
  obtain ⟨t,c,y,o,i⟩ := near_arrival z a.lower d
  have e : H ≤ x := a.upper.trans ((Nat.pow_le_pow_right (by decide) l).trans (mem_Ico.mp v).1)
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr o.2.1,
    o.half e,(PassageCount.DropsBelow.label a.step o).mpr b⟩,mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),
    mem_filter.mpr ⟨v,z.clear,o,c,i⟩⟩⟩)

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

lemma pace_above (a : ScaledRule h H P) (r : 175*n+1 ≤ h) (p : 1 ≤ n) (N : ℕ) :
    (↑((lowerMarks H P).biUnion (paceColumn (h-1) n H N)).card:ℝ) ≤
      N*(10^15*paceRate n*targetFraction H P) := by
  have q := a.pos
  have l : H ≤ 2^(h-1+1) := by rw [show h-1+1=h by omega];exact a.upper
  have f : (↑((lowerMarks H P).biUnion (paceColumn (h-1) n H N)).card:ℝ)*H ≤
      ∑ _y ∈ lowerMarks H P, 10^15*paceRate n*N := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr card_biUnion_le) (by positivity)) ?_
    rw [Nat.cast_sum,sum_mul]
    exact sum_le_sum fun y e => paceColumn_cost a.lower l p (by omega) (mem_filter.mp e).2.1 N
  rw [sum_const,nsmul_eq_mul] at f
  rw [targetFraction,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact f.trans_eq (by ring)

noncomputable def pacePrice (H n : ℕ) (P : ℕ → Prop) : ℝ :=
  paceRate n*targetFraction H P*2^(5*n)+1

lemma pacePrice_one (H n : ℕ) (P : ℕ → Prop) : 1 ≤ pacePrice H n P :=
  le_add_of_nonneg_left (mul_nonneg
    (mul_nonneg (paceRate_pos _).le (targetFraction_nn ..)) (by positivity))

theorem pace_near :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n : ℕ, 1 ≤ n → 175*n+1 ≤ h →
      ∀ P, ScaledRule h H P →
        NearSample h (2*2^n) P (B*pacePrice H n P/2^(5*n)) := by
  obtain ⟨B,p,b⟩ := paceFailures_cost
  refine ⟨10^15+B,by positivity,fun h H n v q P a => ?_⟩
  have u := zero_lt_one.trans_le (pacePrice_one H n P)
  refine ⟨by positivity,fun j l g => ?_⟩
  have z : 0 < (2:ℕ)^n := by positivity
  have w := b (h-1) n (2^j) (j+1) v (by omega) (by rw [pow_succ']) (by omega)
  have f := pace_above a q v (2^j)
  have r := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (pace_rows_cover a q v l (by omega))).trans (card_union_le ..))
  rw [Nat.cast_add] at r
  push_cast at w f
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (r.trans (add_le_add le_rfl f)) (by positivity)).trans ?_
  have e : 0 ≤ B*paceRate n*targetFraction H P*2^(5*n)*2^j :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p.le (paceRate_pos _).le)
      (targetFraction_nn ..)) (by positivity)) (by positivity)
  unfold pacePrice
  linarith only [w,e,(by positivity : 0 ≤ (2:ℝ)^j)]

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

lemma pace_density (a : ScaledRule h H P) (r : 1 ≤ h)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) (c : DepthBound C)
    (g : NearSample h (2*2^n) P (B*pacePrice H n P/2^(5*n))) :
    d*2^(5*n) ≤ ((68*B+41*C+2)/scale)*pacePrice H n P := by
  have v := near_density r a g (Nat.succ_le_of_lt (by positivity)) u c
  push_cast at v
  rw [add_assoc] at v
  have z := c.1
  have w := le_mul_of_one_le_right (by positivity : 0 ≤ 41*C+2) (pacePrice_one H n P)
  have f := mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ 2^(5*n) by positivity)
  rw [add_mul,mul_assoc 68,div_mul_cancel₀ _ (by positivity)] at f
  rw [div_mul_eq_mul_div,le_div_iff₀ scale_pos]
  linarith only [w,f,local_rest c n]

lemma pace_bottom_price (H n : ℕ) (P : ℕ → Prop) :
    (4*((lowerMarks H P).card:ℝ)/H)*2^(5*n) ≤ 4*pacePrice H n P := by
  have e : 1 ≤ paceRate n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ (by norm_num))
  have v : targetFraction H P*2^(5*n) ≤ pacePrice H n P :=
    le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (targetFraction_nn ..) e) (by positivity)) zero_le_one
  rw [targetFraction,div_mul_eq_mul_div] at v
  rw [div_mul_eq_mul_div,mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left v (by norm_num)

/-- A shorter date window and a sharper preimage width together reduce
the price of the marked fraction from 4^n to (n+1)^3 * 2^floor(n/2).
This bound is uniform over all sizes of the initial sample. -/
theorem paced_sample :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n : ℕ, 175*n+1 ≤ h →
      ∀ P, ScaledRule h H P → ∀ N,
        ((population (HalfAbove H P) N).card:ℝ)*2^(5*n) ≤
          B*pacePrice H n P*N := by
  obtain ⟨A,t,g⟩ := half_maximal
  obtain ⟨B,p,b⟩ := pace_near
  obtain ⟨ledgerC,c⟩ : ∃ C, DepthBound C := h_osc
  have f := c.1
  have z := scale_pos
  refine ⟨A*((68*B+41*ledgerC+2)/scale)+4,by positivity,fun h H n q P a N => ?_⟩
  rcases Nat.eq_zero_or_pos n with l|l
  · have v : (population (HalfAbove H P) N).card ≤ N :=
      (card_filter_le ..).trans (by rw [Nat.card_Icc];omega)
    have w : 1 ≤ A*((68*B+41*ledgerC+2)/scale)+4 := by
      exact le_add_of_nonneg_of_le (by positivity) (by norm_num)
    rw [l,mul_zero,pow_zero,mul_one]
    exact (Nat.cast_le.mpr v).trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le w (pacePrice_one ..)))
  obtain ⟨D,u⟩ := UniformPassagePower.AboveRule.limit a.step
  have v := g _ a.pos P a.step D u N
  refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
  rw [mul_right_comm,add_mul,mul_assoc A]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [add_mul _ (4:ℝ),mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pace_density a (by omega) u c (b h H n l q P a)) t.le) (pace_bottom_price ..)

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

/-!
## Level sets and moments of the original input counts

The exponent q below is one less than the exponent in the moment.
Shift the polynomial by 160 to get a uniform geometric ratio already
at level zero.
-/

noncomputable def paceBar (B : ℝ) (i : ℕ) :=
  2*B*(2*i+160:ℝ)^3*2^i

noncomputable def paceTerm (B : ℝ) (q i : ℕ) := paceBar B i^q/2^(10*i)

lemma paceBar_nn (p : 0 ≤ B) (i : ℕ) : 0 ≤ paceBar B i := by
  unfold paceBar
  positivity

lemma paceTerm_nn (p : 0 ≤ B) (q i : ℕ) : 0 ≤ paceTerm B q i :=
  div_nonneg (pow_nonneg (paceBar_nn p i) q) (by positivity)

lemma paceBar_more (p : 0 ≤ B) (i : ℕ) :
    paceBar B (i+1) ≤ (2*(81/80)^3:ℝ)*paceBar B i := by
  have v : 2*((↑(i+1):ℝ))+160 ≤ (81/80)*(2*i+160:ℝ) := by
    rw [Nat.cast_succ];linarith [Nat.cast_nonneg (α:=ℝ) i]
  unfold paceBar
  rw [pow_succ (2:ℝ) i]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) v 3) (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma paceBar_power (p : 0 ≤ B) (l : w ≤ 9) (i : ℕ) :
    paceBar B (i+1)^w ≤ 768*paceBar B i^w := by
  have v : (2*(81/80)^3:ℝ)^w ≤ 768 :=
    (pow_le_pow_right₀ (by norm_num) l).trans (by norm_num)
  refine (pow_le_pow_left₀ (paceBar_nn p _) (paceBar_more p i) w).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right v (pow_nonneg (paceBar_nn p _) _)

lemma paceTerm_decay (p : 0 ≤ B) (l : w ≤ 9) (i : ℕ) :
    4*paceTerm B w (i+1) ≤ 3*paceTerm B w i := by
  unfold paceTerm
  rw [mul_add,mul_one,pow_add,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (paceBar_power p l i)
    (show (0:ℝ) ≤ 2^(10*i) by positivity)]

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

lemma pacePrice_count (n : ℕ) (p : 0 < H) (A : Finset ℕ) :
    pacePrice H n (SelectedBelow H A)*H ≤ paceRate n*A.card*2^(5*n)+H := by
  have e : lowerMarks H (SelectedBelow H A) ⊆ A := by
    intro x g
    obtain ⟨l,_,v⟩ := mem_filter.mp g
    exact (selected_immediate (mem_range.mp l)).mp v
  rw [pacePrice,targetFraction,add_mul,one_mul,mul_right_comm,mul_assoc _ (_/_),
    div_mul_cancel₀ _ (by positivity)]
  have := paceRate_pos n
  gcongr

lemma pace_prices :
    ∃ B : ℝ, 0 < B ∧ ∀ h H i N t : ℕ, 175*i+1 ≤ h → 2^(h-1) ≤ H → H ≤ 2^h →
      ∀ S f, EntryTable H N t S f → ∀ A : Finset ℕ,
        (∑ y ∈ A, entryWeight H N S f y)*2^(5*i) ≤
          B*(paceRate i*A.card*2^(5*i)+H) := by
  obtain ⟨B,p,b⟩ := paced_sample
  refine ⟨2*B,by positivity,fun h H i N t u lo hi S f r A => ?_⟩
  have g : 0 < N := by have := r.1;have := r.2.1;omega
  have v := b h H i u _ ⟨lo,hi,selected_rule _ A⟩ (2*N)
  rw [Nat.cast_mul,Nat.cast_ofNat] at v
  have w := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (r.select A)))
    (by positivity)).trans v
  have e := mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ (H:ℝ) by positivity)
  have z := mul_le_mul_of_nonneg_left (pacePrice_count i r.1 A)
    (show (0:ℝ) ≤ 2*B*N by positivity)
  rw [entryWeight_sum,entryCount_sum,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [e,z]

noncomputable def paceHeavy (S : Finset ℕ) (F : ℕ → ℝ) (B : ℝ) (i : ℕ) :=
  S.filter (fun y => paceBar B i < F y)

def PaceTail (S : Finset ℕ) (F : ℕ → ℝ) (B X : ℝ) (n : ℕ) :=
  ∀ i ≤ n, (∑ y ∈ paceHeavy S F B i, F y)*2^(10*i) ≤ 2*B*X

lemma paceBar_rate (p : 0 ≤ B) (i : ℕ) :
    2*B*paceRate (2*i) ≤ paceBar B i := by
  unfold paceBar paceRate
  rw [show 2*i/2 = i by omega,← mul_assoc]
  push_cast
  gcongr
  norm_num

theorem pace_tail_law :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n N t : ℕ, 350*n+1 ≤ h → 2^(h-1) ≤ H → H ≤ 2^h →
      ∀ S f, EntryTable H N t S f →
        PaceTail (range H) (entryWeight H N S f) B H n := by
  obtain ⟨B,p,b⟩ := pace_prices
  refine ⟨B,p,fun h H n N t u lo hi S f r i l => ?_⟩
  let A := paceHeavy (range H) (entryWeight H N S f) B i
  have v := b h H (2*i) N t (by omega) lo hi S f r A
  have g : ∑ _y ∈ A, 2*B*paceRate (2*i) ≤ ∑ y ∈ A, entryWeight H N S f y :=
    sum_le_sum fun y e => (paceBar_rate p.le i).trans (mem_filter.mp e).2.le
  rw [sum_const,nsmul_eq_mul] at g
  rw [show 5*(2*i)=10*i by omega] at v
  change (∑ y ∈ A, entryWeight H N S f y)*_ ≤ _
  linarith only [v,mul_le_mul_of_nonneg_right g (show (0:ℝ) ≤ 2^(10*i) by positivity)]

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

noncomputable def paceLight (S : Finset ℕ) (F : ℕ → ℝ) (B : ℝ) (w i : ℕ) :=
  ∑ y ∈ S, if F y ≤ paceBar B i then F y^(w+1) else 0

lemma paceLight_more (f : ∀ y ∈ S, 0 ≤ F y) (i w : ℕ) (p : 0 ≤ B) :
    paceLight S F B w (i+1) ≤ paceLight S F B w i +
      paceBar B (i+1)^w*(∑ y ∈ paceHeavy S F B i, F y) := by
  rw [paceLight,paceLight,paceHeavy,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y e => ?_
  have g := f _ e
  have z := paceBar_nn p (i+1)
  by_cases a : F y ≤ paceBar B i
  · rw [ite_eq_left a,ite_eq_right (not_lt.mpr a),mul_zero,add_zero]
    split <;> first | exact le_rfl | positivity
  rw [ite_eq_right a,ite_eq_left (lt_of_not_ge a),zero_add]
  split
  · rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ g ‹_› _) g
  positivity

lemma paceLight_debt (u : PaceTail S F B X n) (p : 0 ≤ B)
    (f : ∀ y ∈ S, 0 ≤ F y) (l : w ≤ 9) (c : i ≤ n) :
    paceBar B (i+1)^w*(∑ y ∈ paceHeavy S F B i, F y) ≤ 1536*B*X*paceTerm B w i := by
  refine le_trans (mul_le_mul_of_nonneg_right (paceBar_power p l i)
    (sum_nonneg fun y e => f _ (mem_filter.mp e).1)) ?_
  rw [paceTerm,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have g := pow_nonneg (paceBar_nn p i) w
  linarith only [mul_le_mul_of_nonneg_left (u _ c) g]

theorem paceLight_between (u : PaceTail S F B X n) (p : 0 ≤ B) (v : 0 ≤ X)
    (f : ∀ y ∈ S, 0 ≤ F y) (l : w ≤ 9) (a : i ≤ j) (b : j ≤ n) :
    paceLight S F B w j + 6144*B*X*paceTerm B w j ≤
      paceLight S F B w i + 6144*B*X*paceTerm B w i := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := ih (by omega)
    have z := mul_le_mul_of_nonneg_left (paceTerm_decay p l j)
      (by positivity : 0 ≤ B*X)
    linarith only [h,paceLight_more f j w p,
      paceLight_debt u p f l (by omega : j ≤ n),z]

theorem paceLight_price (u : PaceTail S F B X n) (p : 0 ≤ B) (v : 0 ≤ X)
    (f : ∀ y ∈ S, 0 ≤ F y) (l : w ≤ 9) (c : i ≤ n) (a : (∑ y ∈ S, F y)*2^(10*i) ≤ X) :
    paceLight S F B w n ≤ (1+6144*B)*X*paceTerm B w i := by
  have g : paceLight S F B w i ≤ (paceBar B i)^w * (∑ y ∈ S, F y) := by
    rw [mul_sum]
    refine sum_le_sum fun y e => ?_
    split
    · rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (f _ e) ‹_› _) (f _ e)
    exact mul_nonneg (pow_nonneg (paceBar_nn p _) _) (f _ e)
  have e : paceLight S F B w i ≤ X*paceTerm B w i := by
    rw [paceTerm,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right g (by positivity)).trans (by
      rw [mul_assoc,mul_comm X]
      exact mul_le_mul_of_nonneg_left a (pow_nonneg (paceBar_nn p _) _))
  have z := mul_nonneg (by positivity : 0 ≤ 6144*B*X) (paceTerm_nn p w n)
  linarith only [e,z,paceLight_between u p v f l c le_rfl]

end CollatzConjecture.Ceiling.PacedEntrance

namespace CollatzConjecture.Ceiling.PacedEntrance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit
open RayAccounting (path_later active)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

variable {o w c d₁ d₂ : ℕ}

theorem pace_moment_price (u : PaceTail S F B X n) (p : 0 ≤ B) (v : 0 ≤ X)
    (f : ∀ y ∈ S, 0 ≤ F y) (l : w ≤ 9) (c : i ≤ n)
    (a : (∑ y ∈ S, F y)*2^(10*i) ≤ X) (d : 0 ≤ D) (g : ∀ y ∈ S, F y ≤ D) :
    ∑ y ∈ S, F y^(w+1) ≤
      ((1+6144*B)*paceTerm B w i + 2*B*D^w/2^(10*n))*X := by
  have e : ∑ y ∈ S, F y^(w+1) ≤
      paceLight S F B w n + D^w*(∑ y ∈ paceHeavy S F B n, F y) := by
    rw [paceLight,paceHeavy,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y r => ?_
    by_cases q : F y ≤ paceBar B n
    · rw [ite_eq_left q,ite_eq_right (not_lt.mpr q),mul_zero,add_zero]
    rw [ite_eq_right q,ite_eq_left (lt_of_not_ge q),zero_add,pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (f y r) (g y r) _) (f y r)
  rw [add_mul _ _ X,mul_right_comm (1+6144*B)]
  refine e.trans (add_le_add (paceLight_price u p v f l c a) ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (u n le_rfl) (pow_nonneg d w)]

lemma pace_back (q : 0 < N) (p : 0 < H) (A S : Finset ℕ) (f : ℕ → ℕ) (w : ℕ)
    (e : (∑ y ∈ A, entryWeight H N S f y^(w+1)) ≤ X*H) :
    (H:ℝ)^w*(∑ y ∈ A, entryCount S f y^(w+1)) ≤ X*N^(w+1) := by
  unfold entryWeight at e
  simp_rw [div_pow,mul_pow] at e
  rw [← sum_div,← mul_sum,div_le_iff₀ (by positivity),pow_succ' (H:ℝ)] at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < H by positivity)
  exact (le_of_eq (by ring)).trans (e.trans_eq (by ring))

/-- The selected first-entrance moment for exponents one through ten.
When i = 0 there is no restriction on the selection. The two copies of
the time in the peak term are from the unconditional width and date count. -/
theorem paced_moment :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n N t i w : ℕ, 350*n+1 ≤ h → 2^(h-1) ≤ H →
      H ≤ 2^h → i ≤ n → w ≤ 9 → ∀ S f, EntryTable H N t S f →
        (S.card:ℝ)*2^(10*i) ≤ N →
        (H:ℝ)^w*(∑ y ∈ range H, entryCount S f y^(w+1)) ≤
          ((1+6144*B)*paceTerm B w i + 2*B*(12*(t+1:ℝ)^2)^w/2^(10*n))*N^(w+1) := by
  obtain ⟨B,p,b⟩ := pace_tail_law
  refine ⟨B,p,fun h H n N t i w u lo hi a l S f r z => ?_⟩
  have q : 0 < N := by have := r.1;have := r.2.1;omega
  have g : (S.card:ℝ)*2^(5*(2*i)) ≤ N := by rw [show 5*(2*i)=10*i by omega];exact z
  have v := weight_budget q (range H) f g H
  rw [show 5*(2*i)=10*i by omega] at v
  exact pace_back q r.1 _ _ _ _ (pace_moment_price (b h H n N t u lo hi S f r)
    p.le (by positivity) (fun _ _ => entryWeight_nn ..) l a v (by positivity)
    (fun y _ => r.peak_weight y))

end CollatzConjecture.Ceiling.PacedEntrance
