import Collatz.Community.Ledger.PrefixLandingLaw
import Collatz.Community.Ledger.WholeOctaveBlocks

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
# What do the four selected tests count at the weak scale?

References on Principia. Anton Shakov n-a9bd8a5d1a and Eric Hou
n-a8a4989b01, section 3. Use T and the actual arm B=3x+2. Count original
rows in [X,2X) with X=2^k. Q=X/sqrt(k). Both orders, all subselections.

* apart_finite_slow. Suppose the first landings below 2^U of the two
  arms exist and differ, U<=k/2. Given eps>0, uniformly for large k,
  at most eps Q selected rows have FINITE time to 1 from B's landing
  exceeding 150 U + C(eps). No deadline or extra comparison assumed.
* apart_block_time, apart_signed. Assume both landings by 5k. The L1
  error when comparing 64 times the block count with M times the
  actual B miss indicator is o(QM) as k and M/(U+1) tend to infinity.
  The signed bounds then follow from WholeOctaveBlocks.
* campaign_signed, campaign_survivors. U=floor(k^(1/4)), M>=ceil(k^(1/3)).
  Write q for the count of selected B misses divided by Q. We have
  64A*/(QM) = q+o(1), (7/16)q-o(1) <= P/(QM) <= 62q+o(1).
  The full-window survivor indicator differs from the B miss indicator
  on o(Q) rows and q/36 <= V/M <= q+o(1). The V moment starts at B's
  upper landing, including rows that subsequently failed the restart.

This identifies the common weak target. It gives no rate in the
little-oh errors and no bound forcing q to vanish. No inference
from a subsequence to either open Collatz step is assumed or proved.
-/

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

/-- The first drop below 2^U has no drop below 2^h in the next 150 U
steps. A missing first drop has label 0 and is not included. -/
def tideDelay (h U x : ℕ) := LateThrough h U (entry (2^U-1) x)

lemma tide_stable (h U : ℕ) : facetStable (2^U) (tideDelay h U) := by
  intro x hx
  have hp : (0:ℕ) < 2^U := by positivity
  unfold tideDelay
  rw [entry_above (by omega : 2^U-1 < x)]

lemma tide_at (e : DropsBelow (2^U) i x y) :
    entry (2^U-1) x = y := by
  have hl : T^[i] x ≤ 2^U-1 := by rw [e.1]; exact Nat.le_pred_of_lt e.2.1
  refine (entry_at hl ?_).trans e.1
  intro j hj
  have ht := e.2.2 _ hj
  have hp : (0:ℕ) < 2^U := by positivity
  omega

lemma tide_slow (e : tideDelay h U x) : SlowRestart h x := by
  unfold tideDelay at e
  have hp : (0:ℕ) < 2^U := by positivity
  rw [entry] at e
  split at e
  · rename_i h1
    refine ⟨U,Nat.find h1,_,⟨rfl,?_,?_⟩,e⟩
    · have h2 := Nat.find_spec h1
      omega
    · intro j hj
      have h2 := Nat.find_min h1 hj
      omega
  · have hh : 2^h ≤ 0 := e 0 (Nat.zero_le _)
    exact False.elim (Nat.not_lt_of_le hh (by positivity))

lemma tide_not (e : DropsBelow (2^U) i x y) (a : ¬ tideDelay h U x) :
    ∃ j ≤ 150*U, T^[j] y < 2^h := by
  unfold tideDelay LateThrough at a
  rw [tide_at e] at a
  push Not at a
  exact a

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

lemma tide_sample (B : ℝ)
    (b : ∀ h N : ℕ, ((population (SlowRestart h) N).card:ℝ)*2^(5*(h/350)) ≤ B*N)
    (h U : ℕ) (hn : 0 < N) :
    positiveStartsFraction (tideDelay h U) N ≤ B/2^(5*(h/350)) := by
  have he : population (tideDelay h U) N ⊆ population (SlowRestart h) N := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,tide_slow (mem_filter.mp hx).2⟩
  rw [← population_rate,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he))
    (by positivity)).trans (b h N)

theorem tide_level (he : 0 < ε) :
    ∃ h : ℕ, ∀ U d, facetMean (tideDelay h U) d → d ≤ ε := by
  obtain ⟨B,hB,b⟩ := simultaneous_restart
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (B/ε) (by norm_num : (1:ℝ)<2)
  refine ⟨350*m,?_⟩
  intro U d hd
  refine (le_of_tendsto hd ((eventually_gt_atTop 0).mono
    (fun N hN => tide_sample B b _ _ hN))).trans ?_
  have h : (2:ℝ)^m ≤ 2^(5*(350*m/350)) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ he).mp (hm.le.trans h)

noncomputable def tideBad (S : Finset ℕ) (U h : ℕ) :=
  S.filter (fun x => tideDelay h U (3*x+2))

lemma tide_count (S : Finset ℕ) (U h : ℕ) :
    facetCount S 1 2 (tideDelay h U) = ((tideBad S U h).card:ℝ) := by
  simp only [facetCount,ferryArm,pow_one,flag,tideBad,sum_boole]

/-- The selected error is little-oh of 2^k / sqrt(k), uniformly
in unequal landing orders and the height, after choosing h. -/
theorem tide_discard (he : 0 < ε) :
    ∃ h k₀ : ℕ, ∀ k U : ℕ, k₀ ≤ k → U ≤ k/2 →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * (tideBad S U h).card ≤ ε*2^k := by
  obtain ⟨C,hC,p⟩ := apart_domination
  have hh : 0 < ε/(2*C) := by positivity
  obtain ⟨h,hq⟩ := tide_level hh
  obtain ⟨k₀,hr⟩ := p _ hh
  refine ⟨h,k₀,?_⟩
  intro k U hk hu S hs ha
  have ht := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hu
  obtain ⟨d,hd⟩ := facet_mean (tide_stable h U)
  rw [← tide_count]
  refine (hr k _ _ 1 2 hk ht ht le_rfl (by decide) S hs ha _ d (tide_stable h U) hd).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hq U d hd) le_rfl) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

lemma tide_return (w : BottomTime h l)
    (e : DropsBelow (2^U) i x y) (hx : One x) (g : ¬ tideDelay h U x) :
    ∃ t ≤ 150*U+l, T^[t] y = 1 := by
  obtain ⟨j,hj,hv⟩ := tide_not e g
  have hy : One y := e.1 ▸ (one_after x i).mp hx
  obtain ⟨t,ht,ht'⟩ := w _ hv ((one_after y j).mp hy)
  exact ⟨t+j,by omega,by rw [Function.iterate_add_apply,ht']⟩

/-- Finite time to one after the first descent, excluding infinite times. -/
def tideFinite (U M x : ℕ) :=
  One x ∧ ∃ i y, DropsBelow (2^U) i x y ∧ ∀ j ≤ M, T^[j] y ≠ 1

/-- Uniform in the selection and horizon. Compare Eric Hou's
finite slow return question in n-a8a4989b01, section 3. -/
theorem apart_finite_slow (he : 0 < ε) :
    ∃ l k₀ : ℕ, ∀ k U M : ℕ, k₀ ≤ k → U ≤ k/2 → 150*U+l ≤ M →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * (S.filter (fun x => tideFinite U M (3*x+2))).card ≤ ε*2^k := by
  obtain ⟨h,k₀,b⟩ := tide_discard he
  obtain ⟨l,w⟩ := finite_bottom h
  refine ⟨l,k₀,?_⟩
  intro k U M hk hu hm S hs ha
  have hsub : S.filter (fun x => tideFinite U M (3*x+2)) ⊆ tideBad S U h := by
    intro x hx
    obtain ⟨ex,hx,i,y,hy,ht⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨ex,?_⟩
    by_contra g
    obtain ⟨j,hj,hj'⟩ := tide_return w hy hx g
    exact ht j (hj.trans hm) hj'
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
    (Real.sqrt_nonneg _)).trans (b k U hk hu S hs ha)

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

lemma tide_launch (e : DropsBelow (2^U) i x y) (hi : i ≤ 5*k) :
    launch k U x < 2^U := by
  by_contra! h
  have hn := lag_none (H:=2^U) (L:=150*(k+3)) (x:=x) h i (by omega)
  rw [e.1] at hn
  exact e.2.1.not_ge hn

lemma tide_progress (w : BottomTime h l) (x0 : 0 < x)
    (low : 2^h ≤ k^100) (p : 150*U ≤ M/2)
    (a : launch k U x < 2^U) (g : ¬ tideDelay h U x) :
    |64*(blockNumber k U M x:ℝ)-M*missingBit x| ≤ 150*U + (l:ℝ) + 63 := by
  obtain ⟨i,t,q⟩ := tide_not
    (lag_drops (H:=2^U) (L:=150*(k+3)) (x:=x) a) g
  change T^[i] (launch k U x) < 2^h at q
  have z := launched_fate w (launched k U x0) low (t.trans p) q
  have f : missingBit x = missingBit (launch k U x) := by
    unfold missingBit launch endAt
    rw [← one_after]
  dsimp only [blockNumber]
  rw [ite_eq_left (And.intro a (wait_enough low (t.trans p) q).2),f]
  exact z.trans (by exact_mod_cast (show i + l + 63 ≤ 150*U + l + 63 by omega))

noncomputable def tideError (k U M : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ S, |64*(blockNumber k U M (3*x+2):ℝ)-M*missingBit (3*x+2)|

lemma tide_bound (w : BottomTime h l)
    (low : 2^h ≤ k^100) (p : 150*U ≤ M/2) (e : ferryUpper k U S a₁ a₂) :
    tideError k U M S ≤
      S.card*(150*U+(l:ℝ)+63) + (tideBad S U h).card*M := by
  let V : ℝ := 150*U+(l:ℝ)+63
  have b : 0 ≤ V := by unfold V;positivity
  refine (sum_le_sum (g:=fun x => V + if tideDelay h U (3*x+2) then (M:ℝ) else 0)
    (fun x hx => ?_)).trans_eq ?_
  · split
    · exact (arm_progress_bound ..).trans (le_add_of_nonneg_left b)
    rename_i g
    obtain ⟨_,_,j,hj,_,bj,_⟩ := e.2 x hx
    rw [add_zero]
    exact tide_progress w (by omega) low p (tide_launch bj hj) g
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  rfl

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

lemma tide_rows :
    ∃ C : ℝ, 0 < C ∧ ∀ k U : ℕ, 1032 ≤ k → U ≤ k/2 →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * S.card ≤ C*2^k := by
  obtain ⟨C,hC,p⟩ := facet_gate_bound (L:=1) (by decide)
  refine ⟨C,hC,?_⟩
  intro k U hk hu S hs ha
  obtain ⟨s,_,hb,hg⟩ := p k hk
  have ht := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hu
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (hg _ ht S hs ha))) (Real.sqrt_nonneg _)).trans hb

lemma tide_price (l : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ D : ℕ, 300 ≤ D ∧ ∀ U M : ℕ, D*(U+1) ≤ M →
      150*U ≤ M/2 ∧ C*(150*U+(l:ℝ)+63) ≤ ε*M := by
  obtain ⟨n,hn⟩ := exists_nat_ge (C*(150+(l:ℝ)+63)/ε)
  refine ⟨max 300 n,le_max_left ..,?_⟩
  intro U M hm
  have h := (Nat.mul_le_mul_right (U+1) (le_max_left 300 n)).trans hm
  have hj : (n:ℝ)*(U+1) ≤ M := by
    exact_mod_cast (Nat.mul_le_mul_right (U+1) (le_max_right 300 n)).trans hm
  refine ⟨by omega,?_⟩
  have hn' := (div_le_iff₀ he).mp hn
  calc
    _ ≤ C*((150+(l:ℝ)+63)*(U+1)) := by gcongr; nlinarith
    _ = C*(150+(l:ℝ)+63)*(U+1) := by ring
    _ ≤ n*ε*(U+1) := by gcongr
    _ = ε*(n*(U+1)) := by ring
    _ ≤ ε*M := by gcongr

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

/-- The selected block time approximates M times the actual eventual
miss indicator in L1 at the rare-pair scale. Both orders and arbitrary
subselections are allowed. The same choice also pays the linear toll. -/
theorem apart_block_time (he : 0 < ε) :
    ∃ k₀ D : ℕ, 300 ≤ D ∧ ∀ k U M : ℕ, k₀ ≤ k → U ≤ k/2 → D*(U+1) ≤ M →
    ∀ S a b, ferryUpper k U S a b →
      Real.sqrt k * tideError k U M S ≤ ε*2^k*M ∧
      Real.sqrt k * S.card * (24*U) ≤ ε*2^k*M := by
  obtain ⟨C,hC,p⟩ := tide_rows
  obtain ⟨h,q,b⟩ := tide_discard (half_pos he)
  obtain ⟨l,w⟩ := finite_bottom h
  obtain ⟨D,hD,f⟩ := tide_price l hC (half_pos he)
  refine ⟨max q (max 1032 (2^h)),D,hD,?_⟩
  intro k U M hk hu hm S a₁ a₂ e
  have ha := (ferry_upper_sample e).1.2.1
  obtain ⟨hk',hk''⟩ := max_le_iff.mp hk
  obtain ⟨hv,ht⟩ := max_le_iff.mp hk''
  have hs := p k U hv hu S e.1 ha
  have hb := b k U hk' hu S e.1 ha
  obtain ⟨hr,hp⟩ := f U M hm
  have hl := ht.trans (Nat.le_self_pow (by decide : 100 ≠ 0) k)
  have hc : Real.sqrt k * S.card * (150*U+(l:ℝ)+63) ≤ ε/2*2^k*M := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq (by ring))
  constructor
  · have hh := mul_le_mul_of_nonneg_left (tide_bound w hl hr e) (Real.sqrt_nonneg k)
    rw [mul_add,← mul_assoc,← mul_assoc] at hh
    exact hh.trans ((add_le_add hc (mul_le_mul_of_nonneg_right hb
      (Nat.cast_nonneg M))).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left (by linarith : 24*(U:ℝ) ≤ 150*U+(l:ℝ)+63)
    (by positivity)).trans (hc.trans (by gcongr; exact half_le_self he.le))

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

noncomputable def tideUsed (k U M : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ S, 64*(blockNumber k U M (3*x+2):ℝ)

noncomputable def tideScore (k U M : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ S, armScore k U M (3*x+2)

noncomputable def tideMiss (S : Finset ℕ) :=
  ∑ x ∈ S, missingBit (3*x+2)

lemma tide_miss_card (S : Finset ℕ) :
    tideMiss S = ((S.filter (fun x => ¬One (3*x+2))).card:ℝ) := by
  have hb (x : ℕ) : missingBit x = if ¬One x then 1 else 0 := by
    by_cases h : One x <;> simp [h,missingBit]
  simp only [tideMiss,hb,sum_boole]

lemma tide_used_error (k U M : ℕ) (S : Finset ℕ) :
    |tideUsed k U M S - tideMiss S*M| ≤ tideError k U M S := by
  rw [tideUsed,mul_comm _ (M:ℝ),tideMiss,mul_sum,← sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

lemma tide_bands (k U M : ℕ) (S : Finset ℕ) :
    7/16*tideUsed k U M S-S.card*(24*U) ≤ tideScore k U M S ∧
      tideScore k U M S ≤ 62*tideUsed k U M S := by
  have v := sum_le_sum (s:=S) (fun n _ => lower_arm k U M n)
  have f := sum_le_sum (s:=S) (fun n _ => upper_arm k U M n)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at v
  rw [← mul_sum] at f
  exact ⟨v,f⟩

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

/-- A common cutoff for time, lower signed estimate and upper signed estimate.
The comparison uses actual B misses, including a miss on a discarded row. -/
theorem apart_signed (he : 0 < ε) :
    ∃ k₀ D : ℕ, 300 ≤ D ∧ ∀ k U M : ℕ, k₀ ≤ k → U ≤ k/2 → D*(U+1) ≤ M →
    ∀ S a b, ferryUpper k U S a b →
      Real.sqrt k * |tideUsed k U M S - tideMiss S*M| ≤ ε*2^k*M ∧
      7/16*(Real.sqrt k*tideMiss S*M)-ε*2^k*M ≤ Real.sqrt k*tideScore k U M S ∧
      Real.sqrt k*tideScore k U M S ≤ 62*(Real.sqrt k*tideMiss S*M)+ε*2^k*M := by
  obtain ⟨k₀,D,hD,p⟩ := apart_block_time (by positivity : 0 < ε/62)
  refine ⟨k₀,D,hD,?_⟩
  intro k U M hk hu hm S a₁ a₂ e
  obtain ⟨hx,hy⟩ := p k U M hk hu hm S a₁ a₂ e
  have hn := Real.sqrt_nonneg k
  have hf := (mul_le_mul_of_nonneg_left (tide_used_error k U M S) hn).trans hx
  obtain ⟨hl,hh⟩ := tide_bands k U M S
  have ht := mul_le_mul_of_nonneg_left hl hn
  have hj := mul_le_mul_of_nonneg_left hh hn
  have hp := mul_le_mul_of_nonneg_left (le_abs_self (tideUsed k U M S-tideMiss S*M)) hn
  have hm' := mul_le_mul_of_nonneg_left (neg_le_abs (tideUsed k U M S-tideMiss S*M)) hn
  have hz : 0 ≤ ε*2^k*M := by positivity
  exact ⟨by linarith only [hf,hz],by linarith only [ht,hm',hf,hy,hz],
    by linarith only [hj,hp,hf]⟩

/-- On any such selected sample where B always reaches 1, the weak
target holds on every sufficiently large scale. -/
theorem apart_converges (he : 0 < ε) :
    ∃ k₀ D : ℕ, 300 ≤ D ∧ ∀ k U M : ℕ, k₀ ≤ k → U ≤ k/2 → D*(U+1) ≤ M →
    ∀ S a b, ferryUpper k U S a b → (∀ x ∈ S, One (3*x+2)) →
      Real.sqrt k * tideUsed k U M S ≤ ε*2^k*M ∧
      Real.sqrt k * |tideScore k U M S| ≤ ε*2^k*M := by
  obtain ⟨k₀,D,hD,p⟩ := apart_signed he
  refine ⟨k₀,D,hD,?_⟩
  intro k U M hk hu hm S a₁ a₂ e hs
  have hx := p k U M hk hu hm S a₁ a₂ e
  have hv : tideMiss S = 0 := sum_eq_zero fun x hb => ite_eq_left (hs x hb)
  simp only [hv,mul_zero,zero_mul,sub_zero,zero_sub,zero_add] at hx
  refine ⟨(mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans hx.1,?_⟩
  rw [← abs_of_nonneg (Real.sqrt_nonneg k),← abs_mul]
  exact abs_le.mpr hx.2

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

lemma tide_calendar (hl : U^4 ≤ k) (hu : k < (U+1)^4)
    (hm : k ≤ M^3) (hk : 2^64 ≤ k) (hb : ((2*D)^4)^3 ≤ k) :
    U ≤ k/2 ∧ D*(U+1) ≤ M := by
  have hh := (ferry_quarter hk hl hu).2
  have hp : U ≠ 0 := by
    intro e
    rw [e] at hu
    norm_num at hu
    omega
  have hD : (2*D)^4 ≤ M := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).not_ge (hb.trans hm)
  constructor
  · by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge hh
  have hv : (D*(U+1))^4 ≤ M^4 := calc
    _ ≤ (2*D*U)^4 := Nat.pow_le_pow_left (by
      rw [mul_add,mul_one,mul_assoc]
      have h := Nat.le_mul_of_pos_right D (show 0 < U by omega)
      omega) 4
    _ = (2*D)^4*U^4 := mul_pow ..
    _ ≤ M*M^3 := Nat.mul_le_mul hD (hl.trans hm)
    _ = M^4 := by ring
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).not_ge hv

/-- U=floor(k^(1/4)), M at least ceil(k^(1/3)). The 5k upper dates
are all we require of the two first-entrance clocks. -/
theorem campaign_signed (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k U M : ℕ, k₀ ≤ k → U^4 ≤ k → k < (U+1)^4 → k ≤ M^3 →
    ∀ S a b, ferryUpper k U S a b →
      Real.sqrt k * |tideUsed k U M S - tideMiss S*M| ≤ ε*2^k*M ∧
      7/16*(Real.sqrt k*tideMiss S*M)-ε*2^k*M ≤ Real.sqrt k*tideScore k U M S ∧
      Real.sqrt k*tideScore k U M S ≤ 62*(Real.sqrt k*tideMiss S*M)+ε*2^k*M := by
  obtain ⟨k₀,D,_,p⟩ := apart_signed he
  refine ⟨max k₀ (max (2^64) (((2*D)^4)^3)),?_⟩
  intro k U M hk hl hu hm
  obtain ⟨hk',hq⟩ := max_le_iff.mp hk
  obtain ⟨ht,hb⟩ := max_le_iff.mp hq
  obtain ⟨hs,hd⟩ := tide_calendar hl hu hm ht hb
  exact p k U M hk' hs hd

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

/-- The restarted survivor count includes both endpoints on the remaining clock. -/
def tideZ (k M v : ℕ) :=
  restartAt k M v ≤ k^100 ∧
    ∀ j ≤ M-waitTime k M v, 15 < T^[j] (restartAt k M v)

lemma tide_no_survivor (hk : 0 < k)
    (hj : j ≤ M) (hj' : T^[j] v = 1) : ¬ tideZ k M v := by
  intro g
  have ht : T^[j] v < k^100+1 := by
    rw [hj']
    have : 0 < k^100 := by positivity
    omega
  have hb : waitTime k M v ≤ j := lag_short ht
  have h := g.2 (j-waitTime k M v) (Nat.sub_le_sub_right hj _)
  rw [restartAt,← Function.iterate_add_apply,Nat.sub_add_cancel hb,hj'] at h
  omega

lemma tide_survival (w : BottomTime h l)
    (low : 2^h ≤ k^100) (p : 150*U ≤ M/2) (m : 150*U+l ≤ M)
    (e : DropsBelow (2^U) i x y) (hx : 0 < x) (g : ¬ tideDelay h U x) :
    tideZ k M y ↔ ¬One x := by
  have hy : 0 < y := e.1 ▸ shortcutIterate_pos hx i
  have h1 : One y ↔ One x := by rw [← e.1,← one_after]
  constructor
  · intro z b
    obtain ⟨j,hj,hj'⟩ := tide_return w e b g
    have hk : 0 < k := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,zero_pow (by decide : 100 ≠ 0)] at low
      exact low.not_gt (by positivity)
    exact tide_no_survivor hk (hj.trans m) hj' z
  intro z
  obtain ⟨j,hj,hj'⟩ := tide_not e g
  refine ⟨(wait_enough low (hj.trans p) hj').2,?_⟩
  intro t _
  apply avoids_bottom (shortcutIterate_pos (armed k M hy) _)
  intro b
  exact z (h1.mp ((one_after y _).mpr ((one_after _ _).mpr b)))

noncomputable def tideMistakes (k M : ℕ) (S : Finset ℕ) (b : ℕ → ℕ) :=
  S.filter (fun x => ¬(tideZ k M (b x) ↔ ¬One (3*x+2)))

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

lemma tide_bias_cost (v M : ℕ) : |clockBias v M| ≤ M := by
  have h : (shortcutOddCount M v:ℝ) ≤ M := by exact_mod_cast shortcutOddCount_le M v
  rw [clockBias,abs_le]
  constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) (shortcutOddCount M v)]

lemma tide_bias_cycle (M : ℕ) : |clockBias 1 M| ≤ 1 := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases M with _|_|M
    · exact (tide_bias_cost 1 0).trans (by norm_num)
    · simpa using tide_bias_cost 1 1
    rw [show M+1+1 = 2+M by omega,clockBias_add,show T^[2] 1 = 1 by decide,
      show clockBias 1 2 = 0 by
        rw [clockBias,show shortcutOddCount 2 1 = 1 by decide];norm_num,zero_add]
    exact ih M (by omega)

lemma tide_bias_low (hj : j ≤ M) (hj' : T^[j] v = 1) :
    |clockBias v M| ≤ (j:ℝ)+1 := by
  rw [← Nat.add_sub_of_le hj,clockBias_add,hj']
  exact (abs_add_le ..).trans (add_le_add (tide_bias_cost ..) (tide_bias_cycle ..))

lemma tide_bias_high (hv : 0 < v) (hu : v < 2^U) (e : ¬One v) (p : 150*U ≤ M/2) :
    (M:ℝ)^2/36 ≤ (clockBias v M)^2 := by
  have hh (t) (_ : t < M) := avoids_bottom (shortcutIterate_pos hv t) (mt (one_after ..).mpr e)
  have hc : 3*(M:ℝ) ≤ 5*shortcutOddCount M v + 3*U := by
    exact_mod_cast cubic_bias hv hu.le hh
  have h : 36*(U:ℝ) ≤ M := by exact_mod_cast (show 36*U ≤ M by omega)
  have hl : (M:ℝ)/6 ≤ clockBias v M := by rw [clockBias]; linarith only [h,hc]
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) hl 2)

lemma tide_bias_upper (w : BottomTime h l)
    (m : 150*U+l ≤ M) (e : DropsBelow (2^U) i x y) (g : ¬ tideDelay h U x) :
    (clockBias y M)^2 ≤ (M:ℝ)^2*missingBit x + M*(150*U + (l:ℝ) + 1) := by
  have ht := tide_bias_cost y M
  rw [← sq_abs,sq,missingBit]
  split
  · rename_i hx
    obtain ⟨j,hj,hj'⟩ := tide_return w e hx g
    have hu : (j:ℝ) ≤ 150*U + (l:ℝ) := by exact_mod_cast hj
    have hv := (tide_bias_low (hj.trans m) hj').trans (add_le_add_left hu 1)
    rw [mul_zero,zero_add]
    exact mul_le_mul ht hv (abs_nonneg _) (Nat.cast_nonneg _)
  rw [mul_one,sq]
  exact (mul_le_mul ht ht (abs_nonneg _) (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

/-- Simultaneous budget for the exceptional cases and the per-row
time allowance when estimating survivors and the original moment. -/
lemma tide_funds (he : 0 < ε) :
    ∃ k₀ h l : ℕ, BottomTime h l ∧
    ∀ k U M : ℕ, k₀ ≤ k → U^4 ≤ k → k < (U+1)^4 → k ≤ M^3 →
      2^h ≤ k^100 ∧ 150*U ≤ M/2 ∧ 150*U+l ≤ M ∧
      ∀ S a b, ferryUpper k U S a b →
        Real.sqrt k * (tideBad S U h).card ≤ ε/2*2^k ∧
        Real.sqrt k * S.card * (150*U+(l:ℝ)+1) ≤ ε/2*2^k*M := by
  obtain ⟨C,hC,p⟩ := tide_rows
  obtain ⟨h,q,b⟩ := tide_discard (half_pos he)
  obtain ⟨l,w⟩ := finite_bottom h
  obtain ⟨D,hD,f⟩ := tide_price l hC (half_pos he)
  let d := D+l
  refine ⟨max q (max (2^h) (max (2^64) (((2*d)^4)^3))),h,l,w,?_⟩
  intro k U M hk hl hu hm
  obtain ⟨hq,hk'⟩ := max_le_iff.mp hk
  obtain ⟨ht,hk''⟩ := max_le_iff.mp hk'
  obtain ⟨hv,hb⟩ := max_le_iff.mp hk''
  obtain ⟨hs,hd⟩ := tide_calendar hl hu hm hv hb
  have hh : D*(U+1) ≤ M := (Nat.mul_le_mul_right _ (show D ≤ d by unfold d;omega)).trans hd
  obtain ⟨hr,hp⟩ := f U M hh
  have hn : 150*U+l ≤ M := by
    have := (Nat.mul_le_mul_right (U+1) (show 150+l ≤ d by unfold d;omega)).trans hd
    rw [add_mul,mul_add,mul_add] at this
    nlinarith
  refine ⟨ht.trans (Nat.le_self_pow (by decide : 100 ≠ 0) k),hr,hn,?_⟩
  intro S a₁ a₂ e
  have ha := (ferry_upper_sample e).1.2.1
  have hS := p k U (by omega) hs S e.1 ha
  refine ⟨b k U hq hs S e.1 ha,?_⟩
  have ha' : 150*(U:ℝ)+l+1 ≤ 150*U+l+63 := by linarith
  refine (mul_le_mul hS ha' (by positivity) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq (by ring))

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

noncomputable def tideMoment (M : ℕ) (S : Finset ℕ) (b : ℕ → ℕ) :=
  ∑ x ∈ S, (clockBias (b x) M)^2

lemma tide_moment_low (e : ferryUpper k U S a₁ a₂) (p : 150*U ≤ M/2) :
    (M:ℝ)^2/36 * tideMiss S ≤ tideMoment M S a₂ := by
  rw [tideMiss,mul_sum]
  refine sum_le_sum (fun x hx => ?_)
  obtain ⟨_,_,j,_,_,bj,_⟩ := e.2 x hx
  rw [missingBit]
  split
  · rw [mul_zero];exact sq_nonneg _
  rename_i g
  rw [mul_one]
  have hv : 0 < a₂ x := bj.1 ▸ shortcutIterate_pos (show 0 < 3*x+2 by omega) j
  refine tide_bias_high hv bj.2.1 ?_ p
  rw [← bj.1,← one_after]
  exact g

lemma tide_moment_high (w : BottomTime h l)
    (m : 150*U+l ≤ M) (e : ferryUpper k U S a₁ a₂) :
    tideMoment M S a₂ ≤ (M:ℝ)^2*tideMiss S +
      S.card*(M*(150*U+(l:ℝ)+1)) + (tideBad S U h).card*M^2 := by
  let V : ℝ := M*(150*U+(l:ℝ)+1)
  have b : 0 ≤ V := by unfold V;positivity
  refine (sum_le_sum (g:=fun x =>
    (M:ℝ)^2*missingBit (3*x+2) + V + if tideDelay h U (3*x+2) then (M:ℝ)^2 else 0)
    (fun x hx => ?_)).trans_eq ?_
  · split
    · have hq := pow_le_pow_left₀ (abs_nonneg _) (tide_bias_cost (a₂ x) M) 2
      rw [sq_abs] at hq
      exact hq.trans (le_add_of_nonneg_left (add_nonneg
        (mul_nonneg (sq_nonneg _) (bit_unit _).1) b))
    rename_i g
    obtain ⟨_,_,_,_,_,bj,_⟩ := e.2 x hx
    rw [add_zero]
    exact tide_bias_upper w m bj g
  rw [sum_add_distrib,← sum_filter,sum_add_distrib,← mul_sum,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  rfl

end CollatzConjecture.Ceiling.SelectedBlockTime

namespace CollatzConjecture.Ceiling.SelectedBlockTime
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding PrefixLandingLaw ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower WholeOctaveBlocks
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {U P E Q X Y V k D h p l b c : ℕ} {S G : Finset ℕ}
variable {A B C J W : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ}

variable {F : ℕ → Prop} {d ε : ℝ}

variable {q l₀ : ℕ} {a₁ a₂ : ℕ → ℕ}

/-- Z disagrees with the B miss indicator on o(Q) original rows,
and the original moment V/M lies between q/36 and q+o(1), with
q the actual count of B misses divided by Q. No rate asserted. -/
theorem campaign_survivors (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k U M : ℕ, k₀ ≤ k → U^4 ≤ k → k < (U+1)^4 → k ≤ M^3 →
    ∀ S a b, ferryUpper k U S a b →
      Real.sqrt k * (tideMistakes k M S b).card ≤ ε*2^k ∧
      (M:ℝ)^2/36 * tideMiss S ≤ tideMoment M S b ∧
      Real.sqrt k * tideMoment M S b ≤ (M:ℝ)^2 * (Real.sqrt k * tideMiss S+ε*2^k) := by
  obtain ⟨k₀,h,l,w,p⟩ := tide_funds he
  refine ⟨k₀,?_⟩
  intro k U M hk hl hu hm S a₁ a₂ e
  obtain ⟨low,hr,hn,hp⟩ := p k U M hk hl hu hm
  obtain ⟨hb,hS⟩ := hp S a₁ a₂ e
  refine ⟨?_,tide_moment_low e hr,?_⟩
  · have hs : tideMistakes k M S a₂ ⊆ tideBad S U h := by
      intro x hx
      obtain ⟨ex,g⟩ := mem_filter.mp hx
      obtain ⟨_,_,_,_,_,bj,_⟩ := e.2 x ex
      refine mem_filter.mpr ⟨ex,?_⟩
      by_contra v
      exact g (tide_survival w low hr hn bj (by omega) v)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs))
      (Real.sqrt_nonneg _)).trans (hb.trans (by gcongr; exact half_le_self he.le))
  refine (mul_le_mul_of_nonneg_left (tide_moment_high w hn e) (Real.sqrt_nonneg _)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hb (sq_nonneg (M:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg M)
  linarith only [h₁,h₂]

end CollatzConjecture.Ceiling.SelectedBlockTime
