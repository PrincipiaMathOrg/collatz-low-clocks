import Collatz.Community.Ledger.ArbitraryVisitorPrices
import Collatz.Community.Ledger.FirstHardTail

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
How costly is restoring all callers of a sparse landing set?

For Anton Shakov, Alfred Rossi and Matthew Hart in the community
contraction and induction discussion. Combines Eric Hou's short record
estimate records_charge with the uniform tilted maximum bound, the
hard-date transfer, and ArbitraryVisitorPrices. No pair law, limiting
label distribution or upper bound on the height of an excursion.

Fix n positive and H >= 2^(150 n), and consider starts H through N.
* warp_sparse_entry. Count starts whose first entrance below H lands
  in A in [H/2,H), including every never-entrance. The count is at most
  C N ((n+1)^3 card(A)/H + 2^(-5 n)), uniformly over N.
* warp_sparse_list. The same estimate holds for hitting an arbitrary
  list A before the first fall below H, at any date.
* warp_quadratic_visitors. Set B=2^R and H=2^(R+d) for positive d with
  150 d <= R. Meeting a visitor from below B before the first fall below
  H costs at most C N (d+1)^3 2^(-2 d) callers, with no deadline on
  either clock. This sharpens the exponent 10/7 in ArbitraryVisitorPrices.

Stop just before landing. Take a maximum of the tilted inverse scale
through this time. The reciprocal cost restores every start at that
maximum. Up to 150 n remaining steps the short record estimate applies
in only 150 n+1 possible octaves. Otherwise the absence of a better
tilted maximum forces an unlikely number of odds. A first hard date
gives the same estimate up to a factor four on nonentrances.

The result gives an upper for sampled callers. Descent at a particular
least failure remains open.
-/

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Sites in the indicated octave which reach a chosen endpoint
by at most D final steps, with a strict record at the endpoint. -/
noncomputable def warpEarly (A : Finset ℕ) (D r : ℕ) :=
  (Ico (2^r) (2*2^r)).filter fun u => ∃ t ≤ D, ∃ y ∈ A, RecordAt t u y

/-- A tilted maximum that is followed by a long flat segment.
Keep the length condition in the set so even empty rows are harmless. -/
noncomputable def warpTardy (m r : ℕ) :=
  (Ico (2^r) (2*2^r)).filter fun u =>
    150*m ≤ r ∧ 93*m < shortcutOddCount (150*m) u

/-- Return from the selected sites to the original sample, summing
the reciprocal record bound rather than counting a site just once. -/
noncomputable def warpRestore (N : ℕ) (A : Finset ℕ) :=
  A.biUnion (warpCallers N)

lemma warp_restore_octave (b : ∀ N y : ℕ, 0 < y →
      ((warpCallers N y).card:ℝ)*y ≤ X*N)
    (a : A ⊆ Ico (2^r) (2*2^r)) (N : ℕ) :
    ((warpRestore N A).card:ℝ) * 2^r ≤ A.card*(X*N) := by
  have v (y : ℕ) (e : y ∈ A) :
      ((warpCallers N y).card:ℝ)*2^r ≤ X*N := by
    have d := (mem_Ico.mp (a e)).1
    have t : (2:ℝ)^r ≤ y := by exact_mod_cast d
    exact (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)).trans
      (b N y ((by positivity : 0 < (2:ℕ)^r).trans_le d))
  refine le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=A) (t:=warpCallers N))) (by positivity)) ?_
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum v).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

lemma warp_early_octave (e : 0 < X) (b : ∀ N y : ℕ, 0 < y →
      ((warpCallers N y).card:ℝ)*y ≤ X*N)
    (a : ∀ y ∈ A, 0 < y) (D r N : ℕ) :
    ((warpRestore N (warpEarly A D r)).card:ℝ) ≤
      6*((D:ℝ)+1)^2*targetFee A*(X*N) := by
  have p := records_charge (S:=warpEarly A D r) (D:=D) (filter_subset _ _) a
    (fun _ q => (mem_filter.mp q).2)
  push_cast at p
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^r)
  refine (warp_restore_octave b (filter_subset _ _) N).trans ?_
  exact (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ X*N)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma warp_tardy_size (m r : ℕ) :
    ((warpTardy m r).card:ℝ) * 2^(6*m) ≤ 2*2^r := by
  rcases (warpTardy m r).eq_empty_or_nonempty with h|⟨u,h⟩
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have v := (mem_filter.mp h).2.1
  have b : warpTardy m r ⊆ range (2^(150*m)*2^(r+1-150*m)) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega),pow_succ']
    intro x g
    exact mem_range.mpr (mem_Ico.mp (mem_filter.mp g).1).2
  have f := rare_150 b (fun _ q => (mem_filter.mp q).2.2)
  push_cast at f
  rwa [← pow_add,Nat.add_sub_of_le (by omega),pow_succ'] at f

lemma warp_tardy_octave (e : 0 < X) (b : ∀ N y : ℕ, 0 < y →
      ((warpCallers N y).card:ℝ)*y ≤ X*N) (m r N : ℕ) :
    ((warpRestore N (warpTardy m r)).card:ℝ)*2^(6*m) ≤ 2*(X*N) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^r)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right
    (warp_restore_octave b (filter_subset _ _) N) (by positivity : 0 ≤ (2:ℝ)^(6*m))).trans ?_
  rw [mul_right_comm _ (X*N)]
  exact (mul_le_mul_of_nonneg_right (warp_tardy_size m r)
    (by positivity : 0 ≤ X*N)).trans_eq (by ring)

set_option maxRecDepth 4096 in
lemma warp_tardy_odds (l : 0 < m) (q : warpWeight warpSlow u (150*m) ≤ 4) :
    93*m < shortcutOddCount (150*m) u := by
  have h : 4*(3:ℝ)^(93*m) < (2*warpSlow)^(150*m) := by
    have e : 4*(3:ℝ)^93 < (2*warpSlow)^150 := by norm_num [warpSlow]
    rw [pow_mul,pow_mul]
    apply lt_of_le_of_lt _ (pow_lt_pow_left₀ e (by positivity) l.ne')
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) l) (by positivity)
  rw [warpWeight,coutilR,← mul_div_assoc,div_le_iff₀ (by positivity)] at q
  rw [mul_pow, mul_comm _ (warpSlow ^ _)] at h
  have f := lt_of_lt_of_le h q
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<3)).mp
    (lt_of_mul_lt_mul_left f (by norm_num))

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def warpEarlySet (A : Finset ℕ) (D N H : ℕ) :=
  (range (D+1)).biUnion fun i => warpRestore N (warpEarly A D (Nat.log 2 H+i))

noncomputable def warpTardySet (m N H : ℕ) :=
  (range (150*(m+1)+1)).biUnion fun i => warpRestore N (warpTardy m (Nat.log 2 H+i))

lemma warp_early_set (e : 0 < X) (b : ∀ N y : ℕ, 0 < y →
      ((warpCallers N y).card:ℝ)*y ≤ X*N)
    (a : ∀ y ∈ A, 0 < y) (D N H : ℕ) :
    ((warpEarlySet A D N H).card:ℝ) ≤
      6*((D:ℝ)+1)^3*targetFee A*(X*N) := by
  unfold warpEarlySet
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i _ => warp_early_octave e b a D (Nat.log 2 H+i) N)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  ring

lemma warp_tardy_set (e : 0 < X) (b : ∀ N y : ℕ, 0 < y →
      ((warpCallers N y).card:ℝ)*y ≤ X*N) (m N H : ℕ) :
    ((warpTardySet m N H).card:ℝ)*2^(5*m) ≤ 302*(X*N) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^m)
  rw [mul_assoc, ← pow_add,show 5*m+m=6*m by omega]
  unfold warpTardySet
  refine le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le) (by positivity)) ?_
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum (fun i _ => warp_tardy_octave e b m (Nat.log 2 H+i) N)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  have v : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self (n:=m)
  have g : (150*((m:ℝ)+1)+1)*2 ≤ 302*2^m := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ X*N)]

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma warp_tardy_sum (e : 0 < X) (b : ∀ N y : ℕ, 0 < y →
      ((warpCallers N y).card:ℝ)*y ≤ X*N) (n N H L : ℕ) :
    (((range L).biUnion fun i => warpTardySet (n+i) N H).card:ℝ)*2^(5*n) ≤
      604*(X*N) := by
  have v (i : ℕ) : ((warpTardySet (n+i) N H).card:ℝ)*2^(5*n) ≤
      302*(X*N)*(1/2:ℝ)^i := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      mul_assoc, ← pow_add]
    refine le_trans ?_ (warp_tardy_set e b (n+i) N H)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have f : ∑ i ∈ range L, (1/2:ℝ)^i ≤ 2 := by
    have := geom_sum_mul (1/2:ℝ) L
    linarith only [this,show 0 ≤ (1/2:ℝ)^L by positivity]
  refine le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le) (by positivity)) ?_
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum (fun i _ => v i)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 302*(X*N))).trans_eq (by ring)

lemma warp_tardy_cover (p : 0 < n) (h : H ≤ u) (l : 2^(150*n) ≤ H)
    (a : x ∈ Icc 1 N) (b : CoutilVisit warpSlow u x)
    (q : ∀ j < Nat.log 2 u - Nat.log 2 H, warpWeight warpSlow u j ≤ 4)
    (d : warpWeight warpSlow u (150*n) ≤ 4) :
    ∃ m ≥ n, x ∈ warpTardySet m N H := by
  let i := Nat.log 2 u - Nat.log 2 H
  let m := max n ((i-1)/150)
  have r : 0 < H := (by positivity : 0 < (2:ℕ)^(150*n)).trans_le l
  have g : Nat.log 2 H ≤ Nat.log 2 u := Nat.log_mono_right h
  have t : Nat.log 2 H+i= Nat.log 2 u := Nat.add_sub_of_le g
  have c := Nat.le_log_of_pow_le (by decide : 1 < 2) l
  have w : 150*m ≤ Nat.log 2 u := by unfold m; omega
  have z : warpWeight warpSlow u (150*m) ≤ 4 := by
    rcases le_total n ((i-1)/150) with k|k
    · apply q
      unfold m i
      omega
    rwa [show m=n from max_eq_left k]
  have F : n ≤ m := le_max_left ..
  refine ⟨m,F,mem_biUnion.mpr ⟨i,mem_range.mpr (by unfold m; omega),?_⟩⟩
  rw [t]
  have y : u < 2*2^(Nat.log 2 u) := by
    simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_Ico.mpr
    ⟨Nat.pow_log_le_self _ (r.trans_le h).ne',y⟩,w,
      warp_tardy_odds (p.trans_le F) z⟩,mem_filter.mpr ⟨a,b⟩⟩

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma warp_log_drop (q : 0 < H) (h : H ≤ u) (d : T^[t] u < H) :
    Nat.log 2 u - Nat.log 2 H ≤ t := by
  have b : u < 2^(t+(Nat.log 2 H+1)) := calc
    _ ≤ 3^NeighbourSlopeWalk.odds t u * u := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2^t*T^[t] u := (shortcut_affine_bounds u t).1
    _ < _ := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left (d.trans (Nat.lt_pow_succ_log_self (by decide) H))
        (by positivity)
  have := Nat.log_lt_of_lt_pow (q.trans_le h).ne' b
  omega

lemma warp_early_cover (p : 0 < H) (h : H ≤ u)
    (a : x ∈ Icc 1 N) (b : CoutilVisit warpSlow u x)
    (q : T^[t] u < H) (s : RecordAt t u (T^[t] u))
    (d : t ≤ D) (w : T^[t] u ∈ A) :
    x ∈ warpEarlySet A D N H := by
  let i := Nat.log 2 u - Nat.log 2 H
  have g : Nat.log 2 H ≤ Nat.log 2 u := Nat.log_mono_right h
  have l : i ≤ D := (warp_log_drop p h q).trans d
  refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩
  rw [show Nat.log 2 H+i= Nat.log 2 u from Nat.add_sub_of_le g]
  have z : u < 2*2^(Nat.log 2 u) := by
    simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_Ico.mpr
    ⟨Nat.pow_log_le_self _ (p.trans_le h).ne',z⟩, t,d,_,w,s⟩,mem_filter.mpr ⟨a,b⟩⟩

lemma warp_tardy_miss (p : 0 < n) (l : 2^(150*n) ≤ H)
    (a : x ∈ Icc 1 N) (h : ∀ t : ℕ, H ≤ T^[t] x) :
    ∃ m ≥ n, x ∈ warpTardySet m N H := by
  obtain ⟨t,_,e⟩ := warp_first_exists (Nat.lt_two_pow_self (n:=x))
  obtain ⟨u,r,b,w⟩ := e.lift warpSlow_ok.pos warpSlow_ok.short.le
  have g := (h t).trans r
  refine warp_tardy_cover p g l a b ?_ (w _ (l.trans g))
  intro j d
  apply w
  exact (Nat.le_log_iff_pow_le (by decide) (lt_of_lt_of_le (by positivity) (l.trans g)).ne').mp (by omega)

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Split at a tilted maximum just before landing. The last part
has an ordinary strict record at its end, irrespective of how
slowly it moved in the middle. Nonentrances use the hard-date lift. -/
theorem warp_entry_cover (p : 0 < n) (l : 2^(150*n) ≤ H) (a : x ∈ Icc 1 N)
    (u : H ≤ x) (q : SelectedBelow H A x) :
    x ∈ warpEarlySet A (150*n) N H ∨ ∃ m ≥ n, x ∈ warpTardySet m N H := by
  by_cases v : ∃ t : ℕ, T^[t] x < H
  swap
  · push Not at v
    exact Or.inr (warp_tardy_miss p l a v)
  let t := Nat.find v
  have g : T^[t] x < H := Nat.find_spec v
  have f (i) (k : i < t) : H ≤ T^[i] x := not_lt.mp (Nat.find_min v k)
  have z : 0 < t := by
    by_contra! e
    rw [show t=0 by omega,Function.iterate_zero_apply] at g
    omega
  obtain ⟨i,o,r,b⟩ := warp_peak_exists warpSlow_ok.pos x (t-1)
  have j := f i (by omega)
  have h : CoutilVisit warpSlow (T^[i] x) x := ⟨i,rfl,r⟩
  have e : T^[t-i] (T^[i] x) = T^[t] x := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
  have g₁ : T^[t-i] (T^[i] x) < H := by rwa [e]
  have z₁ : 0 < H := lt_of_lt_of_le (by positivity) l
  rcases le_or_gt (t-i) (150*n) with d|d
  · left
    refine warp_early_cover z₁ j a h g₁ ⟨rfl,?_⟩ d ?_
    · intro s m
      conv_rhs => rw [← Function.iterate_add_apply]
      exact g₁.trans_le (f (s+i) (by omega))
    rw [e]
    exact q t _ ⟨rfl,g,f⟩
  right
  have y := warp_log_drop z₁ j g₁
  refine warp_tardy_cover p j l a h ?_ ((b (150*n) (by omega)).trans (by norm_num))
  exact fun _ e => (b _ (by omega)).trans (by norm_num)

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

theorem warp_entry_fee :
    ∃ B : ℝ, 0 < B ∧ ∀ H n N : ℕ, 0 < n → 2^(150*n) ≤ H →
      ∀ A : Finset ℕ, (∀ y ∈ A, 0 < y) → ∀ S : Finset ℕ, S ⊆ Icc 1 N →
        (∀ x ∈ S, H ≤ x ∧ SelectedBelow H A x) →
        (S.card:ℝ) ≤ B*N*((150*n+1:ℝ)^3 * targetFee A + 1/2^(5*n)) := by
  obtain ⟨B,h,b⟩ := warpCallers_bound
  refine ⟨604*B,by positivity,?_⟩
  intro H n N p l A a S u q
  have f : ∀ᶠ L : ℕ in atTop, ∀ x ∈ S, x ∈ warpEarlySet A (150*n) N H ∨
      ∃ i < L, x ∈ warpTardySet (n+i) N H := by
    refine (eventually_all_finset S).mpr ?_
    intro x e
    rcases warp_entry_cover p l (u e) (q x e).1 (q x e).2 with g|⟨m,v,g⟩
    · exact Eventually.of_forall fun _ => .inl g
    filter_upwards [eventually_gt_atTop (m-n)] with L w
    exact .inr ⟨m-n,w,by rwa [Nat.add_sub_of_le v]⟩
  obtain ⟨L,g⟩ := f.exists
  let U := (range L).biUnion fun i => warpTardySet (n+i) N H
  have v : S ⊆ warpEarlySet A (150*n) N H ∪ U := by
    intro x e
    rcases g x e with d|⟨i,r,t⟩
    · exact mem_union_left _ d
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr r,t⟩)
  have w : (U.card:ℝ) ≤ 604*(B*N)/2^(5*n) :=
    (le_div_iff₀ (by positivity)).mpr (warp_tardy_sum h b n N H L)
  have G := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card v).trans (card_union_le ..))
  rw [Nat.cast_add] at G
  refine G.trans ((add_le_add (warp_early_set h b a _ N H) w).trans ?_)
  push_cast
  have := targetFee_nn (B:=A)
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ (150*(n:ℝ)+1)^3*targetFee A*(B*N) by positivity]

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma warp_fee_ceiling (p : 0 < H) (q : ∀ y ∈ A, H ≤ 2*y) :
    targetFee A ≤ 2*(A.card:ℝ)/H := by
  have b (y : ℕ) (u : y ∈ A) : (1:ℝ)/y ≤ 2/(H:ℝ) := by
    have d := q y u
    have e : 0 < y := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast d
  refine (sum_le_sum b).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

/-- Selection of an arbitrary landing set at any height. Every path
which never enters below H is charged, with no deadline and no ceiling
on the excursion above H. -/
theorem warp_sparse_entry :
    ∃ B : ℝ, 0 < B ∧ ∀ H n N : ℕ, 0 < n → 2^(150*n) ≤ H →
      ∀ A : Finset ℕ, (∀ y ∈ A, H ≤ 2*y) → ∀ S : Finset ℕ, S ⊆ Icc 1 N →
        (∀ x ∈ S, H ≤ x ∧ SelectedBelow H A x) →
        (S.card:ℝ) ≤ B*N*(((n:ℝ)+1)^3*A.card/H + 1/2^(5*n)) := by
  obtain ⟨B,h,b⟩ := warp_entry_fee
  refine ⟨6750000*B,by positivity,?_⟩
  intro H n N p l A a S u q
  have v := lt_of_lt_of_le (by positivity) l
  have m : ∀ y ∈ A, 0 < y := by
    intro y e
    have := a y e
    omega
  refine (b H n N p l A m S u q).trans ?_
  have t : 150*(n:ℝ)+1 ≤ 150*(n+1:ℝ) := by linarith
  have g : (150*(n:ℝ)+1)^3*targetFee A ≤
      (150*(n+1:ℝ))^3*(2*(A.card:ℝ)/H) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) t _) (warp_fee_ceiling v a)
      (targetFee_nn A) (by positivity)
  have f : (1:ℝ)/2^(5*n) ≤ 6750000*(1/2^(5*n)) :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (add_le_add g f) (by positivity : 0 ≤ B*N)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- The quadratic discount survives restoration of the original
callers up to a cubic in the number of bits saved. The visitor can
take any number of steps. The first meeting can be arbitrarily late. -/
theorem warp_quadratic_visitors :
    ∃ B : ℝ, 0 < B ∧ ∀ (R d N : ℕ), 0 < d → 150*d ≤ R →
      ∀ S : Finset ℕ, S ⊆ Icc 1 N →
        (∀ x ∈ S, warpLowPrice (2^(R+d)) (2^R-1) x) →
        (S.card:ℝ)*2^(2*d) ≤ B*N*((d:ℝ)+1)^3 := by
  obtain ⟨B,h,b⟩ := warp_sparse_entry
  refine ⟨B*6296,by positivity,?_⟩
  intro R d N p v S u q
  let H := 2^(R+d)
  let A := lowerMarks H (warpAdmits (2^R-1))
  have a : ∀ y ∈ A, H ≤ 2*y := fun _ e => (mem_filter.mp e).2.1
  have g : (A.card:ℝ)*2^(2*d) ≤ 6295*2^(R+d) :=
    warp_visitor_image p v a (fun _ z => mem_range.mp (mem_filter.mp z).1)
      (fun _ z => (mem_filter.mp z).2.2)
  have f : ∀ x ∈ S, H ≤ x ∧ SelectedBelow H A x := by
    intro x e
    obtain ⟨i,l,_⟩ := q x e
    exact ⟨l 0 (Nat.zero_le _),(q x e).gate.2⟩
  have w : 2^(150*d) ≤ H := Nat.pow_le_pow_right (by decide) (by omega)
  have r : (A.card:ℝ)*2^(2*d)/H ≤ 6295 := by
    rw [div_le_iff₀ (by unfold H; positivity)]
    unfold H
    push_cast
    exact g
  have j : ((1:ℝ)/2^(5*d))*2^(2*d) ≤ ((d:ℝ)+1)^3 := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity)).trans (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d]))
  refine (mul_le_mul_of_nonneg_right (b H d N p w A a S u f) (by positivity)).trans ?_
  rw [mul_assoc,add_mul,div_mul_eq_mul_div,mul_assoc _ (A.card:ℝ),mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ ((d:ℝ)+1)^3)) j)
      (by positivity : 0 ≤ B*N)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SparseLandingWeights

namespace CollatzConjecture.Ceiling.SparseLandingWeights
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices FirstHardTail TiltedRecordUpper PassageCount UniformPassagePower FirstEntranceSquare ComponentContrast SquareRootClock
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Reach an arbitrary list A before falling below H. -/
def warpListHit (H : ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∃ i : ℕ, T^[i] x ∈ A ∧ ∀ j ≤ i, H ≤ T^[j] x

noncomputable def warpLanding (H u : ℕ) :=
  if g : ∃ t : ℕ, T^[t] u < H then T^[Nat.find g] u else 0

lemma warp_landing_eq (v : DropsBelow H t x y) : warpLanding H x = y := by
  have p : ∃ j, T^[j] x < H := ⟨t,by rw [v.1]; exact v.2.1⟩
  have f : Nat.find p = t := by
    refine le_antisymm (Nat.find_min' p (by rw [v.1]; exact v.2.1)) ?_
    exact le_of_not_gt fun h => (Nat.find_spec p).not_ge (v.2.2 _ h)
  rw [warpLanding,dite_eq_left p,f,v.1]

lemma warp_after_drop (v : DropsBelow H t x y) (a : i ≤ t) :
    DropsBelow H (t-i) (T^[i] x) y :=
  ⟨by rw [← Function.iterate_add_apply,Nat.sub_add_cancel a,v.1],v.2.1,
    fun j b => by rw [← Function.iterate_add_apply]; exact v.2.2 _ (by omega)⟩

lemma warpListHit.select (q : warpListHit H A x) :
    H ≤ x ∧ SelectedBelow H ((A.image (warpLanding H)).filter (fun y => H ≤ 2*y)) x := by
  obtain ⟨i,u,v⟩ := q
  have h : H ≤ x := v 0 (Nat.zero_le _)
  refine ⟨h,?_⟩
  intro t y z
  have b : i < t := by
    by_contra! a
    have := v t a
    rw [z.1] at this
    exact z.2.1.not_ge this
  exact mem_filter.mpr ⟨mem_image.mpr
    ⟨_,u,warp_landing_eq (warp_after_drop z b.le)⟩,z.half h⟩

/-- Arbitrary target list, reached at any date before the first
strict crossing below H. Targets may be much higher than all starts. -/
theorem warp_sparse_list :
    ∃ B : ℝ, 0 < B ∧ ∀ H n N : ℕ, 0 < n → 2^(150*n) ≤ H →
      ∀ A S : Finset ℕ, S ⊆ Icc 1 N → (∀ x ∈ S, warpListHit H A x) →
        (S.card:ℝ) ≤ B*N*(((n:ℝ)+1)^3*A.card/H + 1/2^(5*n)) := by
  obtain ⟨B,h,b⟩ := warp_sparse_entry
  refine ⟨B,h,?_⟩
  intro H n N p l A S u q
  let U := (A.image (warpLanding H)).filter fun y => H ≤ 2*y
  have d : U.card ≤ A.card := (card_filter_le ..).trans card_image_le
  refine (b H n N p l U (fun _ e => (mem_filter.mp e).2)
    S u fun _ e => (q _ e).select).trans ?_
  gcongr

end CollatzConjecture.Ceiling.SparseLandingWeights
