import Collatz.Community.Ledger.FirstContactSampling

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
# Summable 19/20 powers and convergence for the parent balance

Continue FirstContactSampling, the common-set score in CommonOrbitPower
and the magnet test from LocalVisitTests. Use the cap interpolation of
the deletion-price argument, reproduced for arbitrary finite sets.

For the ordinary graph let b(z) be the density of starts ever visiting z,
including the initial vertex. Write w(z) for b(z)^2 less the sum of b^2
over all ordinary parents. Define the empirical version w_N likewise.

* poplar_rank and poplar_all. For j positive keep at most
  288000*j^2*524272^j vertices for either the limiting series or ANY
  empirical series. The omitted absolute sum is O(2^(-j)). For sample
  sizes below 2^(20j), starts need no landing to reach a seed.
* poplar_cap and poplar_true. At U=1048560, the sum of the entries
  capped in absolute value at U^(-j) is O(2^(-j)). This uses the
  strict inequalities 2*524272 < U < 2^20.
* poplar_empirical and poplar_power. The 19/20 powers of |w_N|
  have uniformly bounded sum. The same holds for |w|.
* aspen_converges. The sum over all targets of |w_N(z)-w(z)|^(19/20)
  tends to zero. Use the full CommonLaw to get uniform convergence of
  individual charges. If the maximum error is at most U^(-j), rescale
  the cap inequality and gain a factor (U^(1/20)/2)^j.

No bound on the height of the retained vertices or on the sample size
needed to achieve a prescribed accuracy. The magnet sign is open.
-/

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


def PoplarCovers (S Z : Finset ℕ) :=
  ∀ s ∈ commonRows S, ∀ z, delta s z ≠ 0 → z ∈ Z

lemma poplar_list (S : Finset ℕ) :
    ∃ Z : Finset ℕ, Z.card ≤ 4*S.card ∧ PoplarCovers S Z := by
  let G := commonRows S
  have a : ∀ s ∈ G, ∃ Z : Finset ℕ, Z.card ≤ 2 ∧ ∀ z, delta s z ≠ 0 → z ∈ Z := by
    intro s u
    obtain ⟨p,_,rfl⟩ := mem_image.mp u
    exact sparse_charges p.1 p.2
  choose! Z c d using a
  refine ⟨G.biUnion Z,?_,fun s g z t => mem_biUnion.mpr ⟨s,g,d s g z t⟩⟩
  refine (card_biUnion_le.trans (sum_le_sum c)).trans ?_
  have h : G.card ≤ 2*S.card := commonRows_size _
  rw [sum_const,smul_eq_mul]
  omega

lemma poplar_omitted (p : PoplarCovers S G) (J : Finset ℕ) (N : ℕ) :
    (∑ z ∈ J \ G, |targetBalance (densitiesAt N) z|) ≤ 2*observation N (HazelAbsent S) := by
  rw [← sum_congr rfl (s₁:=J \ G) (fun z _ => mean_absolute N z),
    ← mean_sum N _ (fun z s => |delta s z|), ← mean_event, ← mean_scale]
  apply mean_mono
  intro x y
  by_cases q : HazelAbsent S (Common x y)
  · rw [flag_yes q,mul_one]
    exact (selected_le ..).trans (points_upper ..)
  rw [flag_no q,mul_zero]
  apply le_of_eq
  apply sum_eq_zero
  intro z a
  rw [abs_eq_zero]
  by_contra v
  have e : z ∈ Common x y := by by_contra h; exact v (delta_absent h)
  exact q ⟨⟨z,e⟩,fun h => (mem_sdiff.mp a).2 (p _ h z v)⟩

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


def PoplarRank (f : ℕ → ℝ) (j : ℕ) (B : ℝ) :=
  ∃ S : Finset ℕ, S.card ≤ 288000*j^2*524272^j ∧
    ∀ J : Finset ℕ, (∑ z ∈ J \ S, |f z|) ≤ B/2^j

theorem poplar_finite :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ N ≥ cragH j,
      PoplarRank (targetBalance (densitiesAt N)) j B := by
  obtain ⟨B,h,g⟩ := hazel_finite
  refine ⟨2*B,by positivity,?_⟩
  intro j u N l
  obtain ⟨S,m,f⟩ := g j u N l
  obtain ⟨G,a,d⟩ := poplar_list S
  refine ⟨G,a.trans ((Nat.mul_le_mul_left 4 m).trans_eq (by ring)),?_⟩
  intro J
  rw [mul_div_assoc]
  exact (poplar_omitted d J N).trans (mul_le_mul_of_nonneg_left f (by norm_num))

/-- The selected support need not have bounded height. -/
theorem poplar_rank {b : ℕ → ℝ} (p : DensityList b) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → PoplarRank (targetBalance b) j B := by
  obtain ⟨μ,v⟩ := common_law
  obtain ⟨B,h,g⟩ := hazel_limit v
  refine ⟨2*B,by positivity,?_⟩
  intro j u
  obtain ⟨S,m,_,f⟩ := g j u
  obtain ⟨G,a,d⟩ := poplar_list S
  refine ⟨G,a.trans ((Nat.mul_le_mul_left 4 m).trans_eq (by ring)),?_⟩
  intro J
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by norm_num))
  have t := tendsto_finsetSum (f:=fun z N => |targetBalance (densitiesAt N) z|)
    (J \ G) (fun z _ => (balance_limit p z).abs)
  exact le_of_tendsto_of_tendsto' t ((v.at_event _).const_mul _) (poplar_omitted d J)

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


lemma poplar_low (l : x < cragH j) (p : MossHit A x z) :
    MossNear (valeSeeds j) (40*j^2) z ∨ ∃ b ∈ valeSeeds j, MossHit A b z := by
  obtain ⟨q,t,rfl,w⟩ := p
  obtain ⟨m,e,g⟩ := moss_seed l
  rcases le_total m t with c|c
  · exact Or.inr ⟨_,g,moss_shift q w c⟩
  refine Or.inl ⟨m-t,by omega,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel c]
  exact g

/-- Below the scale of the landing table there is no need to land.
Each start already reaches a seed in the prescribed number of steps. -/
theorem poplar_small (u : 1 ≤ j) (a : N < cragH j) :
    ∃ S : Finset ℕ, S.card ≤ 72000*j^2*524272^j ∧
        observation N (HazelAbsent S) ≤ 3/2^j := by
  obtain ⟨A,l,V,c,w⟩ := hazel_loss N j
  obtain ⟨S,m,g⟩ := moss_universe A (valeSeeds j) (40*j^2)
  refine ⟨S,m.trans ?_,?_⟩
  · have c : 40*j^2+2 ≤ 42*j^2 := by nlinarith
    refine (Nat.add_le_add (Nat.mul_le_mul c (vale_seeds j)) (Nat.mul_le_mul_left _ l)).trans ?_
    rw [← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [show (3:ℝ)=1+2*1 by norm_num]
  refine hazel_cover (U:=∅) c (by simp) w ?_ (by norm_num)
  intro x r _ z p
  exact g _ _ p (poplar_low (lt_of_le_of_lt (mem_Icc.mp r).2 a) p)

theorem poplar_all :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ N : ℕ,
      PoplarRank (targetBalance (densitiesAt N)) j B := by
  obtain ⟨B,h,g⟩ := poplar_finite
  refine ⟨B+6,by positivity,?_⟩
  intro j u N
  rcases le_or_gt (cragH j) N with a|a
  · obtain ⟨S,b,v⟩ := g j u N a
    exact ⟨S,b,fun J => (v J).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  obtain ⟨S,m,f⟩ := poplar_small u a
  obtain ⟨G,d,t⟩ := poplar_list S
  refine ⟨G,d.trans ((Nat.mul_le_mul_left 4 m).trans_eq (by ring)),?_⟩
  intro J
  refine (poplar_omitted t J N).trans ((mul_le_mul_of_nonneg_left f
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


lemma poplar_mean {g : Set ℕ → ℝ} (p : 0 ≤ B) (h : ∀ x y, g (Common x y) ≤ B) (N : ℕ) :
    mean N g ≤ B := by
  rcases Nat.eq_zero_or_pos N with rfl|e
  · simpa [mean] using p
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)).mpr
  refine (sum_le_sum (s:=square N) (fun u _ => h u.1 u.2)).trans_eq ?_
  simp [square, pow_two,mul_comm B]

theorem poplar_unit (N z : ℕ) :
    |targetBalance (densitiesAt N) z| ≤ 1 := by
  rw [← mean_absolute]
  apply poplar_mean zero_le_one
  intro x y
  rw [abs_le]
  simpa using delta_cut x y {z}

theorem poplar_mass (N : ℕ) (S : Finset ℕ) :
    ∑ z ∈ S, |targetBalance (densitiesAt N) z| ≤ 2 := by
  rw [← sum_congr rfl (s₁:=S) (fun z _ => mean_absolute N z),
    ← mean_sum N _ (fun z s => |delta s z|)]
  exact poplar_mean (by norm_num) (fun x y => (selected_le S x y).trans (points_upper ..)) N

/-- The factor 2^j in the denominator of the error can be preserved
while decreasing the base of the cap scale strictly below 2^20. -/
lemma poplar_slack :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ,
      288000*(j:ℝ)^2*524272^j*(1/(1048560:ℝ)^j) ≤ B/2^j := by
  have v := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 1048560/1048544)
  obtain ⟨B,h⟩ := v.bddAbove_range
  refine ⟨288000*(|B|+1),by positivity,?_⟩
  intro j
  have r : (j:ℝ)^2 / (1048560/1048544)^j ≤ |B|+1 :=
    (h (Set.mem_range_self j)).trans ((le_abs_self _).trans (by linarith))
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 288000))
  rw [div_pow,show (1048544:ℝ)=524272*2 by norm_num,mul_pow]
  exact le_of_eq (by field_simp)

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


def PoplarCap {ι : Type} (f : ι → ℝ) (B : ℝ) :=
  ∀ j : ℕ, ∀ S : Finset ι, (∑ z ∈ S, min (f z) (1/(1048560:ℝ)^j)) ≤ B/2^j

lemma poplar_cut (u : PoplarRank f j B) (v :
    288000*(j:ℝ)^2*524272^j*(1/(1048560:ℝ)^j) ≤ C/2^j) (J : Finset ℕ) :
    (∑ z ∈ J, min |f z| (1/(1048560:ℝ)^j)) ≤ (B+C)/2^j := by
  obtain ⟨S,h,t⟩ := u
  let L := J ∩ S
  have d : J \ L = J \ S := by ext; simp [L]
  have a : (L.card:ℝ) ≤ 288000*(j:ℝ)^2*524272^j := by
    exact_mod_cast (card_le_card (inter_subset_right (s₁:=J) (s₂:=S))).trans h
  rw [← sum_sdiff (show L ⊆ J from inter_subset_left),d,add_div]
  refine add_le_add ((sum_le_sum (fun _ _ => min_le_left ..)).trans (t J))
    ((sum_le_sum (fun _ _ => min_le_right ..)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right a (by positivity)).trans v

theorem poplar_cap :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, PoplarCap (fun z => |targetBalance (densitiesAt N) z|) B := by
  obtain ⟨B,h,g⟩ := poplar_all
  obtain ⟨C,c,q⟩ := poplar_slack
  refine ⟨B+C+2,by positivity,?_⟩
  intro N j S
  rcases Nat.eq_zero_or_pos j with rfl|u
  · rw [pow_zero (2:ℝ),div_one]
    exact (sum_le_sum (fun _ _ => min_le_left ..)).trans ((poplar_mass N S).trans (by linarith))
  exact (poplar_cut (g j u N) (q j) S).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem poplar_true {b : ℕ → ℝ} (p : DensityList b) :
    ∃ B : ℝ, 0 < B ∧ PoplarCap (fun z => |targetBalance b z|) B := by
  obtain ⟨B,h,g⟩ := poplar_cap
  refine ⟨B,h,?_⟩
  intro j S
  have t := tendsto_finsetSum (f:=fun z N =>
      min |targetBalance (densitiesAt N) z| (1/(1048560:ℝ)^j))
    S (fun z _ => (balance_limit p z).abs.min tendsto_const_nhds)
  exact le_of_tendsto' t (fun N => g N j S)

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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

/-- Dominate a power by a finite sum of capped linear tests plus
one residual term, even when the input is zero. -/
lemma poplar_scale {p x U : ℝ} (h : 0 ≤ p) (e : 1 < U) (s : 0 ≤ x) (t : x ≤ 1)
    (n : ℕ) :
    x^p ≤ (∑ l ∈ range n, U*(U/U^p)^l*min x (1/U^l)) + ((U^p)⁻¹)^n := by
  have u : 0 < U := by linarith
  induction n with
  | zero =>
    simpa using Real.rpow_le_rpow s t h
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_or_gt x (1/U^(n+1)) with a|a
    · have f := Real.rpow_le_rpow s a h
      rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul u.le,
        mul_comm _ p,Real.rpow_mul_natCast u.le,← inv_pow] at f
      exact f.trans (le_add_of_nonneg_left (add_nonneg
        (sum_nonneg fun _ _ => by positivity) (by positivity)))
    have g : 1/U^(n+1) ≤ min x (1/U^n) :=
      le_min a.le (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ e.le (Nat.le_succ _)))
    have q : ((U^p)⁻¹)^n ≤ U*(U/U^p)^n*min x (1/U^n) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ U*(U/U^p)^n))
      rw [inv_pow,div_pow,pow_succ]
      field_simp
      exact le_rfl
    linarith only [ih,q,show 0 ≤ ((U^p)⁻¹)^(n+1) by positivity]

lemma poplar_ratio : (1048560:ℝ) / (1048560:ℝ)^(19/20:ℝ) / 2 < 1 := by
  have t : (1048560:ℝ)^(1/20:ℝ) < 2 := by
    refine (pow_lt_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ) ≤ 2)
      (by decide : (20:ℕ) ≠ 0)).mp ?_
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have a : (1048560:ℝ) / (1048560:ℝ)^(19/20:ℝ) = (1048560:ℝ)^(1/20:ℝ) := by
    rw [show (1/20:ℝ) = 1 - 19/20 by norm_num,Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [a]
  linarith

/-- A fixed coefficient controls every finite powered sum on any
index type. The kernel of this step is the cap interpolation used
for the deletion prices in SublinearMergerPowers. -/
theorem poplar_total {ι : Type} {g : ι → ℝ} {p : ℝ} (h : 0 < p)
    (l : (1048560:ℝ) / (1048560:ℝ)^p / 2 < 1) (c : 0 < B)
    (a : PoplarCap g B) (s : ∀ i, 0 ≤ g i) (t : ∀ i, g i ≤ 1) (J : Finset ι) :
    ∑ k ∈ J, (g k)^p ≤ 1048560*B*∑' i : ℕ, ((1048560:ℝ)/(1048560:ℝ)^p/2)^i := by
  let U := (1048560:ℝ)
  let r := U/U^p/2
  have e : 1 < U := by norm_num [U]
  have z : 0 ≤ r := by unfold r U; positivity
  have w := summable_geometric_of_lt_one z l
  let C := U*B*∑' i : ℕ, r^i
  have f (i : ℕ) :
      ∑ k ∈ J, U*(U/U^p)^i*min (g k) (1/U^i) ≤ U*B*r^i := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (a i J)
      (by unfold U; positivity : 0 ≤ U*(U/U^p)^i)).trans_eq ?_
    unfold r U
    rw [div_pow (1048560/(1048560:ℝ)^p) 2 i]
    ring
  have u (N : ℕ) : ∑ k ∈ J, (g k)^p ≤ C + (J.card:ℝ)*((U^p)⁻¹)^N := by
    refine le_trans (sum_le_sum (s:=J) (fun i _ => poplar_scale h.le e (s i) (t i) N)) ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
    refine add_le_add ?_ le_rfl
    refine (sum_le_sum (s:=range N) fun i _ => f i).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (w.sum_le_tsum (range N) (fun i _ => pow_nonneg z i))
      (by unfold U;positivity)
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold U; positivity : 0 ≤ (U^p)⁻¹) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow e h))
  have b : Tendsto (fun N : ℕ => C + (J.card:ℝ)*((U^p)⁻¹)^N) atTop (𝓝 C) := by
    simpa using (v.const_mul (J.card:ℝ)).const_add C
  exact ge_of_tendsto' b u

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


theorem poplar_empirical :
    ∃ C : ℝ, ∀ N : ℕ, ∀ J : Finset ℕ,
      (∑ z ∈ J, |targetBalance (densitiesAt N) z|^(19/20:ℝ)) ≤ C := by
  obtain ⟨B,h,a⟩ := poplar_cap
  exact ⟨_,fun N => poplar_total (by norm_num) poplar_ratio h (a N)
    (fun z => abs_nonneg _) (poplar_unit N)⟩

theorem poplar_power {b : ℕ → ℝ} (p : DensityList b) :
    Summable (fun z => |targetBalance b z|^(19/20:ℝ)) := by
  obtain ⟨B,h,a⟩ := poplar_true p
  have v (z : ℕ) : |targetBalance b z| ≤ 1 :=
    le_of_tendsto' (balance_limit p z).abs (fun N => poplar_unit N z)
  exact summable_of_sum_le (fun z => Real.rpow_nonneg (abs_nonneg _) _)
    (poplar_total (by norm_num) poplar_ratio h a (fun z => abs_nonneg _) v)

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


def AspenPlus (z : ℕ) (s : Set ℕ) := 0 < delta s z
def AspenMinus (z : ℕ) (s : Set ℕ) := delta s z < 0

lemma aspen_point (x y z : ℕ) :
    delta (Common x y) z = flag (AspenPlus z (Common x y)) -
      flag (AspenMinus z (Common x y)) := by
  have t : |delta (Common x y) z| ≤ 1 := abs_le.mpr (by simpa using delta_cut x y {z})
  unfold AspenPlus AspenMinus
  rcases lt_trichotomy (delta (Common x y) z) 0 with h|h|h
  · rw [flag_no (not_lt.mpr h.le),flag_yes h,zero_sub]
    have v := le_antisymm t (delta_large h.ne)
    rw [abs_of_neg h] at v
    linarith
  · simp [h,flag]
  rw [flag_no (not_lt.mpr h.le),flag_yes h,sub_zero]
  rw [← abs_of_pos h,le_antisymm t (delta_large h.ne')]

lemma aspen_events (N z : ℕ) :
    targetBalance (densitiesAt N) z =
      observation N (AspenPlus z) - observation N (AspenMinus z) := by
  rw [← mean_delta,← mean_event,← mean_event,← mean_sub]
  exact congrArg (fun r : ℝ => r / (N:ℝ)^2) (sum_congr rfl fun t _ => aspen_point t.1 t.2 z)

/-- The empirical and limiting charges are uniformly close, with
no restriction on the size of the target or its parents. -/
theorem aspen_uniform {b : ℕ → ℝ} (p : DensityList b) (h : 0 < ε) :
    ∀ᶠ N in atTop, ∀ z, |targetBalance (densitiesAt N) z - targetBalance b z| ≤ ε := by
  obtain ⟨μ,v⟩ := common_law
  obtain ⟨M,q⟩ := v (ε/2) (half_pos h)
  filter_upwards [eventually_ge_atTop M] with N l z
  have a : targetBalance b z = μ (AspenPlus z) - μ (AspenMinus z) :=
    tendsto_nhds_unique (balance_limit p z)
      (((v.at_event (AspenPlus z)).sub (v.at_event (AspenMinus z))).congr (fun i => (aspen_events i z).symm))
  rw [aspen_events,a,abs_le]
  have r := abs_le.mp (q N l (AspenPlus z))
  have s := abs_le.mp (q N l (AspenMinus z))
  constructor <;> linarith

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


lemma aspen_diff (x y t : ℝ) (u : 0 ≤ t) :
    min |x-y| t ≤ min |x| t + min |y| t := by
  rcases le_total |x| t with a|a
  · rw [min_eq_left a]
    rcases le_total |y| t with b|b
    · rw [min_eq_left b]
      exact (min_le_left ..).trans (abs_sub ..)
    rw [min_eq_right b]
    exact (min_le_right ..).trans (le_add_of_nonneg_left (abs_nonneg _))
  rw [min_eq_right a]
  exact (min_le_right ..).trans (le_add_of_nonneg_right (le_min (abs_nonneg _) u))

theorem aspen_cap {b : ℕ → ℝ} (p : DensityList b) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, PoplarCap
      (fun z => |targetBalance (densitiesAt N) z - targetBalance b z|) B := by
  obtain ⟨B,h,a⟩ := poplar_cap
  obtain ⟨C,c,d⟩ := poplar_true p
  refine ⟨B+C,by positivity,?_⟩
  intro N j S
  refine (sum_le_sum (fun i _ => aspen_diff _ _ _ (by positivity))).trans ?_
  rw [sum_add_distrib,add_div]
  exact add_le_add (a N j S) (d j S)

lemma aspen_rescale {ι : Type} {g : ι → ℝ} (a : PoplarCap g B) (j : ℕ) :
    PoplarCap (fun i => (1048560:ℝ)^j * g i) ((1048560:ℝ)^j * B/2^j) := by
  intro n S
  let U := (1048560:ℝ)
  have f : 0 < U := by norm_num [U]
  have e (i : ι) :
      min (U^j * g i) (1/U^n) = U^j * min (g i) (1/U^(j+n)) := by
    rw [mul_min_of_nonneg _ _ (by positivity),pow_add]
    congr 1
    field_simp
  rw [sum_congr rfl (fun i _ => e i),← mul_sum]
  exact (mul_le_mul_of_nonneg_left (a (j+n) S) (by positivity : 0 ≤ U^j)).trans_eq (by
    unfold U; rw [pow_add];ring)

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


noncomputable def aspenRatio := (1048560:ℝ) / (1048560:ℝ)^(19/20:ℝ) / 2

noncomputable def aspenConstant (B : ℝ) :=
  1048560*B*∑' i : ℕ, aspenRatio^i

/-- If the maximum entry is U^(-j), rescale before applying the
uniform power bound. This gives geometric decay of the powered sum. -/
theorem aspen_small {ι : Type} {g : ι → ℝ} (h : 0 < B) (a : PoplarCap g B)
    (s : ∀ i, 0 ≤ g i) (t : ∀ i, g i ≤ 1/(1048560:ℝ)^j) (J : Finset ι) :
    ∑ i ∈ J, (g i)^(19/20:ℝ) ≤ aspenConstant B * aspenRatio^j := by
  let U := (1048560:ℝ)
  let p := (19/20:ℝ)
  have f : 0 < U := by norm_num [U]
  have v (i : ι) : 0 ≤ U^j * g i := mul_nonneg (by positivity) (s i)
  have w (i : ι) : U^j * g i ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (t i)
  have q := poplar_total (by norm_num) poplar_ratio (by positivity) (aspen_rescale a j) v w J
  have e (i : ι) : (U^j * g i)^p = (U^p)^j * (g i)^p := by
    rw [Real.mul_rpow (by positivity) (s i),← Real.rpow_natCast_mul f.le,mul_comm (j:ℝ),
      Real.rpow_mul_natCast f.le]
  rw [sum_congr rfl (fun i _ => e i),← mul_sum] at q
  apply le_of_mul_le_mul_left (q.trans_eq ?_) (by positivity)
  change U*(U^j * B/2^j)*(∑' i : ℕ, aspenRatio^i) =
    (U^p)^j*(U*B*(∑' i : ℕ, aspenRatio^i)*((U/U^p/2)^j))
  rw [div_pow (U/U^p) 2 j,div_pow U (U^p) j]
  field_simp

end CollatzConjecture.Ceiling.ParentBalancePowers

namespace CollatzConjecture.Ceiling.ParentBalancePowers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower SparseNonperiodicCover FirstContactSampling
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


noncomputable def aspenError (b : ℕ → ℝ) (N z : ℕ) :=
  |targetBalance (densitiesAt N) z - targetBalance b z|^(19/20:ℝ)

/-- Uniformly over all finite subsets, even if picked after observing
the empirical visit fractions and the limiting charges. -/
theorem aspen_lists {b : ℕ → ℝ} (p : DensityList b) (h : 0 < ε) :
    ∀ᶠ N in atTop, ∀ S : Finset ℕ, (∑ z ∈ S, aspenError b N z) ≤ ε := by
  obtain ⟨B,c,a⟩ := aspen_cap p
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold aspenRatio; positivity : 0 ≤ aspenRatio) poplar_ratio
  have v : Tendsto (fun j : ℕ => aspenConstant B * aspenRatio^j) atTop (𝓝 0) := by
    simpa using t.const_mul (aspenConstant B)
  obtain ⟨j,l⟩ := (v.eventually (gt_mem_nhds h)).exists
  filter_upwards [aspen_uniform p (by positivity : 0 < 1/(1048560:ℝ)^j)] with N f S
  exact (aspen_small c (a N) (fun _ => abs_nonneg _) f S).trans (le_of_lt l)

lemma aspen_series {b : ℕ → ℝ} (p : DensityList b) (N : ℕ) :
    Summable (aspenError b N) := by
  obtain ⟨B,c,a⟩ := aspen_cap p
  have h (z : ℕ) : |targetBalance (densitiesAt N) z - targetBalance b z| ≤ 1 := by
    have e (k : ℕ) : |targetBalance (densitiesAt N) z - targetBalance (densitiesAt k) z| ≤ 1 := by
      have g (t : ℕ) := poplar_unit t z
      have f (t : ℕ) := abs_le.mp (g t)
      by_cases q : Cyclic z
      · have d (t : ℕ) : targetBalance (densitiesAt t) z ≤ 0 := by
          rw [← mean_delta]
          exact poplar_mean le_rfl (fun x y => delta_periodic q x y) _
        exact abs_le.mpr ⟨by linarith [(f N).1,d k],by linarith [(f k).1,d N]⟩
      have d (t : ℕ) : 0 ≤ targetBalance (densitiesAt t) z := by
        rw [← mean_delta]
        exact div_nonneg (sum_nonneg fun _ _ => delta_transient q _ _) (sq_nonneg _)
      exact abs_le.mpr ⟨by linarith [(f k).2,d N],by linarith [(f N).2,d k]⟩
    exact le_of_tendsto' ((balance_limit p z).const_sub _).abs e
  exact summable_of_sum_le (fun z => Real.rpow_nonneg (abs_nonneg _) _)
    (poplar_total (by norm_num) poplar_ratio c (a N) (fun _ => abs_nonneg _) h)

theorem aspen_converges {b : ℕ → ℝ} (p : DensityList b) :
    Tendsto (fun N => ∑' z, aspenError b N z) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  filter_upwards [aspen_lists p (half_pos h)] with N v
  have r : 0 ≤ ∑' z, aspenError b N z := tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg r]
  exact ((aspen_series p N).tsum_le_of_sum_le v).trans_lt (half_lt_self h)

end CollatzConjecture.Ceiling.ParentBalancePowers
