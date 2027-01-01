import Collatz.Community.Ledger.InverseTiltPotential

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
# Good seeds for inverse descent at every unit target

The averaging step in n-d6b5035b58 can be done without enumerating
words. For C in (sqrt(3)/2,1) and z >= 1/(1-C), the row with t
steps and q odd steps for z+3^q n is exactly the same row for z
translated by 2^t n. Across three such lifts each origin has exactly
one possible odd extension (foulard_identity).

For t < k this yields an exact fair split averaged over any 3^k
consecutive targets above the given threshold (foulard_average).
The mean of tiltSeed at k is at least tiltFloor, a fixed strictly
positive number. Multiples of 3 carry at most 2^(-k).

TiltMoment.seed uses TaoDensity.orbit_sum to reach a good trit class
from any unit by doubling a bounded number of times, uniformly over
the target, while ensuring any prescribed minimum size. This gives
the seed required in TiltBalance.crossing.
-/

namespace CollatzConjecture.Ceiling.InverseTiltSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance InverseTiltPotential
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

variable {W₀ : ℕ → ℕ → Prop}

lemma foulard_prefix (h : i ≤ t) (x n : ℕ) :
    shortcutOddCount i (x+2^t*n) = shortcutOddCount i x := by
  conv_lhs => rw [← Nat.add_sub_of_le h,pow_add,mul_assoc]
  exact shortcutOddCount_add_pow .. 

lemma foulard_path (C : ℝ) (t x n : ℕ) :
    CoutilPath C t (x+2^t*n) ↔ CoutilPath C t x := by
  unfold CoutilPath
  constructor
  · intro p i h
    have v := p i h
    rwa [shortcutOddCount_add_pow,foulard_prefix h] at v
  intro p i h
  rw [shortcutOddCount_add_pow,foulard_prefix h]
  exact p i h

lemma foulard_lift (C : ℝ) (t q x y n : ℕ) :
    CoutilAt C t q (y+3^q*n) (x+2^t*n) ↔ CoutilAt C t q y x := by
  change (shortcutStep^[t] _ = _ ∧ _ ∧ _) ↔ (shortcutStep^[t] x = y ∧ _ ∧ _)
  rw [shortcutIterate_add_two_pow_mul,shortcutOddCount_add_pow,foulard_path]
  constructor
  · rintro ⟨a,b,c⟩
    rw [b] at a
    exact ⟨Nat.add_right_cancel a,b,c⟩
  rintro ⟨a,b,c⟩
  exact ⟨by rw [a,b],b,c⟩

lemma foulard_base (g : TiltSlope C) (h : 1/(1-C) ≤ (y:ℝ))
    (p : CoutilAt C t q (y+3^q*n) x) : 2^t*n ≤ x := by
  have v := (orlon_span p g).2
  push_cast at v
  have a : coutilR t q*(3:ℝ)^q = 2^t := by
    rw [coutilR,div_mul_cancel₀ _ (by positivity)]
  have e : (2:ℝ)^t*n ≤ (x:ℝ) := by
    rw [← a]
    linarith only [v,mul_le_mul_of_nonneg_right h (coutil_pos t q).le]
  exact_mod_cast e

lemma foulard_image (g : TiltSlope C) (h : 1/(1-C) ≤ (y:ℝ)) (t q n : ℕ) :
    coutilCell C t q (y+3^q*n) = (coutilCell C t q y).image (fun x => x+2^t*n) := by
  ext x
  rw [coutil_cell,mem_image]
  constructor
  · intro p
    have e := Nat.sub_add_cancel (foulard_base g h p)
    exact ⟨x-2^t*n,coutil_cell.mpr ((foulard_lift ..).mp (by rwa [e])),e⟩
  rintro ⟨x,f,rfl⟩
  exact (foulard_lift ..).mpr (coutil_cell.mp f)

end CollatzConjecture.Ceiling.InverseTiltSeed

namespace CollatzConjecture.Ceiling.InverseTiltSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance InverseTiltPotential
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

variable {W₀ : ℕ → ℕ → Prop}

lemma foulard_digit (t x : ℕ) :
    (∑ i ∈ range 3, if (x + 2^t*i)%3=2 then (1:ℕ) else 0) = 1 := by
  have p : ¬3 ∣ 2^t := by
    intro e
    have := Nat.prime_three.dvd_of_dvd_pow e
    omega
  rw [sum_range_succ,sum_range_succ,sum_range_one]
  simp only [mul_zero,mul_one,add_zero]
  have e : (2:ℕ)^t%3 = 1 ∨ (2:ℕ)^t%3 = 2 := by omega
  rcases e with e|e <;> split_ifs <;> omega

lemma foulard_triple (t : ℕ) (S : Finset ℕ) :
    (∑ i ∈ range 3, (coutilTwo (S.image fun x => x+2^t*i)).card) = S.card := by
  have a (i : ℕ) : (coutilTwo (S.image fun x => x+2^t*i)).card =
      ∑ x ∈ S, if (x+2^t*i)%3=2 then 1 else 0 := by
    rw [coutilTwo,card_filter,sum_image]
    intro x _ y _ e
    exact Nat.add_right_cancel e
  simp only [a]
  rw [sum_comm]
  simp only [foulard_digit,sum_const,smul_eq_mul,mul_one]

lemma foulard_card (g : TiltSlope C) (h : 1/(1-C) ≤ (y:ℝ)) (t q n : ℕ) :
    (coutilCell C t q (y+3^q*n)).card = (coutilCell C t q y).card := by
  rw [foulard_image g h,card_image_of_injective]
  exact fun _ _ e => Nat.add_right_cancel e

lemma foulard_identity (g : TiltSlope C) (h : 1/(1-C) ≤ (y:ℝ)) (t q : ℕ) :
    (∑ i ∈ range 3, ((coutilCell C t q (y+3^q*i)).card:ℝ)) =
      3*∑ i ∈ range 3, ((coutilTwo (coutilCell C t q (y+3^q*i))).card:ℝ) := by
  have a : (∑ i ∈ range 3, (coutilTwo (coutilCell C t q (y+3^q*i))).card) =
      (coutilCell C t q y).card := by
    simp only [foulard_image g h]
    exact foulard_triple t _
  conv_rhs => rw [← Nat.cast_sum,a]
  simp only [foulard_card g h,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

end CollatzConjecture.Ceiling.InverseTiltSeed

namespace CollatzConjecture.Ceiling.InverseTiltSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance InverseTiltPotential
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

variable {W₀ : ℕ → ℕ → Prop}

lemma foulard_partition (r n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (r*n), f j) = ∑ i ∈ range n, ∑ j ∈ range r, f (r*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

lemma foulard_period (g : TiltSlope C) (h : 1/(1-C) ≤ (y:ℝ)) (t q : ℕ) :
    (∑ j ∈ range (3^q*3), ((coutilCell C t q (y+j)).card:ℝ)) =
    3*∑ j ∈ range (3^q*3), ((coutilTwo (coutilCell C t q (y+j))).card:ℝ) := by
  rw [foulard_partition,foulard_partition,sum_comm]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  have f : 1/(1-C) ≤ ((y+j:ℕ):ℝ) :=
    h.trans (by exact_mod_cast Nat.le_add_right y j)
  simp_rw [show ∀ i, y+(3^q*i+j)=y+j+3^q*i from fun i => by omega]
  exact foulard_identity g f t q

theorem foulard_average (g : TiltSlope C) (h : 1/(1-C) ≤ (y:ℝ)) (t : ℕ) (b : q < k) :
    (∑ j ∈ range (3^k), ((coutilCell C t q (y+j)).card:ℝ)) =
    3*∑ j ∈ range (3^k), ((coutilTwo (coutilCell C t q (y+j))).card:ℝ) := by
  obtain ⟨n,e⟩ := pow_dvd_pow (3:ℕ) (show q+1 ≤ k by omega)
  rw [pow_succ] at e
  rw [e,foulard_partition,foulard_partition,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have f : 1/(1-C) ≤ ((y+3^q*3*i:ℕ):ℝ) :=
    h.trans (by exact_mod_cast Nat.le_add_right y _)
  simp_rw [← Nat.add_assoc]
  exact foulard_period g f t q

end CollatzConjecture.Ceiling.InverseTiltSeed

namespace CollatzConjecture.Ceiling.InverseTiltSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance InverseTiltPotential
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

variable {W₀ : ℕ → ℕ → Prop}

lemma foulard_unfold (g : TiltMoment C α) (t y : ℕ) :
    tiltSeed C α y (t+1) = ∑ q ∈ range (t+1),
      (tiltPrice C α (t+1) q*(coutilCell C t q y).card +
       tiltPrice C α (t+1) (q+1)*(coutilTwo (coutilCell C t q y)).card) :=
  (samite_expand C t y (tiltPrice C α (t+1)) (fun _ r => tilt_price_zero g.power g.pos r)).symm

lemma foulard_increase (g : TiltMoment C α) (h : 1/(1-C) ≤ (y:ℝ)) (b : t < k) :
    (∑ j ∈ range (3^k), tiltSeed C α (y+j) t) ≤
    ∑ j ∈ range (3^k), tiltSeed C α (y+j) (t+1) := by
  conv_rhs => arg 2;ext j;rw [foulard_unfold g t]
  conv_lhs => arg 2;ext j;rw [tiltSeed]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum ?_
  intro q v
  have p := foulard_average g.toTiltSlope h t ((Nat.le_of_lt_succ (mem_range.mp v)).trans_lt b)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have z := TiltMoment.advance g t q (sum_nonneg (fun _ _ => Nat.cast_nonneg (α:=ℝ) _))
    (show (0:ℝ) ≤ 0 by norm_num) (le_of_eq (by rw [zero_mul,add_zero]; exact p))
  rwa [add_zero] at z

lemma foulard_first (g : TiltMoment C α) (y : ℕ) :
    tiltGain α (2*C)/2 ≤ tiltSeed C α y 1 := by
  have v : coutilCell C 0 0 y = {y} := by
    ext x
    rw [coutil_cell,mem_singleton]
    refine ⟨fun p => p.1,?_⟩
    rintro rfl
    refine ⟨rfl,rfl,?_⟩
    intro i r
    obtain rfl : i = 0 := by omega
    rw [Nat.sub_zero,pow_zero,one_mul]
  have b : tiltPrice C α 1 0 = tiltGain α (2*C)/2 := by
    simp only [tiltPrice,pow_one,coutilR,pow_zero,div_one,mul_comm C]
  change _ ≤ tiltSeed C α y (0+1)
  rw [foulard_unfold g 0,sum_range_one,v,card_singleton,
    Nat.cast_one,mul_one,Nat.zero_add,b]
  exact le_add_of_nonneg_right (mul_nonneg (tilt_price_nonneg ..) (Nat.cast_nonneg _))

end CollatzConjecture.Ceiling.InverseTiltSeed

namespace CollatzConjecture.Ceiling.InverseTiltSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance InverseTiltPotential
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

variable {W₀ : ℕ → ℕ → Prop}

lemma foulard_even (p : CoutilAt C t q y x) (a : 3 ∣ y) :
    x = 2^t*y ∧ q=0 := by
  induction t generalizing x q with
  | zero => simpa only [pow_zero,one_mul] using
      (show x=y ∧ q=0 from ⟨p.1,p.2.1.symm⟩)
  | succ t ih =>
    obtain ⟨d,f⟩ := p.tail
    obtain ⟨u,v⟩ := ih d
    have m : 3 ∣ T x := u.symm ▸ dvd_mul_of_dvd_right a _
    have e : x%2 = 0 := by
      by_contra b
      have l := T_odd (show Odd x from Nat.odd_iff.mpr (by omega))
      omega
    rw [v,e] at f
    refine ⟨?_,by omega⟩
    rw [pow_succ',mul_assoc,← u,T,ite_eq_left (Nat.even_iff.mpr e)]
    omega

lemma foulard_multiple (g : TiltMoment C α) (a : 3 ∣ y) (t : ℕ) :
    tiltSeed C α y t ≤ 1/(2:ℝ)^t := by
  unfold tiltSeed
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos t))]
  · have u : coutilCell C t 0 y ⊆ {2^t*y} :=
      fun x l => mem_singleton.mpr (foulard_even (coutil_cell.mp l) a).1
    have f : ((coutilCell C t 0 y).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card u).trans_eq (card_singleton _)
    refine (mul_le_of_le_one_right (tilt_price_nonneg ..) f).trans ?_
    have b := tilt_price_cap g.pos α t 0
    rw [show coutilR t 0 = 2^t by simp [coutilR]] at b
    exact (le_div_iff₀ (by positivity)).mpr b
  intro q _ v
  have b : coutilCell C t q y = ∅ :=
    eq_empty_of_forall_notMem fun _ l => v (foulard_even (coutil_cell.mp l) a).2
  rw [b,card_empty,Nat.cast_zero,mul_zero]

end CollatzConjecture.Ceiling.InverseTiltSeed

namespace CollatzConjecture.Ceiling.InverseTiltSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance InverseTiltPotential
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltFloor (C α : ℝ) := tiltGain α (2*C)/2

lemma TiltMoment.floor_pos (g : TiltMoment C α) : 0 < tiltFloor C α :=
  half_pos (tilt_gain_pos g.power (by linarith only [g.half] : 1 < 2*C))

lemma foulard_mean (g : TiltMoment C α) (h : 1/(1-C) ≤ (y:ℝ))
    (p : 0 < t) (v : t ≤ k) :
    (∑ _j ∈ range (3^k), tiltFloor C α) ≤
    ∑ j ∈ range (3^k), tiltSeed C α (y+j) t := by
  induction t, p using Nat.le_induction with
  | base => exact sum_le_sum fun _ _ => foulard_first g _
  | succ t _ ih =>
    exact (ih (by omega)).trans (foulard_increase g h v)

theorem foulard_good (g : TiltMoment C α) (h : 1/(1-C) ≤ (y:ℝ))
    (p : 0 < k) (v : 1/(2:ℝ)^k < tiltFloor C α) :
    ∃ z, y ≤ z ∧ z < y+3^k ∧ ¬3 ∣ z ∧ tiltFloor C α ≤ tiltSeed C α z k := by
  obtain ⟨j,l,f⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.mpr (by positivity))
    (foulard_mean g h p le_rfl)
  have a := mem_range.mp l
  exact ⟨y+j,by omega,by omega,fun d => (f.trans (foulard_multiple g d k)).not_gt v,f⟩

lemma foulard_const (g : TiltSlope C) (h : 1/(1-C) ≤ (y:ℝ))
    (d : y ≤ z) (v : y ≡ z [MOD 3^k]) (α : ℝ) : tiltSeed C α z k = tiltSeed C α y k := by
  refine sum_congr rfl ?_
  intro q u
  have a := Nat.le_of_lt_succ (mem_range.mp u)
  have b := dvd_trans (pow_dvd_pow (3:ℕ) a) ((Nat.modEq_iff_dvd' d).mp v)
  obtain ⟨i,r⟩ := b
  have j : z = y+3^q*i := by omega
  rw [j,foulard_card g h]

end CollatzConjecture.Ceiling.InverseTiltSeed

namespace CollatzConjecture.Ceiling.InverseTiltSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance InverseTiltPotential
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

variable {W₀ : ℕ → ℕ → Prop}

lemma foulard_match (p : 0 < k) (v : ¬3 ∣ z) (u : ¬3 ∣ y) :
    ∃ j < 2*3^k, z ≡ 2^j*y [MOD 3^k] := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let m := 3^(l+1)
  let f : ℕ → ℝ := fun x => if x%m = z%m then 1 else 0
  have b : ∀ x, 3 ∣ x → f x = 0 := by
    intro x h
    apply ite_eq_right
    intro a
    have d : 3 ∣ m := dvd_pow_self 3 (Nat.succ_ne_zero l)
    exact v ((Nat.dvd_mod_iff d).mp (a ▸ (Nat.dvd_mod_iff d).mpr h))
  have a : ∀ x, f (x%m) = f x := by intro x;simp [f]
  have s := TaoDensity.orbit_sum (l:=l) u f a b
  have r : 0 < ∑ x ∈ range m, f x := by
    have h : 0 < m := by unfold m; positivity
    refine sum_pos' (fun x _ => by unfold f;split <;> norm_num) ?_
    exact ⟨z%m,mem_range.mpr (Nat.mod_lt z h),by simp [f]⟩
  have t : 0 < ∑ j ∈ range (2*3^l), f (2^j*y) := s.trans_gt r
  by_contra! e
  apply t.ne'
  refine sum_eq_zero ?_
  intro j w
  have h := mem_range.mp w
  have i : j < 2*3^(l+1) := by rw [pow_succ]; omega
  exact ite_eq_right (fun k => e j i (Eq.symm k))

/-- Uniformly bounded extra halvings place every unit at a good seed
at arbitrarily large fixed initial depth. -/
theorem TiltMoment.seed (g : TiltMoment C α) (p : 0 < k)
    (v : 1/(2:ℝ)^k < tiltFloor C α) (M : ℕ) :
    ∃ J : ℕ, ∀ y : ℕ, 0 < y → ¬3 ∣ y → ∃ j ≤ J,
      M ≤ 2^j*y ∧ tiltFloor C α ≤ tiltSeed C α (2^j*y) k := by
  obtain ⟨r,h⟩ := exists_nat_gt (1/(1-C))
  let a := max r M
  have w : 1/(1-C) ≤ (a:ℝ) := h.le.trans (Nat.cast_le.mpr (le_max_left ..))
  obtain ⟨z,l,_,d,f⟩ := foulard_good g w p v
  refine ⟨2*3^k+z,?_⟩
  intro y u b
  have x : ¬ 3 ∣ 2^z*y := by
    intro i
    rcases Nat.prime_three.dvd_mul.mp i with e|e
    · have := Nat.prime_three.dvd_of_dvd_pow e
      omega
    exact b e
  obtain ⟨i,r₁,r₂⟩ := foulard_match p d x
  rw [← mul_assoc,← pow_add] at r₂
  have i₁ : z ≤ 2^(i+z)*y :=
    (Nat.lt_two_pow_self (n:=z)).le.trans
      ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : z ≤ i+z)).trans
        (Nat.le_mul_of_pos_right _ u))
  refine ⟨i+z,by omega,le_trans (le_max_right r M) (l.trans i₁),?_⟩
  rw [foulard_const g.toTiltSlope (w.trans (Nat.cast_le.mpr l)) i₁ r₂]
  exact f

end CollatzConjecture.Ceiling.InverseTiltSeed
