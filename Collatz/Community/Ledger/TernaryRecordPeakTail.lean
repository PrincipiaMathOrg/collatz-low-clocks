import Collatz.Community.Ledger.LongSuffixPeakLoss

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
# Uniform geometric tail for excursions before a record

The peak estimate from n-d917485ba7, with both pieces geometric.
Let C satisfy TiltSlope and CoutilSlope. Take a target y satisfying
TiltRoom C rho y. Work in a single origin class modulo 3^p and
suppose N >= 2^(A*(p+1))*y. Among all starts through N admitting
a CoutilAt path to y, panne_bound counts those reaching at least
2^D*N on such a shortcut path. For D positive their number is
at most Y*N*e^D/(3^p*y), with A,Y and 0<e<1 independent of the
class, the number of trits and all remaining integer parameters.

Long suffixes use LongSuffixPeakLoss. For short suffixes take any
minimizer of the tilted trajectory through the peak. Before that
minimum apply the visit upper of TiltedRecordUpper. After it use
survival on a fixed fraction of the remaining path. The resulting
rare parity estimate absorbs the trit and odd-count factors. Ties
at the minimum are allowed and no independence is needed.

This concerns only paths passing the inverse scale test. General
late returns do not follow from these estimates.
-/

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

/-- Any weak record for the tilted values passes the scale comparisons.
Ties are harmless for the visit upper bound. -/
lemma panne_path (a : 0 < C) (l : 0 < x)
    (b : ∀ i ≤ t, (T^[t] x:ℝ) ≤ C^(t-i)*(T^[i] x:ℝ)) :
    CoutilVisit C (T^[t] x) x := by
  refine ⟨t,rfl,?_⟩
  intro i h
  let j := t-i
  have e : T^[j] (T^[i] x) = T^[t] x := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h]
  have f := (shortcut_affine_bounds (T^[i] x) j).1
  rw [e,odds_count] at f
  have g : (T^[i] x:ℝ) ≤ coutilR j (shortcutOddCount j (T^[i] x))*T^[t] x := by
    rw [coutilR,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast f
  have u := (b i h).trans (mul_le_mul_of_nonneg_left g (pow_nonneg a.le _))
  rw [← mul_assoc] at u
  have v : 1 ≤ C^j*coutilR j (shortcutOddCount j (T^[i] x)) :=
    le_of_mul_le_mul_right (by rw [one_mul];exact u) (Nat.cast_pos.mpr (shortcut_positive l t))
  have z : i+j=t := Nat.add_sub_of_le h
  have r : coutilR t (shortcutOddCount t x) =
      coutilR i (shortcutOddCount i x)*coutilR j (shortcutOddCount j (T^[i] x)) := by
    rw [← z,shortcutOddCount_add,coutil_add]
    rfl
  rw [r,mul_left_comm]
  exact le_mul_of_one_le_right (coutil_pos ..).le v

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

lemma panne_compare (c : 0 < C) (h : i ≤ j) :
    (T^[j] x:ℝ)/C^j ≤ (T^[i] x:ℝ)/C^i ↔
      (T^[j] x:ℝ) ≤ C^(j-i)*T^[i] x := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have l : C^j = C^(j-i)*C^i := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [l,← mul_assoc,mul_le_mul_iff_left₀ (by positivity),mul_comm (C^(j-i))]

lemma panne_survive (c : 0 < C) (h : i ≤ j)
    (b : (T^[i] x:ℝ)/C^i ≤ (T^[j] x:ℝ)/C^j) :
    C^(j-i)*(T^[i] x:ℝ) ≤ T^[j] x := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at b
  have l : C^j = C^(j-i)*C^i := by rw [← pow_add,Nat.sub_add_cancel h]
  rwa [l,← mul_assoc,mul_le_mul_iff_left₀ (by positivity),mul_comm (↑(T^[i] x):ℝ)] at b

lemma panne_minimum (c : 0 < C) (l : 0 < x) (i : ℕ) :
    ∃ s ≤ i, CoutilVisit C (T^[s] x) x ∧ (T^[s] x:ℝ) ≤ C^s*x ∧
      ∀ j ≤ i-s, C^j*(T^[s] x:ℝ) ≤ T^[j] (T^[s] x) := by
  let f := fun j : ℕ => (T^[j] x:ℝ)/C^j
  obtain ⟨s,u,v⟩ := exists_min_image (range (i+1)) f ⟨i,mem_range.mpr (by omega)⟩
  have b : s ≤ i := Nat.le_of_lt_succ (mem_range.mp u)
  have d : ∀ j ≤ s, (T^[s] x:ℝ) ≤ C^(s-j)*(T^[j] x:ℝ) := fun j h =>
    (panne_compare c h).mp (v j (mem_range.mpr (by omega)))
  refine ⟨s,b,panne_path c l d,by simpa using d 0 (Nat.zero_le _),?_⟩
  intro j h
  have k := panne_survive (x:=x) c (Nat.le_add_left s j) (v (j+s) (mem_range.mpr (by omega)))
  rw [Nat.add_sub_cancel,Function.iterate_add_apply] at k
  exact k

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

lemma panne_growth (x t : ℕ) : T^[t] x ≤ 2^t*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (show T (T^[t] x) ≤ 2*T^[t] x by rw [T];split <;> omega).trans
      (Nat.mul_le_mul_left _ ih)

lemma panne_distance (g : TiltSlope C) (h : C^H ≤ 1/2)
    (u : 0 < N) (l : 0 < D) (v : x ≤ N)
    (w : (z:ℝ) ≤ C^s*x) (b : (2:ℕ)^D*N ≤ T^[d] z) :
    D ≤ d ∧ s ≤ H*d := by
  have a : (2:ℝ)^D*N ≤ 2^d*z := by exact_mod_cast b.trans (panne_growth z d)
  have f : (2:ℝ)^D ≤ C^s*2^d := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (N:ℝ) by positivity)
    have i := w.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) (pow_nonneg g.pos.le _))
    exact (a.trans (mul_le_mul_of_nonneg_left i (by positivity))).trans_eq (by ring)
  refine ⟨(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (f.trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ g.pos.le g.short.le))),?_⟩
  by_contra! e
  exact (one_lt_pow₀ (by norm_num : (1:ℝ)<2) l.ne').not_ge
    (f.trans (noil_ratio g h e.le))

lemma panne_length (b : 2*H*(p+1) ≤ l) (a : l < H*(i+p+1))
    (v : s ≤ H*d) (j : i=d+s) :
    d+l ≤ (1+2*H*(1+H))*d := by
  have u : i ≤ (1+H)*d := by rw [add_mul,one_mul];omega
  have z : l ≤ 2*H*i := by
    rw [show i+p+1=i+(p+1) by omega,mul_add] at a
    rw [mul_assoc] at b ⊢
    omega
  have m := z.trans (Nat.mul_le_mul_left _ u)
  rw [add_mul,one_mul,mul_assoc (2*H)]
  exact Nat.add_le_add_left m _

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

def panneFactor (H : ℕ) := 1+2*H*(1+H)

structure PanneClock (H K L : ℕ) : Prop where
  positive : 0 < K
  scale : H*L ≤ K
  length : panneFactor H*L ≤ K

lemma panne_clock (H L : ℕ) : ∃ K : ℕ, PanneClock H K L :=
  ⟨H*L+panneFactor H*L+1,by omega,by omega,by omega⟩

lemma panne_span (g : PanneClock H K L) (a : m ≤ panneFactor H*d) :
    L*(m/K) ≤ d ∧ H*(L*(m/K)) ≤ m := by
  constructor
  · have c : 0 < panneFactor H := by unfold panneFactor;omega
    refine Nat.le_of_mul_le_mul_left ?_ c
    rw [← mul_assoc]
    exact ((Nat.mul_le_mul_right _ g.length).trans (Nat.mul_div_le m K)).trans a
  rw [← mul_assoc]
  exact ((Nat.mul_le_mul_right _ g.scale).trans (Nat.mul_div_le m K))

lemma panne_rare (h : (2:ℝ)^(L*r) ≤ x) (p : 0 < r)
    (l : C^(L*r)*x ≤ (T^[L*r] x:ℝ)) : TiltRare C L r x := by
  have f : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) h
  have w := (shortcut_affine_bounds x (L*r)).2
  rw [odds_count] at w
  have a : (2:ℝ)^(L*r)*T^[L*r] x ≤ 3^shortcutOddCount (L*r) x*((x:ℝ)+2^(L*r)) :=
    by exact_mod_cast w
  unfold TiltRare
  apply le_of_mul_le_mul_right _ f
  rw [mul_pow,mul_assoc]
  refine ((mul_le_mul_of_nonneg_left l (by positivity)).trans a).trans ?_
  rw [mul_comm ((2:ℝ)^r),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [h,mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ 2^r from le_self_pow₀ (by norm_num) (by omega)) (Nat.cast_nonneg x)])
    (by positivity)

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

/-- For a short suffix, split at a minimum up to the peak. The branch
from this minimum is in the inverse row at date m and also satisfies
an exceptional parity inequality at the earlier date L*(m/K). -/
def PanneCut (C : ℝ) (K L y m q z : ℕ) :=
  CoutilAt C m q y z ∧ (2:ℝ)^(L*(m/K)) ≤ coutilR m q ∧ TiltRare C L (m/K) z

def PanneShort (C : ℝ) (K L N y p D x : ℕ) :=
  x ∈ Icc 1 N ∧ ∃ m ≥ D, K*(p+1) ≤ m ∧ ∃ q ≤ m, ∃ z, PanneCut C K L y m q z ∧
    CoutilVisit C z x

lemma panne_cut (g : TiltSlope C) (h : C^H ≤ 1/2) (u : PanneClock H K L)
    (w : TiltRoom C ρ y) (a : CoutilAt C m q y z)
    (f : m ≤ panneFactor H*d) (j : K*(p+1) ≤ m)
    (v : ∀ i ≤ d, C^i*(z:ℝ) ≤ T^[i] z) :
    PanneCut C K L y m q z := by
  obtain ⟨l,r⟩ := panne_span u f
  have b := noil_scale g h r a
  have e : p+1 ≤ m/K := (Nat.le_div_iff_mul_le u.positive).mpr ((mul_comm _ _).le.trans j)
  exact ⟨a,b,panne_rare (b.trans (orlon_big g a w.large)) (by omega) (v _ l)⟩

lemma panne_after (a : CoutilAt C t q y x) (h : i ≤ t)
    (w : 0 < y) (v : N ≤ T^[i] x)
    (b : 2^k*y ≤ N) : k ≤ t-i := by
  have u := lower_clock (T^[i] x) (t-i)
  rw [(lustring_suffix a h).1] at u
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right ((b.trans v).trans u) w)

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

lemma panne_short (g : TiltSlope C) (h : C^H ≤ 1/2) (u : PanneClock H K L)
    (w : TiltRoom C ρ y) (a : CoutilAt C t q y x)
    (f : x ∈ Icc 1 N) (e : 0 < D) (o : i ≤ t)
    (b : 2^((2*H+K)*(p+1))*y ≤ N)
    (v : 2^D*N ≤ T^[i] x) (j : t-i < H*(i+p+1)) :
    PanneShort C K L N y p D x := by
  obtain ⟨l,r⟩ := mem_Icc.mp f
  have n := l.trans r
  have m := panne_after a o (tilt_room_pos g w)
    ((Nat.le_mul_of_pos_left N (by positivity)).trans v) b
  rw [add_mul] at m
  obtain ⟨s,c,z,d,y₁⟩ := panne_minimum g.pos l i
  have v₁ : 2^D*N ≤ T^[i-s] (T^[s] x) := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel c];exact v
  obtain ⟨d₁,j₁⟩ := panne_distance g h n e r d v₁
  have y₂ := panne_length (by omega : 2*H*(p+1) ≤ t-i) j j₁
    (Nat.sub_add_cancel c).symm
  rw [show i-s+(t-i)=t-s by omega] at y₂
  have x₁ : K*(p+1) ≤ t-s := by omega
  have x₂ := panne_cut g h u w (lustring_suffix a (c.trans o)) y₂ x₁ y₁
  exact ⟨f,t-s,by omega,x₁,_,shortcutOddCount_le ..,_,x₂,z⟩

theorem panne_split (g : TiltSlope C) (h : C^H ≤ 1/2) (u : PanneClock H K L)
    (w : TiltRoom C ρ y) (a : CoutilAt C t q y x)
    (f : x ∈ Icc 1 N) (e : 0 < D) (o : i ≤ t)
    (b : 2^((2*H+K)*(p+1))*y ≤ N) (z : x%3^p=s)
    (v : 2^D*N ≤ T^[i] x) (l : T^[i] x ≤ 2*(2^D*N)) :
    (∃ i ≥ D, JaconetLong C H N (2^D*N) y p s i x) ∨ PanneShort C K L N y p D x := by
  rcases le_or_gt (H*(i+p+1)) (t-i) with j|j
  · obtain ⟨r,k⟩ := mem_Icc.mp f
    have d := (v.trans (panne_growth x i)).trans (Nat.mul_le_mul_left _ k)
    have i₁ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_right d (r.trans k))
    have i₂ := (Nat.mul_le_mul_left H (by omega : i ≤ i+p+1)).trans
      (j.trans (Nat.sub_le ..))
    exact Or.inl ⟨i,i₁,k,z,noil_prefix g h i₂ a w,v,l,_,_,j,lustring_suffix a o⟩
  exact Or.inr (panne_short g h u w a f e o b v j)

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

/-- Exponential loss for all dates at once. The Bernoulli bound allows
the ratio to be chosen as a rational depending only on the block size. -/
lemma panne_rate (u : 0 < K) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ 1/2 ≤ β^K := by
  let β := (1:ℝ)+ -1/(2*K)
  have f : (1:ℝ) ≤ K := by exact_mod_cast u
  have e : (-1:ℝ)< -1/(2*K) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have i : -1/(2*(K:ℝ)) < 0 := by
    rw [div_lt_iff₀ (by positivity)];norm_num
  refine ⟨β,by unfold β;linarith,by unfold β;linarith,?_⟩
  have v := one_add_mul_le_pow (show (-2:ℝ) ≤ -1/(2*K) by linarith) K
  exact (le_of_eq (by field_simp;ring)).trans v

lemma panne_decay (u : 0 < K) (j : K*(p+1) ≤ m)
    (b : 0 < β) (h : β < 1) (c : 1/2 ≤ β^K) :
    ((m:ℝ)+1)*3^p ≤ (K:ℝ)*β^m*2^(6*(m/K)) := by
  let r := m/K
  have a : p+1 ≤ r := (Nat.le_div_iff_mul_le u).mpr ((mul_comm _ _).le.trans j)
  have l : m+1 ≤ K*(r+1) := Nat.lt_mul_div_succ m u
  have k : (m:ℝ)+1 ≤ K*(2:ℝ)^r := by
    exact_mod_cast l.trans (Nat.mul_le_mul_left K (Nat.lt_two_pow_self (n:=r)))
  have o : m ≤ K*(3*r) := by
    exact (Nat.le_succ m).trans (l.trans (Nat.mul_le_mul_left K (by omega)))
  have z : (1/2:ℝ)^(3*r) ≤ β^m := by
    refine (pow_le_pow_left₀ (by norm_num) c _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one b.le h.le o
  have t := ninon_three (show p ≤ r by omega)
  calc
    _ ≤ (K*2^r)*(2:ℝ)^(2*r) := by gcongr
    _ = (K:ℝ)*(1/2)^(3*r)*2^(6*r) := by
      rw [mul_assoc,← pow_add,show r+2*r=3*r by omega,show 6*r=3*r+3*r by omega,pow_add,
        one_div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by positivity))
      (by positivity)

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

noncomputable def panneSites (C : ℝ) (K L y m q : ℕ) :=
  (coutilCell C m q y).filter (PanneCut C K L y m q)

lemma panne_sites (v : TiltBlock C α L) (K y m q : ℕ) :
    ((panneSites C K L y m q).card:ℝ)*2^(6*(m/K)) ≤
      (1/(1-C)+2)*coutilR m q := by
  let S := panneSites C K L y m q
  let r := m/K
  have g := v.toTiltMoment.toTiltSlope
  have e := sub_pos.mpr g.short
  have f := coutil_pos m q
  rcases S.eq_empty_or_nonempty with j|⟨z,h⟩
  · change (S.card:ℝ)*_ ≤ _
    rw [j,card_empty,Nat.cast_zero,zero_mul];positivity
  have k : (2:ℝ)^(L*r) ≤ coutilR m q := (mem_filter.mp h).2.2.1
  obtain ⟨a,U,_,l,b⟩ := coutil_box S (coutilR m q*y) (1/(1-C)*coutilR m q)
    (show 0<3^0*2^(L*r) by positivity) (by positivity)
    (fun _ x => orlon_span (mem_filter.mp x).2.1 g)
  have w : S ⊆ (ninonBlock 0 L r a U).filter (TiltRare C L r) := by
    intro x h
    exact mem_filter.mpr ⟨l h,(mem_filter.mp h).2.2.2⟩
  have d := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card w)) (show (0:ℝ) ≤ 2^(6*r) by positivity)).trans (TiltBlock.ninon v 0 r a U)
  refine d.trans ?_
  push_cast at b
  simp only [pow_zero,one_mul] at b ⊢
  linarith only [k,b]

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

lemma panne_weight (v : TiltBlock C α L) (u : 0 < K) (j : K*(p+1) ≤ m)
    (b : 0 < β) (h : β < 1) (c : 1/2 ≤ β^K) (y q : ℕ) :
    ((m:ℝ)+1)*3^p*((panneSites C K L y m q).card:ℝ) ≤
      K*β^m*((1/(1-C)+2)*coutilR m q) := by
  let S := panneSites C K L y m q
  have a := panne_decay u j b h c
  have d := panne_sites v K y m q
  refine (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg S.card)).trans ?_
  rw [mul_right_comm _ (2^(6*(m/K)):ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left d (by positivity)

def PanneCost (C B : ℝ) :=
  ∀ (N y : ℕ), 0 < y → ∀ S : Finset ℕ,
    S ⊆ Icc 1 N → (∀ x ∈ S, CoutilVisit C y x) → (S.card:ℝ)*y ≤ B*N

lemma panne_charge (g : TiltSlope C) (w : TiltRoom C ρ y)
    (a : PanneCost C B) (v : CoutilAt C m q y z) (p : ℕ)
    (h : S ⊆ Icc 1 N) (d : ∀ x ∈ S, CoutilVisit C z x) :
    3^p*(S.card:ℝ)*y ≤ 3^p*(2*B*N)/coutilR m q := by
  have l := lustring_half g w v
  have c := a N z (lustring_pos g w v) S h d
  rw [le_div_iff₀ (coutil_pos ..)]
  linarith only [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 3^p*S.card by positivity),
    mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ 3^p by positivity)]

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

noncomputable def panneBudget (B C : ℝ) (K : ℕ) :=
  2*B*K*(1/(1-C)+2)

lemma panne_budget (d : 0 < B) (h : C < 1) (u : 0 < K) :
    0 < panneBudget B C K := by
  have v := sub_pos.mpr h
  unfold panneBudget
  positivity

lemma panne_row (v : TiltBlock C α L) (u : 0 < K) (j : K*(p+1) ≤ m)
    (b : 0 < β) (h : β < 1) (c : 1/2 ≤ β^K) (w : TiltRoom C ρ y)
    (a : PanneCost C B) (d : 0 < B)
    (l : S ⊆ Icc 1 N) (f : ∀ x ∈ S, ∃ z, PanneCut C K L y m q z ∧ CoutilVisit C z x) :
    3^p*(S.card:ℝ)*y ≤ panneBudget B C K*N*β^m/((m:ℝ)+1) := by
  let A := fun z => S.filter (CoutilVisit C z)
  have g : S ⊆ (panneSites C K L y m q).biUnion A := by
    intro x e
    obtain ⟨z,z₁,z₂⟩ := f x e
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨coutil_cell.mpr z₁.1,z₁⟩,
      mem_filter.mpr ⟨e,z₂⟩⟩
  have t := v.toTiltMoment.toTiltSlope
  have e : ∀ z ∈ panneSites C K L y m q,
      3^p*((A z).card:ℝ)*y ≤ 3^p*(2*B*N)/coutilR m q := by
    intro z f
    exact panne_charge t w a (coutil_cell.mp (mem_filter.mp f).1) p
      ((filter_subset ..).trans l) (fun _ x => (mem_filter.mp x).2)
  refine (jaconet_union A (f:=fun _ => 3^p*(2*B*N)/coutilR m q) g e).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (coutil_pos ..) (by positivity)]
  have k := panne_weight v u j b h c y q
  unfold panneBudget
  linarith only [mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 2*B*N by positivity)]

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

def PanneDate (C : ℝ) (K L y p m x : ℕ) :=
  K*(p+1) ≤ m ∧ ∃ q ≤ m, ∃ z, PanneCut C K L y m q z ∧ CoutilVisit C z x

lemma panne_layer (v : TiltBlock C α L) (u : 0 < K)
    (b : 0 < β) (h : β < 1) (c : 1/2 ≤ β^K) (w : TiltRoom C ρ y)
    (a : PanneCost C B) (d : 0 < B)
    (l : S ⊆ Icc 1 N) (f : ∀ x ∈ S, PanneDate C K L y p m x) :
    3^p*(S.card:ℝ)*y ≤ panneBudget B C K*N*β^m := by
  rcases S.eq_empty_or_nonempty with j|⟨x,k⟩
  · have r := panne_budget d v.short u
    rw [j,card_empty,Nat.cast_zero,mul_zero,zero_mul];positivity
  have j := (f x k).1
  let A := fun q => S.filter fun x => ∃ z, PanneCut C K L y m q z ∧ CoutilVisit C z x
  have r : S ⊆ (range (m+1)).biUnion A := by
    intro x e
    obtain ⟨q,z₁,z₂⟩ := (f x e).2
    exact mem_biUnion.mpr ⟨q,mem_range.mpr (by omega),mem_filter.mpr ⟨e,z₂⟩⟩
  have z : ∀ q ∈ range (m+1),
      3^p*((A q).card:ℝ)*y ≤ panneBudget B C K*N*β^m/((m:ℝ)+1) := by
    intro q _
    exact panne_row (q:=q) v u j b h c w a d ((filter_subset ..).trans l)
      (fun _ x => (mem_filter.mp x).2)
  refine (jaconet_union A (f:=fun _ => panneBudget B C K*N*β^m/((m:ℝ)+1)) r z).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
  field_simp

lemma panne_tail (b : 0 < β) (h : β < 1) (l : D ≤ t) :
    (∑ i ∈ Ico D t, β^i) ≤ β^D/(1-β) := by
  have g := sub_pos.mpr h
  let f := fun i : ℕ => β^i/(1-β)
  have e : ∀ i, β^i = f i-f (i+1) := by
    intro i
    unfold f
    rw [pow_succ]
    field_simp
  have a : (∑ i ∈ Ico D t, β^i) = ∑ i ∈ Ico D t, (f i-f (i+1)) :=
    sum_congr rfl fun i _ => e i
  rw [a,sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ l,neg_sub]
  exact sub_le_self _ (by unfold f;positivity)

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

/-- The suffix after the peak can be short. Its distance from a
previous minimum then pays for both the trits and the odd count. -/
theorem panne_loss (v : TiltBlock C α L) (u : 0 < K)
    (b : 0 < β) (h : β < 1) (c : 1/2 ≤ β^K) (w : TiltRoom C ρ y)
    (a : PanneCost C B) (d : 0 < B) (f : ∀ x ∈ S, PanneShort C K L N y p D x) :
    3^p*(S.card:ℝ)*y ≤ panneBudget B C K*N*(β^D/(1-β)) := by
  obtain ⟨t,z,r⟩ : ∃ t ≥ D, ∀ x ∈ S, ∃ m ∈ Ico D t, PanneDate C K L y p m x := by
    refine Eventually.exists ((eventually_ge_atTop D).and ((eventually_all_finset S).mpr ?_))
    intro x e
    obtain ⟨m,l,j⟩ := (f x e).2
    filter_upwards [eventually_gt_atTop m] with t k
    exact ⟨m,mem_Ico.mpr ⟨l,k⟩,j⟩
  let A := fun m => S.filter (PanneDate C K L y p m)
  have g : S ⊆ (Ico D t).biUnion A := by
    intro x e
    obtain ⟨m,l,j⟩ := r x e
    exact mem_biUnion.mpr ⟨m,l,mem_filter.mpr ⟨e,j⟩⟩
  have l : S ⊆ Icc 1 N := fun _ e => (f _ e).1
  have e := panne_budget d v.short u
  have j := mul_le_mul_of_nonneg_left (panne_tail b h z)
    (show (0:ℝ) ≤ panneBudget B C K*N by positivity)
  rw [mul_sum] at j
  refine (jaconet_union A (f:=fun m => panneBudget B C K*N*β^m) g ?_).trans j
  intro m _
  exact panne_layer (m:=m) v u b h c w a d ((filter_subset ..).trans l)
    (fun _ k => (mem_filter.mp k).2)

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

def PannePeak (C : ℝ) (M y x : ℕ) :=
  ∃ t q, CoutilAt C t q y x ∧ ∃ i ≤ t, M ≤ T^[i] x

lemma panne_first (l : x < M) (b : PannePeak C M y x) :
    ∃ t q, CoutilAt C t q y x ∧ ∃ i ≤ t, M ≤ T^[i] x ∧ T^[i] x ≤ 2*M := by
  obtain ⟨t,q,a,o⟩ := b
  let i := Nat.find o
  have f := Nat.find_spec o
  change i ≤ t ∧ M ≤ T^[i] x at f
  refine ⟨t,q,a,i,f.1,f.2,?_⟩
  have h : 0 < i := by
    by_contra! e
    rw [show i=0 by omega,Function.iterate_zero_apply] at f
    omega
  have j : T^[i-1] x < M := by
    by_contra! u
    exact (Nat.find_min o (show i-1 < i by omega)) ⟨by omega,u⟩
  have r := panne_growth (T^[i-1] x) 1
  rw [← Function.iterate_add_apply,show 1+(i-1)=i by omega,pow_one] at r
  exact r.trans (Nat.mul_le_mul_left _ j.le)

lemma panne_peak_split (g : TiltSlope C) (h : C^H ≤ 1/2) (u : PanneClock H K L)
    (w : TiltRoom C ρ y) (f : x ∈ Icc 1 N) (e : 0 < D)
    (b : 2^((2*H+K)*(p+1))*y ≤ N) (z : x%3^p=s)
    (v : PannePeak C (2^D*N) y x) :
    (∃ i ≥ D, JaconetLong C H N (2^D*N) y p s i x) ∨ PanneShort C K L N y p D x := by
  obtain ⟨r,l⟩ := mem_Icc.mp f
  have t := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ (by decide : 1 < 2) e.ne') (r.trans l)
  rw [one_mul] at t
  obtain ⟨_,_,a,_,o,k₁,k₂⟩ := panne_first (l.trans_lt t) v
  exact panne_split g h u w a f e o b z k₁ k₂

lemma panne_extend (a : NinonBound C B H) (h : H ≤ L) : NinonBound C B L := by
  intro N y p s n z w e S u v
  refine a N y p s n z w e S u ?_
  intro x o
  obtain ⟨c,t,q,r,d⟩ := v x o
  exact ⟨c,t,q,(Nat.mul_le_mul_right _ h).trans r,d⟩

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

lemma panne_combine (v : TiltBlock C α L) (h : C^H ≤ 1/2) (u : PanneClock H K L)
    (w : TiltRoom C ρ y) (a : PanneCost C B) (d : 0 < B)
    (b : 0 < β) (h₁ : β < 1) (c : 1/2 ≤ β^K) (e : 0 < D)
    (z : NinonBound C X H) (r : 0 < X)
    (o : 2^((2*H+K)*(p+1))*y ≤ N)
    (f : ∀ x ∈ S, x ∈ Icc 1 N ∧ x%3^p=s ∧ PannePeak C (2^D*N) y x) :
    3^p*(S.card:ℝ)*y ≤ 4*X*N*meltonTail C α D + panneBudget B C K*N*(β^D/(1-β)) := by
  let P := fun x => ∃ i ≥ D, JaconetLong C H N (2^D*N) y p s i x
  have g := v.toTiltMoment.toTiltSlope
  have i := tilt_room_pos g w
  have j := lt_of_lt_of_le (by positivity) o
  have m := jaconet_loss z r v.toTiltMoment j (Nat.le_mul_of_pos_left N (by positivity))
    i w.twice (S:=S.filter P) (p:=p) (s:=s) (D:=D) (M:=2^D*N)
    (fun _ k => (mem_filter.mp k).2)
  have k : ∀ x ∈ S.filter (fun x => ¬P x), PanneShort C K L N y p D x := by
    intro x q
    obtain ⟨l,t⟩ := mem_filter.mp q
    obtain ⟨y₁,y₂,y₃⟩ := f x l
    exact (panne_peak_split g h u w y₁ e o y₂ y₃).resolve_left t
  have p₁ := panne_loss v u.positive b h₁ c w a d k
  rw [← card_filter_add_card_filter_not (s:=S) P,Nat.cast_add,mul_add,add_mul]
  exact add_le_add m p₁

end CollatzConjecture.Ceiling.TernaryRecordPeakTail

namespace CollatzConjecture.Ceiling.TernaryRecordPeakTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongRecordResidues GeometricSurvivalTail LongSuffixPeakLoss
open SquareRootClock (shortcut_affine_bounds shortcut_positive)
open JointGridLaw (odds_count)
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

structure PanneBound (C Y ε : ℝ) (A : ℕ) : Prop where
  positive : 0 < Y
  rate : 0 < ε
  short : ε < 1
  loss : ∀ (ρ : ℝ) (N y p s D : ℕ), TiltRoom C ρ y → 0 < D →
    2^(A*(p+1))*y ≤ N → ∀ S : Finset ℕ,
    (∀ x ∈ S, x ∈ Icc 1 N ∧ x%3^p=s ∧ PannePeak C (2^D*N) y x) →
    3^p*(S.card:ℝ)*y ≤ Y*N*ε^D

/-- At fixed slope the ratio and the prefactor are independent of
all sample and record data, even the number of specified trits. -/
theorem panne_bound (g : TiltSlope C) (a : CoutilSlope C) :
    ∃ Y ε A, PanneBound C Y ε A := by
  obtain ⟨α,m⟩ := TiltSlope.moment g
  obtain ⟨L,v⟩ := TiltMoment.block m
  obtain ⟨X,J,r,_,z⟩ := ninon_bound g a
  obtain ⟨B,d,w⟩ := coutil_visit a
  obtain ⟨H₀,_,f⟩ := noil_slow g
  let H := max J H₀
  obtain ⟨K,u⟩ := panne_clock H L
  obtain ⟨β,b,h,c⟩ := panne_rate u.positive
  obtain ⟨l,j⟩ := melton_gap m
  have i := sub_pos.mpr j
  have o := sub_pos.mpr h
  have k := panne_budget d g.short u.positive
  let Y := 4*X*((2:ℝ)^α/(1-meltonRatio C α))
  let Z := panneBudget B C K/(1-β)
  have y₁ : 0 < Y := by unfold Y;positivity
  have z₁ : 0 < Z := by unfold Z;positivity
  have d₁ : C^H ≤ 1/2 :=
    (pow_le_pow_of_le_one g.pos.le g.short.le (le_max_right ..)).trans f
  refine ⟨Y+Z,max (meltonRatio C α) β,2*H+K,by positivity,l.trans_le (le_max_left ..),
    max_lt j h,?_⟩
  intro ρ N y p s D t e q S t₁
  refine (panne_combine v d₁ u t w d b h c e (panne_extend z (le_max_left ..)) r q t₁).trans ?_
  have y₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le (le_max_left _ β) D)
    (show (0:ℝ) ≤ Y*N by positivity)
  have z₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ b.le (le_max_right (meltonRatio C α) _) D)
    (show (0:ℝ) ≤ Z*N by positivity)
  rw [add_mul,add_mul]
  exact (le_of_eq (by unfold Y Z meltonTail;ring)).trans (add_le_add y₂ z₂)

end CollatzConjecture.Ceiling.TernaryRecordPeakTail
