import Collatz.Community.Ledger.LocalDescentLower
import Collatz.Community.Ledger.InverseRecordEquidistribution
import Collatz.Community.Ledger.GeometricSurvivalTail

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
# Origin classes in the crossing strip and the loss at long suffixes

Two steps of n-d917485ba7, building on the inverse floor argument
from Alfred Rossi and Matthew Hart and on ProgressionErasure.

* noil_supply. For each positive y prime to 3 choose z=2^j*y with
  j bounded in terms of C and the room parameter alone. For every p,
  every class mod 3^p and N >= 2^(H*(p+1))*z the crossing strip
  supplies at least a constant times N/(3^p z) starts in [N/4,N].
  noil_clock gives a time bound of order log(N/z)+1.
* jaconet_loss. Look at any starts through N in this class reaching
  [M,2M] at a date i>=D with 2^i <= x, followed by a record to z of
  length at least H'*(i+p+1). For M >= N and sufficiently large z,
  their count is O(meltonTail C a D * N / (3^p z)). The bound is
  uniform in all the integer parameters. The moment a, scales and
  constants come from TiltedBranchBalance and LongRecordResidues.

Short suffixes require a different estimate before imposing the
ordinary ceiling. No claim on either open Collatz step.
-/

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

lemma noil_slice (g : TiltSlope C) (h : C < ρ) (o : ρ < 1)
    (w : TiltRoom C ρ y) (p s k n : ℕ) (U₀ : ℝ) :
    ((ninonSlice p s (scaleOrigins C U₀ y k n)).card:ℝ) =
    ∑ i ∈ range n, ((ninonSlice p s (tiltDeck C U₀ y (k+i+1))).card:ℝ) := by
  unfold ninonSlice scaleOrigins
  rw [← Nat.cast_sum,filter_biUnion]
  congr 1
  refine card_biUnion ?_
  intro i _ j _ e
  apply Finset.disjoint_left.mpr
  intro x a b
  obtain ⟨_,_,_,v⟩ := tilt_deck.mp (mem_filter.mp a).1
  obtain ⟨_,_,_,z⟩ := tilt_deck.mp (mem_filter.mp b).1
  have u := lustring_unique g h o w v z
  exact e (by omega)

/-- A family all of whose starts have the requested trits and reach
the same elevated target in the normalized crossing band. No ceiling
on the intermediate sites has yet been imposed. -/
def NoilBand (C : ℝ) (N y p s x : ℕ) :=
  x ∈ Icc 1 N ∧ N ≤ 4*x ∧ x%3^p=s ∧
  ∃ t q, CoutilAt C t q y x ∧ coutilR t q*(y:ℝ) < N

lemma noil_band (g : TiltSlope C) (w : TiltRoom C ρ y)
    (f : 2*U₀*(y:ℝ)=N) (m : x ∈ ninonSlice p s (scaleOrigins C U₀ y k n)) :
    NoilBand C N y p s x := by
  obtain ⟨a,e⟩ := mem_filter.mp m
  obtain ⟨i,_,u⟩ := mem_biUnion.mp a
  obtain ⟨q,b,c,v⟩ := tilt_deck.mp u
  refine ⟨scale_below g w f.le u,?_,e,_,_,v,?_⟩
  · have l := (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)).trans (lustring_half g w v)
    exact_mod_cast (show (N:ℝ) ≤ 4*x by linarith only [f,l])
  exact (mul_lt_mul_of_pos_right c (Nat.cast_pos.mpr (tilt_room_pos g w))).trans_eq f

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

lemma noil_dates (d : 0 < y)
    (a : (2:ℕ)^((L+k+2)*(p+1))*y ≤ N) :
    (2:ℝ)^k < N/(2*(y:ℝ)) ∧ (2:ℝ)^(L*(p+1)) ≤ N/(2*(y:ℝ)) := by
  have b : (2:ℝ)^((L+k+2)*(p+1))*y ≤ N := by exact_mod_cast a
  have l : k+1 < (L+k+2)*(p+1) :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right (L+k+2) (by omega))
  have u : L*(p+1)+1 ≤ (L+k+2)*(p+1) := by rw [add_mul,add_mul];omega
  rw [lt_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
    ← mul_assoc,← mul_assoc,← pow_succ,← pow_succ]
  exact ⟨(mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) l)
    (by positivity)).trans_le b,(mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) u) (by positivity)).trans b⟩

lemma noil_price (a : 0 < N)
    (w : δ ≤ 3^p*(S.card:ℝ)/(N/(2*(y:ℝ)))+Z)
    (z : Z ≤ δ/2) :
    δ/4*N ≤ 3^p*(S.card:ℝ)*y := by
  have r : δ/2 ≤ 3^p*(S.card:ℝ)/(N/(2*(y:ℝ))) := by linarith
  rw [div_div_eq_mul_div,le_div_iff₀ (by positivity)] at r
  linarith

lemma noil_count (g : TencelVariation C Z L) (v : TiltBalance C B H)
    (j : TiltMoment C α) (w : H ≤ k) (d : 0 < k)
    (h : C < ρ) (o : ρ < 1) (u : TiltRoom C ρ y)
    (i : δ ≤ tiltSeed C α y k) (z : (B+2*Z)/(k:ℝ)^2 ≤ δ/2)
    (e : s < 3^p) (a : (2:ℕ)^((L+k+2)*(p+1))*y ≤ N) :
    ∃ S : Finset ℕ, (∀ x ∈ S, NoilBand C N y p s x) ∧
      δ/4*N ≤ 3^p*(S.card:ℝ)*y := by
  have c := v.toTiltSlope
  have l := tilt_room_pos c u
  have r : 0 < N := lt_of_lt_of_le (by positivity) a
  obtain ⟨m,n⟩ := noil_dates l a
  obtain ⟨U,b⟩ := TencelVariation.crossing g v j w d m n e y
  have f : (2:ℝ)*(N/(2*(y:ℝ)))*y=N := by field_simp
  rw [← noil_slice c h o u] at b
  exact ⟨_,fun _ k => noil_band c u f k,noil_price r (i.trans b) z⟩

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

structure NoilSupply (C ρ δ : ℝ) (H J : ℕ) : Prop where
  positive : 0 < δ
  width : 0 < H
  supply : ∀ y : ℕ, 0 < y → ¬3 ∣ y → ∃ j ≤ J,
    TiltRoom C ρ (2^j*y) ∧ ∀ N p s : ℕ, s < 3^p → 2^(H*(p+1))*(2^j*y) ≤ N →
      ∃ S : Finset ℕ, (∀ x ∈ S, NoilBand C N (2^j*y) p s x) ∧
        δ*N ≤ 3^p*(S.card:ℝ)*(↑(2^j*y:ℕ):ℝ)

/-- The target lift is chosen once per unit, independently of the size
of the sample, the origin modulus and the class within that modulus. -/
theorem noil_supply (g : TiltSlope C) (h : C < ρ) (o : ρ < 1) :
    ∃ δ H J, NoilSupply C ρ δ H J := by
  obtain ⟨α,a⟩ := TiltSlope.moment g
  obtain ⟨B,H,v⟩ := TiltSlope.balance g
  obtain ⟨Z,L,b⟩ := tencel_equity g
  have f := TiltMoment.floor_pos a
  obtain ⟨k,d,r,t,w⟩ := lustring_choose (B:=B+2*Z) (X:=0) f H
  norm_num only [mul_zero,add_zero,one_mul] at w
  obtain ⟨M,m⟩ := tilt_room g h
  obtain ⟨J,u⟩ := TiltMoment.seed a d t M
  refine ⟨tiltFloor C α/4,L+k+2,J,by positivity,by omega,?_⟩
  intro y l e
  obtain ⟨j,i,c,p⟩ := u y l e
  exact ⟨j,i,m _ c,fun _ _ _ z n => noil_count b v a r d h o (m _ c) p w z n⟩

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

lemma noil_slow (g : TiltSlope C) :
    ∃ H : ℕ, 0 < H ∧ C^H ≤ 1/2 := by
  obtain ⟨H,d⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/2 by norm_num) g.short
  cases H with
  | zero => norm_num at d
  | succ H => exact ⟨_,by omega,d.le⟩

lemma noil_ratio (g : TiltSlope C) (d : C^H ≤ 1/2) (u : H*i ≤ t) :
    C^t*(2:ℝ)^i ≤ 1 := by
  have v := pow_le_pow_of_le_one g.pos.le g.short.le u
  rw [pow_mul] at v
  have b := v.trans (pow_le_pow_left₀ (pow_nonneg g.pos.le H) d i)
  refine (mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^i by positivity)).trans_eq ?_
  rw [← mul_pow];norm_num

lemma noil_scale (g : TiltSlope C) (d : C^H ≤ 1/2) (u : H*i ≤ t)
    (a : CoutilAt C t q y x) : (2:ℝ)^i ≤ coutilR t q :=
  le_of_mul_le_mul_left ((noil_ratio g d u).trans a.large) (pow_pos g.pos t)

lemma noil_prefix (g : TiltSlope C) (d : C^H ≤ 1/2) (u : H*i ≤ t)
    (a : CoutilAt C t q y x) (w : TiltRoom C ρ y) : (2:ℕ)^i ≤ x := by
  exact_mod_cast (noil_scale g d u a).trans (orlon_big g a w.large)

theorem noil_clock (g : TiltSlope C) (d : C^H ≤ 1/2) (l : 0 < y)
    (a : CoutilAt C t q y x) (v : coutilR t q*(y:ℝ) < N) :
    t < H*(Nat.log 2 (N/y)+1) := by
  by_contra! h
  have i := (mul_le_mul_of_nonneg_right (noil_scale g d h a) (Nat.cast_nonneg y)).trans v.le
  have u : (2:ℕ)^(Nat.log 2 (N/y)+1)*y ≤ N := by exact_mod_cast i
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N/y)).not_ge
    ((Nat.le_div_iff_mul_le l).mpr u)

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

lemma jaconet_shift (l : x%2^i=a) :
    shortcutOddCount i x=shortcutOddCount i a ∧
    T^[i] x=T^[i] a+3^shortcutOddCount i a*(x/2^i) := by
  have b := Nat.mod_add_div x (2^i)
  rw [l] at b
  constructor
  · exact (congrArg (shortcutOddCount i) b.symm).trans (shortcutOddCount_add_pow ..)
  exact (congrArg (T^[i]) b.symm).trans (shortcutIterate_add_two_pow_mul ..)

lemma jaconet_inj (l : x%2^i=a) (m : y%2^i=a) (u : T^[i] x=T^[i] y) : x=y := by
  rw [(jaconet_shift l).2,(jaconet_shift m).2] at u
  have b := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel u)
  have f := Nat.mod_add_div x (2^i)
  rw [l,b,← m,Nat.mod_add_div] at f
  exact f.symm

lemma jaconet_digits (l : x%2^i=a) (m : y%2^i=a) (u : x%3^p=y%3^p) :
    T^[i] x%3^(shortcutOddCount i a+p)=T^[i] y%3^(shortcutOddCount i a+p) := by
  have b := Nat.mod_add_div x (2^i)
  have d := Nat.mod_add_div y (2^i)
  rw [l] at b
  rw [m] at d
  have j : a + 2^i*(x/2^i) ≡ a + 2^i*(y/2^i) [MOD 3^p] := by rw [b,d];exact u
  have c := (show Nat.Coprime 3 2 by decide).pow p i
  have r := (Nat.ModEq.add_left_cancel' a j).cancel_left_of_coprime c
  rw [(jaconet_shift l).2,(jaconet_shift m).2,pow_add]
  exact (r.mul_left' _).add_left _

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

/-- Height M is observed at shortcut date i and the remaining segment
is long compared with the prefix and all p digits together. -/
def JaconetLong (C : ℝ) (H N M y p s i x : ℕ) :=
  x ≤ N ∧ x%3^p=s ∧ 2^i ≤ x ∧ M ≤ T^[i] x ∧ T^[i] x ≤ 2*M ∧
  ∃ l q, H*(i+p+1) ≤ l ∧ CoutilAt C l q y (T^[i] x)

lemma jaconet_affine (l : x%2^i=a) (m : JaconetLong C H N M y p s i x) :
    2^i*M ≤ 2*3^shortcutOddCount i a*N := by
  obtain ⟨u,_,b,h,_⟩ := m
  have v := (shortcut_affine_bounds x i).2
  rw [odds_count,(jaconet_shift l).1] at v
  refine ((Nat.mul_le_mul_left _ h).trans v).trans ?_
  exact (Nat.mul_le_mul_left _ (by omega : x+2^i ≤ 2*N)).trans_eq (by ring)

lemma jaconet_image (g : NinonBound C B H)
    (l : 0 < M) (d : 0 < y) (w : 2*(1/(1-C)) ≤ (y:ℝ))
    (v : ∀ x ∈ S, JaconetLong C H N M y p s i x) (h : ∀ x ∈ S, x%2^i=a)
    (r : S.Nonempty) :
    3^(shortcutOddCount i a+p)*(S.card:ℝ)*y ≤ B*(2*M) := by
  obtain ⟨z,k⟩ := r
  let u := T^[i] z%3^(shortcutOddCount i a+p)
  have f := g (2*M) y (shortcutOddCount i a+p) u (by positivity) d w
    (Nat.mod_lt _ (by positivity)) (S.image (T^[i]))
  have b : (S.image (T^[i])).card=S.card := card_image_iff.mpr (fun x c y t e =>
    jaconet_inj (h x c) (h y t) e)
  rw [b,Nat.cast_mul,Nat.cast_ofNat] at f
  apply f
  · intro j o
    obtain ⟨x,c,rfl⟩ := mem_image.mp o
    exact (v x c).2.2.2.2.1
  intro j o
  obtain ⟨x,c,rfl⟩ := mem_image.mp o
  have b₁ := v x c
  obtain ⟨t,q,o,e⟩ := b₁.2.2.2.2.2
  refine ⟨jaconet_digits (h x c) (h z k) (b₁.2.1.trans (v z k).2.1.symm),t,q,?_,e⟩
  have k₁ := shortcutOddCount_le i a
  exact (Nat.mul_le_mul_left H (by omega : shortcutOddCount i a+p+1 ≤ i+p+1)).trans o

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

lemma jaconet_price (g : 0 < B) (a : (2:ℕ)^i*M ≤ 2*3^q*N)
    (b : 3^(q+p)*(S.card:ℝ)*y ≤ B*(2*M)) :
    3^p*(S.card:ℝ)*y ≤ 4*B*N/(2:ℝ)^i := by
  have v : (2:ℝ)^i*M ≤ 2*3^q*N := by exact_mod_cast a
  rw [pow_add] at b
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<3^q by positivity)
  linarith only [mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^i by positivity),
    mul_le_mul_of_nonneg_left v g.le]

noncomputable def jaconetDigits (i : ℕ) :=
  (range (2^i)).filter fun a => 2^i ≤ 2*3^shortcutOddCount i a

lemma jaconet_digit (u : 0 < N) (b : N ≤ M) (l : x%2^i=a)
    (m : JaconetLong C H N M y p s i x) : a ∈ jaconetDigits i := by
  have e := (Nat.mul_le_mul_left _ b).trans (jaconet_affine l m)
  exact mem_filter.mpr ⟨mem_range.mpr (l ▸ Nat.mod_lt x (show 0 < 2^i by positivity)),
    Nat.le_of_mul_le_mul_right e u⟩

lemma jaconet_fiber (g : NinonBound C B H) (b : 0 < B)
    (l : 0 < M) (d : 0 < y) (w : 2*(1/(1-C)) ≤ (y:ℝ))
    (v : ∀ x ∈ S, JaconetLong C H N M y p s i x) (h : ∀ x ∈ S, x%2^i=a) :
    3^p*(S.card:ℝ)*y ≤ 4*B*N/(2:ℝ)^i := by
  rcases S.eq_empty_or_nonempty with j|j
  · rw [j,card_empty,Nat.cast_zero,mul_zero,zero_mul];positivity
  obtain ⟨x,c⟩ := j
  exact jaconet_price b (jaconet_affine (h x c) (v x c))
    (jaconet_image g l d w v h ⟨x,c⟩)

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

lemma jaconet_weight (g : TiltMoment C α) (h : a ∈ jaconetDigits i) :
    ((2*C)^α)^i ≤ (2:ℝ)^α*((3:ℝ)^α)^shortcutOddCount i a := by
  have b := g.pos
  rw [Real.rpow_pow_comm (by positivity),Real.rpow_pow_comm (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ g.power.le
  have l : (2:ℝ)^i ≤ 2*3^shortcutOddCount i a := by exact_mod_cast (mem_filter.mp h).2
  exact (pow_le_pow_left₀ (by positivity) (by linarith only [g.short] : 2*C ≤ 2) i).trans l

theorem jaconet_fair (g : TiltMoment C α) (i : ℕ) :
    ((jaconetDigits i).card:ℝ)/2^i ≤ (2:ℝ)^α*meltonRatio C α^i := by
  let V := (3:ℝ)^α
  let W := (2*C)^α
  have b := g.pos
  have k : 0 < W := by unfold W; positivity
  have v : 0 < V := by unfold V; positivity
  have d := sum_shortcutOddCount_pow_dyadic V i 1
  rw [mul_one,one_smul] at d
  have a : ((jaconetDigits i).card:ℝ)*W^i ≤ 2^α*(1+V)^i := by
    calc
      _ = ∑ _x ∈ jaconetDigits i, W^i := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ jaconetDigits i, 2^α*V^shortcutOddCount i x :=
        sum_le_sum fun _ h => jaconet_weight g h
      _ ≤ ∑ x ∈ range (2^i), 2^α*V^shortcutOddCount i x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = _ := by rw [← mul_sum,d]
  change ((jaconetDigits i).card:ℝ)/2^i ≤ 2^α*((1+V)/(2*W))^i
  rw [div_pow,mul_pow,mul_comm ((2:ℝ)^i),← mul_div_assoc,← div_div,
    div_le_div_iff_of_pos_right (by positivity)]
  exact (le_div_iff₀ (by positivity)).mpr a

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

lemma jaconet_union (A : ℕ → Finset ℕ) (g : S ⊆ G.biUnion A)
    (u : ∀ i ∈ G, 3^p*((A i).card:ℝ)*y ≤ f i) :
    3^p*(S.card:ℝ)*y ≤ ∑ i ∈ G, f i := by
  have v := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card g).trans (card_biUnion_le ..))
  rw [Nat.cast_sum] at v
  refine le_trans ?_ (sum_le_sum u)
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by positivity)) (by positivity)

theorem jaconet_layer (g : NinonBound C B H) (b : 0 < B) (a : TiltMoment C α)
    (n : 0 < N) (l : N ≤ M) (d : 0 < y) (w : 2*(1/(1-C)) ≤ (y:ℝ))
    (v : ∀ x ∈ S, JaconetLong C H N M y p s i x) :
    3^p*(S.card:ℝ)*y ≤ 4*B*N*((2:ℝ)^α*meltonRatio C α^i) := by
  let A := fun u => S.filter fun x => x%2^i=u
  have h : S ⊆ (jaconetDigits i).biUnion A := by
    intro x m
    exact mem_biUnion.mpr ⟨_,jaconet_digit n l rfl (v x m),mem_filter.mpr ⟨m,rfl⟩⟩
  have e : ∀ u ∈ jaconetDigits i, 3^p*((A u).card:ℝ)*y ≤ 4*B*N/(2:ℝ)^i := by
    intro u _
    exact jaconet_fiber g b (n.trans_le l) d w (fun x c => v x (mem_filter.mp c).1)
      (fun x c => (mem_filter.mp c).2 : ∀ x ∈ A u, x%2^i=u)
  refine (jaconet_union A (f:=fun _ => 4*B*N/(2:ℝ)^i) h e).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (jaconet_fair a i) (show (0:ℝ) ≤ 4*B*N by positivity))

end CollatzConjecture.Ceiling.LongSuffixPeakLoss

namespace CollatzConjecture.Ceiling.LongSuffixPeakLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential InverseTiltSeed LocalDescentLower LongRecordResidues InverseRecordEquidistribution GeometricSurvivalTail
open SquareRootClock (shortcut_affine_bounds)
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

lemma jaconet_tail (g : TiltMoment C α) (h : D ≤ t) :
    (∑ i ∈ Ico D t, (2:ℝ)^α*meltonRatio C α^i) ≤ meltonTail C α D := by
  let f := meltonTail C α
  have b : ∀ i, (2:ℝ)^α*meltonRatio C α^i = f i-f (i+1) := by
    intro i
    have u := sub_pos.mpr (melton_gap g).2
    unfold f meltonTail
    rw [pow_succ]
    field_simp
  simp_rw [b]
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ h,neg_sub]
  exact sub_le_self _ (melton_nn g t)

/-- All peaks followed by a sufficiently long suffix. The estimate
charges a start once even if it admits many qualifying dates. -/
theorem jaconet_loss (g : NinonBound C B H) (b : 0 < B) (a : TiltMoment C α)
    (n : 0 < N) (l : N ≤ M) (d : 0 < y) (w : 2*(1/(1-C)) ≤ (y:ℝ))
    (v : ∀ x ∈ S, ∃ i ≥ D, JaconetLong C H N M y p s i x) :
    3^p*(S.card:ℝ)*y ≤ 4*B*N*meltonTail C α D := by
  obtain ⟨t,c,h⟩ : ∃ t ≥ D, ∀ x ∈ S, ∃ i ∈ Ico D t, JaconetLong C H N M y p s i x := by
    refine Eventually.exists ((eventually_ge_atTop D).and ((eventually_all_finset S).mpr ?_))
    intro x m
    obtain ⟨i,u,r⟩ := v x m
    filter_upwards [eventually_gt_atTop i] with t f
    exact ⟨i,mem_Ico.mpr ⟨u,f⟩,r⟩
  let A := fun i => S.filter (JaconetLong C H N M y p s i)
  have f : S ⊆ (Ico D t).biUnion A := by
    intro x k
    obtain ⟨i,e,r⟩ := h x k
    exact mem_biUnion.mpr ⟨i,e,mem_filter.mpr ⟨k,r⟩⟩
  have j := mul_le_mul_of_nonneg_left (jaconet_tail a c) (show (0:ℝ) ≤ 4*B*N by positivity)
  rw [mul_sum] at j
  exact (jaconet_union A f (fun _ _ => jaconet_layer g b a n l d w
    (fun _ k => (mem_filter.mp k).2))).trans j

end CollatzConjecture.Ceiling.LongSuffixPeakLoss
