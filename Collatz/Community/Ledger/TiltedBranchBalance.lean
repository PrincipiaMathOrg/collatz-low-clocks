import Collatz.Community.Ledger.TiltedRecordUpper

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
# The two losses in the lower comparison for local descent

For every sqrt(3)/2 < C < 1 consider inverse paths from y with
R_i = 2^i/3^(number of odd extensions) >= C^(-i) for every prefix.
In one row of length t and odd count q write R=2^t/3^q, F for its
origins, F_2 for origins congruent to 2 mod 3. TiltSlope.balance
gives constants B,H depending only on C. For t >= H,

  #F <= 3 #F_2 + B R/(t+1)^4.

Moreover for y >= 1+1/(1-C), at every slope rho >= C the number
of origins of this same row without a plain strict drop in the
first floor(log2 origin) dates is <= B R/(t+1)^4.

The two estimates come from the same bad prefix. A positive power
a with 1+3^a < 2(2C)^a gives a direct dyadic moment bound and is
also suitable for the inverse walk in n-d6b5035b58. The trit step
uses ProgressionErasure.track_erase. See Matthew Hart's observation
in #general bc0a147d9e1643c9b8f0bff670b8b3f1 and Plasma AI L15073
for the normalized record approach, as credited in TiltedRecordUpper.
This file proves the summable error bounds and makes no seed assumption.
-/

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

structure TiltSlope (C : ℝ) : Prop where
  pos : 0 < C
  short : C < 1
  drift : 3 < (2*C)^2

lemma TiltSlope.half (g : TiltSlope C) : 1/2 < C := by
  by_contra! h
  nlinarith only [g.drift,g.pos,h,mul_nonneg g.pos.le (sub_nonneg.mpr h)]

lemma tilt_slope (p : Real.sqrt 3/2 < C) (h : C < 1) : TiltSlope C := by
  have v := Real.sqrt_nonneg 3
  refine ⟨by linarith,h,?_⟩
  have r := mul_pos (show 0 < 2*C-Real.sqrt 3 by linarith)
    (show 0 < 2*C+Real.sqrt 3 by linarith)
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),r]

structure TiltMoment (C α : ℝ) : Prop extends TiltSlope C where
  power : 0 < α
  good : 1+(3:ℝ)^α < 2*(2*C)^α

theorem TiltSlope.moment (g : TiltSlope C) : ∃ α, TiltMoment C α := by
  have p := g.pos
  have v := Real.log_lt_log (by norm_num : (0:ℝ) < 3) g.drift
  rw [Real.log_pow,Nat.cast_ofNat] at v
  have a : HasDerivAt (fun z : ℝ => (2*C)^z) (Real.log (2*C)) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_rpow (by positivity : 0 < 2*C)
  have b : HasDerivAt (fun z : ℝ => (3:ℝ)^z) (Real.log 3) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_rpow (by norm_num : (0:ℝ) < 3)
  have f := ((a.const_mul 2).sub b).tendsto_slope_zero_right
  have t : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨z,l,u⟩ := (t.and (f.eventually (lt_mem_nhds (sub_pos.mpr v)))).exists
  refine ⟨z,g,l,?_⟩
  simp only [smul_eq_mul,Pi.sub_apply,zero_add,Real.rpow_zero,mul_one] at u
  linarith only [pos_of_mul_pos_right u (inv_nonneg.mpr l.le)]

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

structure TiltBlock (C α : ℝ) (L : ℕ) : Prop extends TiltMoment C α where
  length : 0 < L
  saving : (2:ℝ)^6 * (2:ℝ)^α * (1+(3:ℝ)^α)^L ≤ 2^L*((2*C)^α)^L

theorem TiltMoment.block (g : TiltMoment C α) : ∃ L, TiltBlock C α L := by
  have p := g.pos
  have d : 0 < 1+(3:ℝ)^α := by positivity
  have f : 1 < 2*(2*C)^α / (1+(3:ℝ)^α) := (one_lt_div d).mpr g.good
  obtain ⟨L,h⟩ := pow_unbounded_of_one_lt ((2:ℝ)^6 * (2:ℝ)^α) f
  refine ⟨L,g,?_,?_⟩
  · by_contra! a
    obtain rfl : L = 0 := by omega
    rw [pow_zero] at h
    linarith only [h,Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) g.power.le]
  rw [div_pow,mul_pow] at h
  exact ((lt_div_iff₀ (by positivity)).mp h).le

/-- A single prefix test pays for both erasure and premature stopping. -/
def TiltRare (C : ℝ) (L r x : ℕ) :=
  (2*C)^(L*r) ≤ 2^r*3^shortcutOddCount (L*r) x

lemma TiltBlock.weight (g : TiltBlock C α L) (u : TiltRare C L r x) :
    (((2*C)^α) ^ (L*r)) ≤ ((2:ℝ)^α)^r*((3:ℝ)^α)^shortcutOddCount (L*r) x := by
  have a := g.pos
  rw [Real.rpow_pow_comm (by positivity),Real.rpow_pow_comm (by positivity),
    Real.rpow_pow_comm (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) u g.power.le

lemma TiltBlock.amplify (g : TiltBlock C α L) (r : ℕ) :
    (2:ℝ)^(6*r)*((2:ℝ)^α)^r*(1+(3:ℝ)^α)^(L*r) ≤
      2^(L*r)*((2*C)^α)^(L*r) := by
  have u := pow_le_pow_left₀ (by positivity) g.saving r
  simpa only [mul_pow,← pow_mul] using u

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

theorem TiltBlock.rare (g : TiltBlock C α L) (a : S ⊆ range (2^(L*r)*n))
    (p : ∀ x ∈ S, TiltRare C L r x) :
    (S.card:ℝ)*2^(6*r) ≤ (2:ℝ)^(L*r)*n := by
  let V := (3:ℝ)^α
  let U := (2:ℝ)^α
  let W := (2*C)^α
  have b := g.pos
  have k : 0 < W := by unfold W; positivity
  have u : 0 < U := by unfold U; positivity
  have v : 0 < V := by unfold V; positivity
  have j : ((S.card:ℝ))*W^(L*r) ≤ U^r*(n*(1+V)^(L*r)) := by
    calc
      _ = ∑ _x ∈ S, W^(L*r) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, U^r*V^shortcutOddCount (L*r) x :=
        sum_le_sum fun x h => g.weight (p x h)
      _ ≤ ∑ x ∈ range (2^(L*r)*n), U^r*V^shortcutOddCount (L*r) x :=
        sum_le_sum_of_subset_of_nonneg a fun _ _ _ => by positivity
      _ = _ := by rw [← mul_sum,sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ (pow_pos k (L*r))
  have m : (2:ℝ)^(6*r)*U^r*(1+V)^(L*r) ≤ 2^(L*r)*W^(L*r) := g.amplify r
  linarith only [mul_le_mul_of_nonneg_right j (show 0 ≤ (2:ℝ)^(6*r) by positivity),
    mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) n)]

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

lemma orlon_shift (L r a x : ℕ) :
    shortcutOddCount (L*r) (x+3*2^(L*r)*a) = shortcutOddCount (L*r) x := by
  rw [← shortcutOddCount_mod_pow (L*r) (x+_),mul_comm 3, mul_assoc,
    Nat.add_mul_mod_self_left,shortcutOddCount_mod_pow]

def orlonBlock (L r a U : ℕ) :=
  Ico (3*2^(L*r)*a) (3*2^(L*r)*(a+U))

lemma TiltBlock.aligned (g : TiltBlock C α L) (r a U : ℕ) :
    (((orlonBlock L r a U).filter (TiltRare C L r)).card:ℝ) * 2^(6*r) ≤
    3*2^(L*r)*(U:ℝ) := by
  let H₁ := 3*2^(L*r)*a
  let G := ((range (2^(L*r)*(3*U))).filter (TiltRare C L r))
  have b : ((orlonBlock L r a U).filter (TiltRare C L r)).card ≤ G.card := by
    refine card_le_card_of_injOn (fun x => x-H₁) ?_ ?_
    · intro x p
      obtain ⟨l,h⟩ := mem_filter.mp p
      obtain ⟨u,v⟩ := mem_Ico.mp l
      rw [mul_add] at v
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · rw [show 2^(L*r)*(3*U)=3*2^(L*r)*U by ring]
        change x - 3*2^(L*r)*a < 3*2^(L*r)*U
        omega
      change TiltRare C L r (x-H₁)
      unfold TiltRare
      rw [← orlon_shift L r a, Nat.sub_add_cancel u]
      exact h
    intro x p y q e
    have h := (mem_Ico.mp (mem_filter.mp p).1).1
    have l := (mem_Ico.mp (mem_filter.mp q).1).1
    change x-H₁ = y-H₁ at e
    unfold H₁ at e
    omega
  have c := g.rare (r:=r) (show G ⊆ range (2^(L*r)*(3*U)) from filter_subset ..)
    (fun _ m => (mem_filter.mp m).2)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr b) (by positivity)).trans (c.trans_eq ?_)
  push_cast
  ring

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

lemma orlon_length (u : 0 < L) (r : ℕ) : r ≤ L*r := Nat.le_mul_of_pos_left _ u

lemma orlon_prefix (g : TiltSlope C) (u : i < r)
    (l : ¬ TiltRare C L r x) :
    coutilR i (shortcutOddCount i x) ≤
      C^(L*r-i)*coutilR (L*r) (shortcutOddCount (L*r) x) := by
  have p := g.pos
  have a : (2:ℝ)^r ≤ C^(L*r)*coutilR (L*r) (shortcutOddCount (L*r) x) := by
    rw [coutilR,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (C^(L*r)),← mul_pow]
    exact (lt_of_not_ge l).le
  refine (coutil_upper ..).trans ?_
  exact ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u.le).trans a).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one p.le g.short.le (Nat.sub_le ..)) (coutil_pos ..).le)

lemma orlon_full (v : CoutilLite C t q r y x) (g : TiltSlope C)
    (a₀ : 0 < L) (u : L*r ≤ t) (l : ¬ TiltRare C L r x) : CoutilAt C t q y x := by
  have m := orlon_length a₀ r
  obtain ⟨a,b,c⟩ := (coutil_read (r:=r) (x:=x) (m.trans u)).mp v
  refine ⟨a,b,?_⟩
  intro i h
  rw [b]
  rcases le_or_gt r i with p|p
  · exact c i p h
  refine (orlon_prefix g p l).trans ?_
  have e := mul_le_mul_of_nonneg_left (c (L*r) m u)
    (pow_nonneg g.pos.le (L*r-i))
  rw [← mul_assoc,← pow_add,show L*r-i+(t-L*r)=t-i by omega] at e
  exact e

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

lemma orlon_two (r a U : ℕ) (g : ℕ → ℕ → Prop) :
    trackSum r 1 2 a U (fun j z => flag (g j z)) ≤
    ((coutilTwo ((coutilPeriod r a U).filter fun x =>
      g (shortcutOddCount r x) (shortcutStep^[r] x))).card:ℝ) := by
  simp only [trackSum,pow_one,flag,sum_boole]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun x => 3*x+2) ?_ ?_
  · intro x l
    obtain ⟨m,h⟩ := mem_filter.mp l
    have := mem_Ico.mp m
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ?_,h⟩,?_⟩
    · change 3*(2^r*a) ≤ 3*x+2 ∧ 3*x+2 < 3*(2^r*(a+U))
      omega
    change (3*x+2)%3 = 2
    omega
  intro x p y q e
  change 3*x+2=3*y+2 at e
  omega

def OrlonErase (D : ℕ) (C : ℝ) :=
  ∀ r a U : ℕ, D ≤ r → 0 < U → ∀ g : ℕ → ℕ → Prop,
  let S := (coutilPeriod r a U).filter fun x => g (shortcutOddCount r x) (shortcutStep^[r] x)
  (S.card:ℝ) ≤ 3*((coutilTwo S).card:ℝ) + (C/(r:ℝ)^4*U+36)*2^r

lemma orlon_erase :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ OrlonErase D C := by
  obtain ⟨D,C,d,h,v⟩ := track_erase 4
  refine ⟨D,3*C,d,by positivity,?_⟩
  intro r a U p l g S
  let F := fun j y => flag (g j y)
  have f := v r 1 2 a U 1 (d.trans_le p) (by omega) l le_rfl (by decide) F
    (by intro j y;unfold F flag;split <;> norm_num)
  have z : trackFull r 1 a U F = S.card := by
    simp only [trackFull,pow_one,F,flag,sum_boole,S,coutilPeriod]
  rw [z] at f
  have b : trackSum r 1 2 a U F ≤ ((coutilTwo S).card:ℝ) := orlon_two r a U g
  have e := (abs_le.mp f).1
  norm_num only [Nat.cast_one,pow_one] at e
  rw [mul_div_assoc 3 C]
  linarith only [b,e]

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

lemma orlon_align (h : 0 < L) (r a U : ℕ) :
    orlonBlock L r a U = coutilPeriod r (2^(L*r-r)*a) (2^(L*r-r)*U) := by
  unfold orlonBlock coutilPeriod
  rw [← mul_add,← mul_assoc (2^r),← mul_assoc (2^r),← pow_add,
    Nat.add_sub_of_le (orlon_length h r)]
  simp only [mul_assoc]

lemma OrlonErase.block (v : OrlonErase D B) (p : D ≤ r) (l : 0 < U)
    (h : 0 < L) (a t q y : ℕ) (C : ℝ) :
    let S := (orlonBlock L r a U).filter (CoutilLite C t q r y)
    (S.card:ℝ) ≤ 3*((coutilTwo S).card:ℝ) + B/(r:ℝ)^4*2^(L*r)*U + 36*2^r := by
  intro S
  have b := v r (2^(L*r-r)*a) (2^(L*r-r)*U) p (by positivity) (CoutilRead C t q r y)
  dsimp only at b
  rw [← orlon_align h] at b
  refine b.trans_eq ?_
  push_cast
  change (3*((coutilTwo S).card:ℝ)+_) = _
  have f : (2:ℝ)^(L*r) = 2^(L*r-r)*2^r := by
    rw [← pow_add,Nat.sub_add_cancel (orlon_length h r)]
  rw [f]
  ring

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

lemma orlon_mask (g : TiltBlock C α L) (h : L*r ≤ t) (v : OrlonErase D B)
    (b : 0 < B) (p : D ≤ r) (l : 0 < U)
    (s : coutilCell C t q y ⊆ orlonBlock L r a U) :
    let F := coutilCell C t q y
    let E := (9/(2:ℝ)^(6*r)+ B/(r:ℝ)^4)*2^(L*r)*U + 36*2^r
    (F.card:ℝ) ≤ 3*((coutilTwo F).card:ℝ)+E ∧
    ((F.filter (TiltRare C L r)).card:ℝ) ≤ E := by
  intro F E
  let S := (orlonBlock L r a U).filter (CoutilLite C t q r y)
  let A := (orlonBlock L r a U).filter (TiltRare C L r)
  have f : F ⊆ S := by
    intro x z
    exact mem_filter.mpr ⟨s z,(coutil_cell.mp z).lite ((orlon_length g.length r).trans h)⟩
  have d : coutilTwo S ⊆ coutilTwo F ∪ A := by
    intro x z
    obtain ⟨u,i⟩ := mem_filter.mp z
    obtain ⟨k,j⟩ := mem_filter.mp u
    by_cases w : TiltRare C L r x
    · exact mem_union_right _ (mem_filter.mpr ⟨k,w⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨coutil_cell.mpr
      (orlon_full j g.toTiltMoment.toTiltSlope g.length h w),i⟩)
  have m : ((coutilTwo S).card:ℝ) ≤ (coutilTwo F).card+(A.card:ℝ) :=
    by exact_mod_cast (card_le_card d).trans (card_union_le ..)
  have e : (A.card:ℝ) ≤ 3/(2:ℝ)^(6*r)*2^(L*r)*U := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact g.aligned r a U
  have u := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card f)
  have j : (S.card:ℝ) ≤ 3*((coutilTwo S).card:ℝ) + B/(r:ℝ)^4*2^(L*r)*U + 36*2^r :=
    v.block p l g.length a t q y C
  have e₁ : 3*(A.card:ℝ) ≤ 9/(2:ℝ)^(6*r)*2^(L*r)*U := by
    refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)
  have z : 3*(A.card:ℝ) ≤ E := by
    unfold E
    linarith only [e₁, show 0 ≤ B/(r:ℝ)^4*2^(L*r)*U by positivity,
      show 0 ≤ (2:ℝ)^r by positivity]
  constructor
  · unfold E
    linarith only [m,e₁,u,j]
  have k : ((F.filter (TiltRare C L r)).card:ℝ) ≤ (A.card:ℝ) := by
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ s))
  linarith only [z,k,Nat.cast_nonneg (α:=ℝ) A.card]

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

lemma orlon_span (p : CoutilAt C t q y x) (g : TiltSlope C) :
    x ≤ coutilR t q*(y:ℝ) ∧ coutilR t q*(y:ℝ) ≤
      x + 1/(1-C)*coutilR t q := by
  have v := p.2.2.span g.pos g.short
  rwa [p.1,p.2.1] at v

lemma orlon_rate (g : TiltBlock C α L) (h : L*r ≤ t) (v : OrlonErase D B)
    (d : 0 < D) (b : 0 < B) (p : D ≤ r) (y : ℕ) (u : (2:ℝ)^((L+5)*r) ≤ coutilR t q) :
    let F := coutilCell C t q y
    let E := ((9+B)*(1/(1-C)+6)+36)/(r:ℝ)^4*coutilR t q
    (F.card:ℝ) ≤ 3*((coutilTwo F).card:ℝ)+E ∧
    ((F.filter (TiltRare C L r)).card:ℝ) ≤ E := by
  intro F E
  let S := coutilCell C t q y
  have j := sub_pos.mpr g.short
  have w := coutil_pos t q
  have e := d.trans_le p
  obtain ⟨a,U,l,s,m⟩ := coutil_box S (coutilR t q*y) (1/(1-C)*coutilR t q)
    (show 0<3*2^(L*r) by positivity) (by positivity) (fun _ a => orlon_span (coutil_cell.mp a) g.toTiltMoment.toTiltSlope)
  push_cast at m
  have z : (2:ℝ)^(L*r) ≤ coutilR t q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by rw [add_mul]; omega : L*r ≤ (L+5)*r)).trans u
  have a₀ : (2:ℝ)^(L*r)*U ≤ (1/(1-C)+6)*coutilR t q := by
    linarith only [m,z,show 0 ≤ (2:ℝ)^(L*r)*U by positivity]
  have z₁ : (r:ℝ)^4 ≤ 2^(4*r) := by
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le) _
  have f : (r:ℝ)^4 ≤ 2^(6*r) :=
    z₁.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have a₁ : 36*(2:ℝ)^r ≤ 36/(r:ℝ)^4*coutilR t q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (mul_le_mul_of_nonneg_left z₁ (by positivity : 0 ≤ (2:ℝ)^r)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by rw [add_mul];omega : r+4*r ≤ (L+5)*r)).trans u
  have a₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9) (by positivity) f
  obtain ⟨m₁,m₂⟩ := orlon_mask g h v b p l s
  have a₃ := mul_le_mul (add_le_add_left a₂ (B/(r:ℝ)^4)) a₀
    (by positivity) (by positivity)
  have o : (9/(2:ℝ)^(6*r)+ B/(r:ℝ)^4)*2^(L*r)*U + 36*2^r ≤ E := by
    rw [mul_assoc (9/(2:ℝ)^(6*r)+ B/(r:ℝ)^4)]
    exact (add_le_add a₃ a₁).trans_eq (by unfold E; ring)
  exact ⟨m₁.trans (add_le_add_right o _),m₂.trans o⟩

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

lemma orlon_big (g : TiltSlope C) (a : CoutilAt C t q y x)
    (b : 1+1/(1-C) ≤ (y:ℝ)) : coutilR t q ≤ (x:ℝ) := by
  linarith only [(orlon_span a g).2,mul_le_mul_of_nonneg_right b (coutil_pos t q).le]

lemma orlon_early (g : TiltSlope C) (u : C ≤ ρ) (b : 0 < L)
    (v : CamletStay ρ (fun _ => True) camletLog x)
    (p : 0 < r) (h : (2:ℝ)^(L*r) ≤ x) : TiltRare C L r x := by
  have m : (2:ℕ)^(L*r) ≤ x := by exact_mod_cast h
  have f : 0 < x := (show 0 < (2:ℕ)^(L*r) by positivity).trans_le m
  have l : C^(L*r)*x ≤ (T^[L*r] x:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ g.pos.le u (L*r)) (Nat.cast_nonneg x)) ?_
    exact le_of_not_gt (fun z => v ⟨L*r,mul_pos b p,
      Nat.le_log_of_pow_le (by decide : 1 < 2) m,z,trivial⟩)
  have w := (shortcut_affine_bounds x (L*r)).2
  rw [odds_count] at w
  have a : (2:ℝ)^(L*r)*T^[L*r] x ≤ 3^shortcutOddCount (L*r) x*((x:ℝ)+2^(L*r)) :=
    by exact_mod_cast w
  unfold TiltRare
  apply le_of_mul_le_mul_right _ (show 0 < (x:ℝ) by positivity)
  rw [mul_pow,mul_assoc]
  refine ((mul_le_mul_of_nonneg_left l (by positivity)).trans a).trans ?_
  rw [mul_comm ((2:ℝ)^r),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [h,mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ 2^r from le_self_pow₀ (by norm_num) (by omega)) (Nat.cast_nonneg x)])
    (by positivity)

lemma TiltSlope.scale (g : TiltSlope C) (m : ℕ) :
    ∃ K : ℕ, m ≤ K ∧ ∀ t q y x, CoutilAt C t q y x →
    (2:ℝ)^(m*(t/K)) ≤ coutilR t q := by
  obtain ⟨i,u⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/2^m by positivity) g.short
  let K := i+m
  have b : C^K ≤ (1:ℝ)/2^m := (pow_le_pow_of_le_one g.pos.le g.short.le
    (by unfold K;omega : i ≤ K)).trans u.le
  refine ⟨K,by unfold K;omega,?_⟩
  intro t q y x f
  let r := t/K
  have e : C^t ≤ 1/(2:ℝ)^(m*r) := by
    refine (pow_le_pow_of_le_one g.pos.le g.short.le (Nat.mul_div_le t K)).trans ?_
    rw [pow_mul,pow_mul,← one_div_pow]
    exact pow_le_pow_left₀ (pow_nonneg g.pos.le _) b _
  have z := f.large.trans (mul_le_mul_of_nonneg_right e (coutil_pos ..).le)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul] at z
  exact z

end CollatzConjecture.Ceiling.TiltedBranchBalance

namespace CollatzConjecture.Ceiling.TiltedBranchBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper ProgressionErasure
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

/-- The only two losses needed after a fixed large seed. -/
structure TiltBalance (C B : ℝ) (H : ℕ) : Prop extends TiltSlope C where
  budget : 0 < B
  branch : ∀ t q y : ℕ, H ≤ t →
    ((coutilCell C t q y).card:ℝ) ≤
      3*((coutilTwo (coutilCell C t q y)).card:ℝ)+B/((t:ℝ)+1)^4*coutilR t q
  localBound : ∀ (ρ : ℝ) (t q y : ℕ), H ≤ t → C ≤ ρ → 1+1/(1-C) ≤ (y:ℝ) →
    (((coutilCell C t q y).filter (CamletStay ρ (fun _ => True) camletLog)).card:ℝ) ≤
      B/((t:ℝ)+1)^4*coutilR t q

theorem TiltSlope.balance (g : TiltSlope C) :
    ∃ B H, TiltBalance C B H := by
  obtain ⟨α,v⟩ := g.moment
  obtain ⟨L,u⟩ := v.block
  obtain ⟨D,B,d,b,a⟩ := orlon_erase
  obtain ⟨K,h,w⟩ := g.scale (L+5)
  let G := (9+B)*(1/(1-C)+6)+36
  have f := sub_pos.mpr g.short
  have p : 0 < K := by omega
  have z : 0 < G := by unfold G; positivity
  let X := G*(2*K)^4
  have e : 0 < X := by unfold X; positivity
  have aux : ∀ t q y : ℕ, D*K ≤ t →
      let S := coutilCell C t q y
      let E := X/((t:ℝ)+1)^4*coutilR t q
      (S.card:ℝ) ≤ 3*((coutilTwo S).card:ℝ)+E ∧
      ∀ ρ : ℝ, C ≤ ρ → 1+1/(1-C) ≤ (y:ℝ) →
      ((S.filter (CamletStay ρ (fun _ => True) camletLog)).card:ℝ) ≤ E := by
    intro t q y l S E
    have m := coutil_pos t q
    rcases S.eq_empty_or_nonempty with j|j
    · rw [j]
      have i : 0 ≤ E := by unfold E; positivity
      simpa only [coutilTwo,filter_empty,card_empty,Nat.cast_zero,mul_zero,zero_add] using
        (show 0 ≤ E ∧ ∀ ρ : ℝ, C ≤ ρ → 1+1/(1-C) ≤ (y:ℝ) → 0 ≤ E from ⟨i,fun _ _ _ => i⟩)
    obtain ⟨x,o⟩ := j
    have r := (Nat.le_div_iff_mul_le p).mpr l
    have k := d.trans_le r
    have j₁ := (Nat.mul_le_mul_right (t/K) (by omega : L ≤ K)).trans (Nat.mul_div_le t K)
    have j₂ := w t q y x (coutil_cell.mp o)
    obtain ⟨i₁,i₂⟩ := orlon_rate u j₁ a d b r y j₂
    have i₃ := mul_le_mul_of_nonneg_right (coutil_shrink p k z) m.le
    refine ⟨i₁.trans (add_le_add_right i₃ _),?_⟩
    intro ρ y₁ y₂
    refine le_trans ?_ (i₂.trans i₃)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro v z₁
    obtain ⟨m₁,m₂⟩ := mem_filter.mp z₁
    refine mem_filter.mpr ⟨m₁,orlon_early g y₁ u.length m₂ k ?_⟩
    exact ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.mul_le_mul_right _ (by omega : L ≤ L+5))).trans j₂).trans
      (orlon_big g (coutil_cell.mp m₁) y₂)
  exact ⟨X,D*K,g,e,fun t q y l => (aux t q y l).1,fun ρ t q y l => (aux t q y l).2 ρ⟩

end CollatzConjecture.Ceiling.TiltedBranchBalance
