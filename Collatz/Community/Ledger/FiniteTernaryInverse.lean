import Collatz.Community.Ledger.TernaryRecordPeakTail
import Collatz.Community.Ledger.EntranceSampleMaximal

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
# Finite inverse paths in every ternary class

The full result of n-d917485ba7, building on Alfred Rossi's finite
inverse family in general (35de41e5), Matthew Hart n-9e47fd45b3,
and the ledger's inverse crossing and progression erasure results.

kersey_finite gives one positive integer A. For 3 not dividing y,
0 <= s < 3^p and R >= 2^(A*(p+1))*y, the interval [R/2^A,R] has
at least R/(2^A*3^p*y) starts equal to s mod 3^p reaching y in
the ordinary box [1,R] within A*(1+floor(log2(R/y))) ordinary
steps. The path includes every skipped odd peak. The statement
KerseyFloor itself uses only natural numbers.

KerseyFloor.all removes both the digit choice and the scale
restriction, counting ordinary paths from [1,R] for all R >= y.
kersey_bengaline discharges the finite input in EntranceSampleMaximal.
kersey_entrances gives the unconditional maximal inequalities of
n-85ba10cc0a, including separate sample choices on all labels.

No practical size of A and no vanishing of the non-home entries
are claimed.
-/

namespace CollatzConjecture.Ceiling.FiniteTernaryInverse
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongSuffixPeakLoss TernaryRecordPeakTail ComponentContrast LinearEntranceBalance EntranceSampleMaximal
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

/-- The ceiling is imposed on every ordinary Collatz iterate through
the visit. The starting and terminal sites are included. -/
def KerseyPath (R t x y : ℕ) :=
  ∃ i ≤ t, collatzStep^[i] x=y ∧ ∀ j ≤ i, collatzStep^[j] x ≤ R

lemma KerseyPath.refl (h : x ≤ R) : KerseyPath R 0 x x :=
  ⟨0,le_rfl,rfl,by simpa using h⟩

lemma KerseyPath.bound (a : KerseyPath R t x y) (h : t ≤ u) : KerseyPath R u x y := by
  obtain ⟨i,z,b⟩ := a
  exact ⟨i,z.trans h,b⟩

lemma KerseyPath.inside (a : KerseyPath R t x y) : Inside R x y := by
  obtain ⟨i,_,b⟩ := a
  exact ⟨i,b⟩

lemma KerseyPath.join (a : KerseyPath R t x y) (b : KerseyPath R u y z) :
    KerseyPath R (t+u) x z := by
  obtain ⟨i,l,rfl,h⟩ := a
  obtain ⟨j,o,w,k⟩ := b
  refine ⟨j+i,by omega,by rw [Function.iterate_add_apply,w],?_⟩
  intro r p
  rcases le_total r i with v|v
  · exact h r v
  have t := k (r-i) (by omega)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel v] at t

lemma kersey_once (h : x ≤ R) (u : collatzStep x ≤ R) :
    KerseyPath R 1 x (collatzStep x) := by
  refine ⟨1,le_rfl,rfl,?_⟩
  intro j a
  interval_cases j
  · exact h
  exact u

lemma kersey_step (h : x ≤ R) (u : 2*T x ≤ R) : KerseyPath R 2 x (T x) := by
  rcases Nat.even_or_odd x with e|o
  · have f : collatzStep x=T x := by rw [collatzStep,T,ite_eq_left e,ite_eq_left e]
    rw [← f] at u ⊢
    exact (kersey_once h (by omega)).bound (by decide)
  have f : collatzStep x=2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  have z : collatzStep (collatzStep x)=T x := by
    rw [f,collatzStep,ite_eq_left (even_two_mul _)]
    omega
  have v := f.le.trans u
  exact (kersey_once h v).join (z ▸ kersey_once v (by rw [z];omega))

end CollatzConjecture.Ceiling.FiniteTernaryInverse

namespace CollatzConjecture.Ceiling.FiniteTernaryInverse
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongSuffixPeakLoss TernaryRecordPeakTail ComponentContrast LinearEntranceBalance EntranceSampleMaximal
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

lemma kersey_ceiling (a : ∀ i ≤ t, T^[i] x ≤ M) (b : 2*M ≤ R) :
    KerseyPath R (2*t) x (T^[t] x) := by
  induction t with
  | zero =>
    have f : x ≤ M := a 0 le_rfl
    rw [mul_zero,Function.iterate_zero_apply]
    exact KerseyPath.refl (by omega)
  | succ t ih =>
    have u := ih (fun i l => a i (by omega))
    have v := a t (by omega)
    have w := a (t+1) le_rfl
    rw [Function.iterate_succ_apply'] at w ⊢
    rw [Nat.mul_succ]
    exact u.join (kersey_step (by omega) (by omega))

lemma kersey_halve (a : 2^j*y ≤ R) : KerseyPath R j (2^j*y) y := by
  induction j with
  | zero => simp only [pow_zero,one_mul] at a ⊢;exact KerseyPath.refl a
  | succ j ih =>
    rw [pow_succ',mul_assoc] at a ⊢
    have e : collatzStep (2*(2^j*y))=2^j*y := by
      rw [collatzStep,ite_eq_left (even_two_mul _)]
      omega
    rw [add_comm]
    exact (kersey_once a (by rw [e];omega)).join (by rw [e];exact ih (by omega))

lemma kersey_visit (g : TiltSlope C) (h : C^H ≤ 1/2)
    (w : TiltRoom C ρ y) (a : NoilBand C N y p s x)
    (z : ¬PannePeak C M y x) (b : 2*M ≤ R) :
    KerseyPath R (2*(H*(Nat.log 2 (N/y)+1))) x y := by
  obtain ⟨_,_,_,t,q,v,u⟩ := a
  have e := noil_clock g h (tilt_room_pos g w) v u
  have m : ∀ i ≤ t, T^[i] x ≤ M := by
    intro i l
    by_contra! r
    exact z ⟨t,q,v,i,l,r.le⟩
  have j := kersey_ceiling m b
  rw [v.1] at j
  exact j.bound (by omega)

end CollatzConjecture.Ceiling.FiniteTernaryInverse

namespace CollatzConjecture.Ceiling.FiniteTernaryInverse
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongSuffixPeakLoss TernaryRecordPeakTail ComponentContrast LinearEntranceBalance EntranceSampleMaximal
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

lemma kersey_small (v : PanneBound C Y ε K) (l : 0 < δ) :
    ∃ D : ℕ, 0 < D ∧ Y*ε^D ≤ δ/2 := by
  have b := v.positive
  obtain ⟨i,h⟩ := exists_pow_lt_of_lt_one (show 0 < δ/2/Y by positivity) v.short
  refine ⟨i+1,by omega,?_⟩
  rw [mul_comm,← le_div_iff₀ b]
  exact (pow_le_pow_of_le_one v.rate.le v.short.le (Nat.le_succ i)).trans h.le

lemma kersey_retain (v : PanneBound C Y ε K) (w : TiltRoom C ρ y)
    (d : 0 < D) (b : Y*ε^D ≤ δ/2) (u : 2^(K*(p+1))*y ≤ N)
    (h : ∀ x ∈ S, NoilBand C N y p s x) (t : δ*N ≤ 3^p*(S.card:ℝ)*y) :
    ∃ G : Finset ℕ, (∀ x ∈ G, NoilBand C N y p s x ∧ ¬PannePeak C (2^D*N) y x) ∧
      δ/2*N ≤ 3^p*(G.card:ℝ)*y := by
  let P := PannePeak C (2^D*N) y
  have r : 3^p*((S.filter P).card:ℝ)*y ≤ Y*N*ε^D := by
    refine v.loss ρ _ _ _ s _ w d u _ ?_
    intro x e
    obtain ⟨i,j⟩ := mem_filter.mp e
    exact ⟨(h x i).1,(h x i).2.2.1,j⟩
  refine ⟨S.filter fun x => ¬P x,fun x e =>
    ⟨h x (mem_filter.mp e).1,(mem_filter.mp e).2⟩,?_⟩
  rw [← card_filter_add_card_filter_not (s:=S) P,Nat.cast_add] at t
  linarith only [t,r,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg N)]

lemma kersey_round (l : 0 < δ) : ∃ U : ℕ, 1 ≤ 2^U*(δ/2) := by
  obtain ⟨U,u⟩ := exists_nat_gt (1/(δ/2))
  refine ⟨U,(div_le_iff₀ (by positivity)).mp (u.le.trans ?_)⟩
  exact_mod_cast (Nat.lt_two_pow_self (n:=U)).le

end CollatzConjecture.Ceiling.FiniteTernaryInverse

namespace CollatzConjecture.Ceiling.FiniteTernaryInverse
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongSuffixPeakLoss TernaryRecordPeakTail ComponentContrast LinearEntranceBalance EntranceSampleMaximal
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

variable {A : ℕ}

lemma kersey_scale (o : D+1+H+j ≤ A) (u : 2^(A*(p+1))*y ≤ R) :
    2^(H*(p+1))*(2^j*y) ≤ R/2^(D+1) := by
  have t := Nat.mul_le_mul_right (p+1) o
  rw [add_mul,add_mul] at t
  have e : D+1+H*(p+1)+j ≤ A*(p+1) := by
    have b₁ := Nat.le_mul_of_pos_right (D+1) (show 0 < p+1 by omega)
    have b₂ := Nat.le_mul_of_pos_right j (show 0 < p+1 by omega)
    omega
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have l := Nat.pow_le_pow_right (show 0 < 2 by decide) e
  rw [pow_add,pow_add] at l
  exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right y l).trans u)

lemma kersey_box (n : 0 < N) (e : N=R/2^(D+1)) :
    2*(2^D*N) ≤ R ∧ R ≤ 2^(D+2)*N := by
  have d : 0 < (2:ℕ)^(D+1) := by positivity
  have l : R < 2^(D+1)*(N+1) := e.symm ▸ Nat.lt_mul_div_succ R d
  constructor
  · rw [e,← mul_assoc,← pow_succ'];exact Nat.mul_div_le ..
  rw [pow_succ 2 (D+1),mul_assoc]
  exact l.le.trans (Nat.mul_le_mul_left _ (by omega))

lemma kersey_count (b : 1 ≤ 2^U*(δ/2)) (l : D+2+U+j ≤ A)
    (u : R ≤ 2^(D+2)*N) (f : δ/2*N ≤ 3^p*(G.card:ℝ)*(↑(2^j*y:ℕ):ℝ)) :
    R ≤ 2^A*3^p*G.card*y := by
  have v : (N:ℝ) ≤ 2^U*(3^p*(G.card:ℝ)*(↑(2^j*y:ℕ):ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by positivity))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) b
  have k : N ≤ 2^U*(3^p*G.card*(2^j*y)) := by exact_mod_cast v
  refine (u.trans (Nat.mul_le_mul_left _ k)).trans ?_
  have t := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [pow_add,pow_add] at t
  exact (le_of_eq (by ring)).trans
    (Nat.mul_le_mul_right y (Nat.mul_le_mul_right G.card (Nat.mul_le_mul_right (3^p) t)))

end CollatzConjecture.Ceiling.FiniteTernaryInverse

namespace CollatzConjecture.Ceiling.FiniteTernaryInverse
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongSuffixPeakLoss TernaryRecordPeakTail ComponentContrast LinearEntranceBalance EntranceSampleMaximal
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

variable {A J : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma kersey_time (a : 2*H+j ≤ A) (d : 0 < y) (l : N ≤ R) :
    2*(H*(Nat.log 2 (N/(2^j*y))+1))+j ≤ A*(Nat.log 2 (R/y)+1) := by
  have b : y ≤ 2^j*y := Nat.le_mul_of_pos_left _ (by positivity)
  have f : N/(2^j*y) ≤ R/y := (Nat.le_div_iff_mul_le d).mpr
    ((Nat.mul_le_mul_left _ b).trans ((Nat.div_mul_le_self ..).trans l))
  have g := Nat.add_le_add_right (Nat.log_mono_right (b:=2) f) 1
  refine le_trans ?_ (Nat.mul_le_mul_right _ a)
  rw [← mul_assoc,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ g) (Nat.le_mul_of_pos_right _ (by omega))

def KerseyHit (A R y p s x : ℕ) :=
  x ∈ Icc 1 R ∧ R ≤ 2^A*x ∧ x%3^p=s ∧ KerseyPath R (A*(Nat.log 2 (R/y)+1)) x y

lemma kersey_hit (g : TiltSlope C) (h : C^H ≤ 1/2) (w : TiltRoom C ρ (2^j*y))
    (d : 0 < y) (l : 2^j*y ≤ N) (b : 2*(2^D*N) ≤ R)
    (e : R ≤ 2^(D+2)*N) (f : D+4 ≤ A) (u : 2*H+j ≤ A)
    (a : NoilBand C N (2^j*y) p s x) (z : ¬PannePeak C (2^D*N) (2^j*y) x) :
    KerseyHit A R y p s x := by
  have r : N ≤ R := (Nat.le_mul_of_pos_left _ (show 0<2^D by positivity)).trans (by omega)
  have i := mem_Icc.mp a.1
  refine ⟨mem_Icc.mpr ⟨i.1,i.2.trans r⟩,?_,a.2.2.1,?_⟩
  · have j₁ := Nat.pow_le_pow_right (by decide : 0<2) f
    rw [show D+4=D+2+2 by omega,pow_add _ _ 2] at j₁
    exact (e.trans (Nat.mul_le_mul_left _ a.2.1)).trans
      ((le_of_eq (mul_assoc _ _ _).symm).trans (Nat.mul_le_mul_right _ j₁))
  exact ((kersey_visit g h w a z b).join (kersey_halve (l.trans r))).bound (kersey_time u d r)

end CollatzConjecture.Ceiling.FiniteTernaryInverse

namespace CollatzConjecture.Ceiling.FiniteTernaryInverse
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongSuffixPeakLoss TernaryRecordPeakTail ComponentContrast LinearEntranceBalance EntranceSampleMaximal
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

variable {A J : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

/-- Only ordinary, bounded trajectories and integer counts appear here.
One exponent controls the separation, the lower cutoff, the duration
and the reciprocal loss. -/
def KerseyFloor (A : ℕ) :=
  0 < A ∧ ∀ R y p s : ℕ, 0 < y → ¬3 ∣ y → s < 3^p → 2^(A*(p+1))*y ≤ R →
    R ≤ 2^A * 3^p * ((Icc 1 R).filter (KerseyHit A R y p s)).card * y

lemma kersey_floor_of (g : TiltSlope C) (h : C^H ≤ 1/2)
    (n : NoilSupply C ρ δ L J) (v : PanneBound C Y ε K)
    (d : 0 < D) (b : Y*ε^D ≤ δ/2) (t : 1 ≤ 2^U*(δ/2)) :
    KerseyFloor (D+4+2*H+J+L+K+U) := by
  let A := D+4+2*H+J+L+K+U
  refine ⟨by omega,?_⟩
  intro R y p s f o u q
  obtain ⟨j,l,w,r⟩ := n.supply y f o
  let N := R/2^(D+1)
  have x₁ : 2^(L*(p+1))*(2^j*y) ≤ N := kersey_scale (by omega) q
  have x₂ : 2^(K*(p+1))*(2^j*y) ≤ N := kersey_scale (by omega) q
  have x₃ : 2^j*y ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans x₁
  obtain ⟨a,e⟩ := kersey_box (lt_of_lt_of_le (by positivity) x₁) (D:=D) (R:=R) rfl
  obtain ⟨S,h₁,h₂⟩ := r N p s u x₁
  obtain ⟨G,g₁,g₂⟩ := kersey_retain v w d b x₂ h₁ h₂
  have c : G ⊆ (Icc 1 R).filter (KerseyHit A R y p s) := by
    intro x k
    obtain ⟨m,z⟩ := g₁ x k
    have j₁ := kersey_hit (A:=A) g h w f x₃ a e (by unfold A;omega) (by unfold A;omega) m z
    exact mem_filter.mpr ⟨j₁.1,j₁⟩
  exact (kersey_count (A:=A) t (by unfold A;omega) e g₂).trans
    (Nat.mul_le_mul_right y (Nat.mul_le_mul_left _ (card_le_card c)))

end CollatzConjecture.Ceiling.FiniteTernaryInverse

namespace CollatzConjecture.Ceiling.FiniteTernaryInverse
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongSuffixPeakLoss TernaryRecordPeakTail ComponentContrast LinearEntranceBalance EntranceSampleMaximal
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

variable {A J : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

/-- The uniform finite inverse lower bound, including all prescribed
origin digits, the ordinary ceiling and a logarithmic time limit. -/
theorem kersey_finite : ∃ A : ℕ, KerseyFloor A := by
  obtain ⟨C,c,a⟩ := coutil_choose (show (9:ℝ)/10 < 1 by norm_num)
  have f : Real.sqrt 3/2 < C := by
    refine lt_of_lt_of_le ?_ c
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have g := tilt_slope f a.short
  obtain ⟨ρ,h,o⟩ := exists_between a.short
  obtain ⟨δ,L,J,n⟩ := noil_supply g h o
  obtain ⟨Y,ε,K,v⟩ := panne_bound g a
  obtain ⟨D,d,b⟩ := kersey_small v n.positive
  obtain ⟨U,u⟩ := kersey_round n.positive
  obtain ⟨H,_,q⟩ := noil_slow g
  exact ⟨_,kersey_floor_of g q n v d b u⟩

/-- With no prescribed digits, every sample down to the target itself
is admissible. A bounded ratio needs only the trivial path. -/
theorem KerseyFloor.all (g : KerseyFloor A) (d : 0 < y) (l : y ≤ R) (u : ¬3 ∣ y) :
    R ≤ 2^A * ((Icc 1 R).filter fun x => Inside R x y).card * y := by
  let S := (Icc 1 R).filter fun x => Inside R x y
  by_cases t : 2^A*y ≤ R
  · have h := g.2 R y 0 0 d u (by simp) (by simpa using t)
    rw [pow_zero,mul_one] at h
    have e : (Icc 1 R).filter (KerseyHit A R y 0 0) ⊆ S := by
      intro x k
      obtain ⟨r,z⟩ := mem_filter.mp k
      exact mem_filter.mpr ⟨r,z.2.2.2.inside⟩
    exact h.trans (Nat.mul_le_mul_right y (Nat.mul_le_mul_left _ (card_le_card e)))
  have r : 1 ≤ S.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨d,l⟩,Inside.refl l⟩⟩
  exact (le_of_not_ge t).trans
    (Nat.mul_le_mul_right y (Nat.le_mul_of_pos_right _ r))

end CollatzConjecture.Ceiling.FiniteTernaryInverse

namespace CollatzConjecture.Ceiling.FiniteTernaryInverse
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LocalDescentLower LongSuffixPeakLoss TernaryRecordPeakTail ComponentContrast LinearEntranceBalance EntranceSampleMaximal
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

/-- The finite numerical input left open in EntranceSampleMaximal. -/
theorem kersey_bengaline : ∃ C : ℝ, BengalineFloor C := by
  obtain ⟨A,h⟩ := kersey_finite
  refine ⟨(2:ℝ)^A,one_le_pow₀ (by norm_num),?_⟩
  intro R y l o u
  have d : 0 < y := Nat.pos_of_ne_zero (fun e => u (e.symm ▸ dvd_zero 3))
  have b := h.all d l u
  rw [mul_right_comm]
  unfold population
  exact_mod_cast b

/-- One graph and a separate initial sample for every entrance, with
no analytic assumptions. This gives both the individual transfer and
the sum of maxima. -/
theorem kersey_entrances :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ N R H z : ℕ, R ≤ N → H ≤ R →
        ginghamBill H N z/H ≤ 1648*C*organzaWeight N R z/R) ∧
      (∀ N R : ℕ, R ≤ N → ∀ f : ℕ → ℕ, (∀ z ∈ ginghamRange N, f z ≤ R) →
        (∑ z ∈ ginghamRange N, ginghamBill (f z) N z/f z) ≤ 3296*C) := by
  obtain ⟨C,c⟩ := kersey_bengaline
  exact ⟨C,c.1,fun _ _ _ z a b => organza_maximal c a b z,
    fun _ _ a f b => organza_maxima c a f b⟩

end CollatzConjecture.Ceiling.FiniteTernaryInverse
