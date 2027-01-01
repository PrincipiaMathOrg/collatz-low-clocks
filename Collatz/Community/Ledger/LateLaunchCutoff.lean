import Collatz.Community.Ledger.FirstExitRestartLoss
import Collatz.Community.Ledger.RecordSquarePrices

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
# Removing the high launches from the open signed sum

For arbitrary marks closed under shortcuts in the lower half,
including the never-exiting paths. The bound is relative to the
price below the cutoff and requires no sign assumption.
Elementary part of n-024742ac33. Uses the community dyadic
moment and Hou's strict record bound.
-/

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

noncomputable def linonRho := (1+Real.sqrt 3)/(2*Real.sqrt 2)
noncomputable def linonG : ℝ := 10001/10000

lemma linon_positive : 0 < linonRho := by unfold linonRho; positivity
lemma linon_large : 1 < linonG := by norm_num [linonG]
lemma linon_pos : 0 < linonG := zero_lt_one.trans linon_large

lemma linon_sq : linonRho^2 = (2+Real.sqrt 3)/4 := by
  unfold linonRho
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma linon_rate : 2*linonRho^20*linonG^2 < 1 := by
  have a : Real.sqrt 3 ≤ 1732051/1000000 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have l := linon_positive
  have b : linonRho ≤ 965926/1000000 := by
    nlinarith only [linon_sq,a]
  calc
    _ ≤ 2*((965926:ℝ)/1000000)^20*linonG^2 := by gcongr
    _ < 1 := by norm_num [linonG]

noncomputable def linonMoment (m x : ℕ) :=
  (Real.sqrt 3)^shortcutOddCount m x/(Real.sqrt 2)^m

lemma linon_moment_nn (m x : ℕ) : 0 ≤ linonMoment m x := by
  unfold linonMoment
  positivity

lemma linon_dyadic (m r : ℕ) :
    ∑ x ∈ range (2^m*r), linonMoment m x = (2:ℝ)^m*r*linonRho^m := by
  unfold linonMoment linonRho
  rw [← sum_div,sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul,div_pow,mul_pow]
  field_simp

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

lemma linon_sq_moment (m x : ℕ) :
    (2:ℝ)^m*(linonMoment m x)^2=3^shortcutOddCount m x := by
  unfold linonMoment
  rw [div_pow,← pow_mul,← pow_mul,mul_comm (shortcutOddCount m x),mul_comm m 2,
    pow_mul,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  field_simp

lemma linon_affine (l : 2^m ≤ x) :
    (T^[m] x:ℝ) ≤ 2*x*(linonMoment m x)^2 := by
  have b := chino_affine m x
  have z : 2^(m-shortcutOddCount m x) ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)).trans l
  have u : 2^m*T^[m] x ≤ 3^shortcutOddCount m x*(x+x) :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      (b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left z _)))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^m by positivity)
  rw [mul_left_comm,mul_comm (2*x : ℝ),linon_sq_moment,two_mul]
  exact_mod_cast u

lemma linon_pay (l : 2^m ≤ x) (g : 1 ≤ X) (v : (x:ℝ) ≤ X*T^[m] x) :
    1 ≤ 2*X*linonMoment m x := by
  have a : (0:ℝ) < x := by exact_mod_cast (show 0<x from lt_of_lt_of_le (by positivity) l)
  have b : 1 ≤ 2*X*(linonMoment m x)^2 := by
    apply le_of_mul_le_mul_right _ a
    refine le_trans ?_ (le_of_eq (show X*(2*x*(linonMoment m x)^2) =
      2*X*(linonMoment m x)^2*x by ring))
    rw [one_mul]
    exact v.trans (mul_le_mul_of_nonneg_left (linon_affine l) (by linarith))
  have p := linon_moment_nn m x
  rcases le_total (linonMoment m x) 1 with h|h
  · exact b.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  exact one_le_mul_of_one_le_of_one_le (by linarith) h

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

lemma linon_band (l : 2^m ≤ N) (d : 2^m ∣ N)
    (u : S ⊆ Ico N (2*N)) (g : 1 ≤ X) (v : ∀ x ∈ S, (x:ℝ) ≤ X*T^[m] x) :
    baftMass S ≤ 4*X*linonRho^m/N := by
  have p : 0 < N := lt_of_lt_of_le (by positivity) l
  have h : 0 < X := by linarith
  have c : ∑ x ∈ range (2*N), linonMoment m x = 2*(N:ℝ)*linonRho^m := by
    obtain ⟨r,d⟩ := d
    rw [d,mul_left_comm,linon_dyadic]
    push_cast
    ring
  have a : ∑ x ∈ S, linonMoment m x ≤ 2*(N:ℝ)*linonRho^m := by
    rw [← c]
    exact sum_le_sum_of_subset_of_nonneg
      (fun x z => mem_range.mpr (mem_Ico.mp (u z)).2)
      (fun i _ _ => linon_moment_nn _ _)
  have f : (S.card:ℝ) ≤ 2*X*(2*N*linonRho^m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity))
    rw [mul_sum]
    simpa using sum_le_sum (s:=S) (f:=fun _ => (1:ℝ)) (g:=fun x => 2*X*linonMoment m x)
      (fun x e => linon_pay (l.trans (mem_Ico.mp (u e)).1) g (v x e))
  have b : baftMass S ≤ (S.card:ℝ)*(1/(N:ℝ)^2) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x e
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_Ico.mp (u e)).1) _)
  refine b.trans ((mul_le_mul_of_nonneg_right f (by positivity)).trans_eq ?_)
  field_simp
  ring

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

lemma linon_intervals (g : 1 ≤ X) (k : ℕ) (l : 2^m ≤ N) (d : 2^m ∣ N)
    (u : ∀ x ∈ S, N ≤ x ∧ x < N*2^k)
    (v : ∀ x ∈ S, (x:ℝ) ≤ X*T^[m] x) :
    baftMass S ≤ 8*X*linonRho^m/N := by
  have h : 0 < X := by linarith
  have r := linon_positive
  induction k generalizing N S with
  | zero =>
    have e : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x a
      obtain ⟨i,j⟩ := u x a
      rw [pow_zero,mul_one] at j
      omega
    rw [e,baftMass,sum_empty]
    positivity
  | succ k ih =>
    have p : 0 < N := lt_of_lt_of_le (by positivity) l
    let A := S.filter fun x => x < 2*N
    let B := S.filter fun x => ¬x < 2*N
    have e : A ⊆ Ico N (2*N) :=
      fun x z => mem_Ico.mpr ⟨(u x (mem_filter.mp z).1).1,(mem_filter.mp z).2⟩
    have a := linon_band l d e g (fun x z => v x (mem_filter.mp z).1)
    have b : baftMass B ≤ 8*X*linonRho^m/((2*N:ℕ):ℝ) := by
      refine ih (by omega) (dvd_mul_of_dvd_right d _) ?_ (fun x z => v x (mem_filter.mp z).1)
      intro x z
      obtain ⟨f,s⟩ := mem_filter.mp z
      refine ⟨le_of_not_gt s,?_⟩
      rw [mul_comm 2 N,mul_assoc,← pow_succ']
      exact (u _ f).2
    have E : baftMass S = baftMass A + baftMass B :=
      (sum_filter_add_sum_filter_not S (fun x => x < 2*N) _).symm
    rw [E]
    refine (add_le_add a b).trans_eq ?_
    push_cast
    field_simp
    ring

theorem linon_tail (g : 1 ≤ X) (u : ∀ x ∈ S, 2^m ≤ x)
    (v : ∀ x ∈ S, (x:ℝ) ≤ X*T^[m] x) :
    baftMass S ≤ 8*X*linonRho^m/2^m := by
  let k := S.sup id
  have z (x : ℕ) (a : x ∈ S) : x < 2^m*2^k :=
    lt_of_le_of_lt (show x ≤ k from le_sup (f:=id) a)
      ((Nat.lt_two_pow_self (n:=k)).trans_le (Nat.le_mul_of_pos_left _ (by positivity)))
  have o := linon_intervals g k (le_refl (2^m)) dvd_rfl (fun x a => ⟨u x a,z x a⟩) v
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using o

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

lemma linon_twenty (k : ℕ) :
    2^(21*k) * (8*linonG^k*linonRho^(20*k)/2^(20*k)) ≤ 8/linonG^k := by
  have a := linon_pos
  have b := linon_positive
  rw [le_div_iff₀ (by positivity)]
  have g : (2*linonRho^20*linonG^2)^k ≤ 1 :=
    pow_le_one₀ (by positivity) linon_rate.le
  calc
    _ = 8*(2*linonRho^20*linonG^2)^k := by
      rw [show 21*k=20*k+k by omega,pow_add,mul_pow,mul_pow,←pow_mul,←pow_mul]
      field_simp
      ring
    _ ≤ 8 := mul_le_of_le_one_right (by norm_num) g

/-- All starts above the fixed cutoff which have lost at most a factor
G^k at date 20k. Arbitrary subsamples are allowed. -/
theorem linon_high (h : H ≤ 2^(21*k))
    (u : ∀ x ∈ S, 2^(20*k) ≤ x)
    (v : ∀ x ∈ S, (x:ℝ) ≤ linonG^k*T^[20*k] x) :
    H*baftMass S ≤ 8/linonG^k := by
  have g := linon_large
  have a := linon_positive
  have b := linon_pos
  exact (mul_le_mul (show (H:ℝ) ≤ 2^(21*k) by exact_mod_cast h)
    (linon_tail (one_le_pow₀ g.le) u v)
    (by unfold baftMass; positivity) (by positivity)).trans (linon_twenty k)

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

/-- Only shortcut steps with both ends in the lower half are used. -/
def LinonClosed (H : ℕ) (P : ℕ → Prop) :=
  ∀ x, 0 < x → 2*x ≤ H → 2*T x ≤ H → P x → P (T x)

lemma linon_drop (h : 0 < X) (v : X*(T^[m] x) < x) :
    ∃ t ≤ m, RecordAt t x (T^[t] x) ∧ X*(T^[t] x) < x := by
  have e : ∃ t, X*(T^[t] x) < x := ⟨m,v⟩
  let t := Nat.find e
  have z : X*(T^[t] x) < x := Nat.find_spec e
  refine ⟨t,Nat.find_min' e v,⟨rfl,?_⟩,z⟩
  intro i l
  have g : (x:ℝ) ≤ X*(T^[i] x) := le_of_not_gt (Nat.find_min e l)
  exact_mod_cast lt_of_mul_lt_mul_left (z.trans_le g) h.le

lemma linon_odd (p : LinonClosed H P)
    (r : RecordAt t x (T^[t] x)) (l : 0 < T^[t] x) (v : 2*T^[t] x ≤ H)
    (z : P (T^[t] x)) (n : T^[t] x ≤ 2^k) :
    ∃ s ≤ t+k, RecordAt s x (T^[s] x) ∧ 0 < T^[s] x ∧ T^[s] x ≤ T^[t] x ∧
      Odd (T^[s] x) ∧ P (T^[s] x) := by
  induction k generalizing t with
  | zero =>
    have e : T^[t] x = 1 := by rw [pow_zero] at n; omega
    exact ⟨t,by omega,r,l,le_rfl,by rw [e];decide,z⟩
  | succ k ih =>
    rcases Nat.even_or_odd (T^[t] x) with a|a
    · have y : T^[t+1] x=T^[t] x/2 := by rw [Function.iterate_succ_apply',T,ite_eq_left a]
      rw [pow_succ'] at n
      have u := Nat.even_iff.mp a
      have b : RecordAt (t+1) x (T^[t+1] x) := by
        refine ⟨rfl,?_⟩
        intro i g
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ g) with d|d
        · exact lt_trans (by omega) (r.2 i d)
        rw [d]
        omega
      have c : P (T^[t+1] x) := by
        have g : 2*T^[t+1] x ≤ H := by omega
        rw [Function.iterate_succ_apply'] at g ⊢
        exact p _ l v g z
      obtain ⟨s,a₁,e,f,m,j,w⟩ := ih b (by omega) (by omega) c (by omega)
      exact ⟨s,by omega,e,f,by omega,j,w⟩
    exact ⟨t,by omega,r,l,le_rfl,a,z⟩

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

def linonCut (H : ℕ) := Nat.log 3 (H/2)

lemma linon_time (h : 2 ≤ H) (l : 2*x ≤ H) (e : 2^m ≤ x)
    (u : ChinoLate H (linonCut H) x) (v : ChinoExit H t x) : m ≤ t := by
  let j := shortcutOddCount t x
  have c := u t v
  have a : H < 2*3^j := by
    have d := Nat.lt_pow_succ_log_self (by decide : 1<3) (H/2)
    have z := Nat.pow_le_pow_right (by decide : 0<3) c
    change 3^(Nat.log 3 (H/2)+1) ≤ 3^j at z
    omega
  have p := v.top h l
  have g : 3^j*x ≤ 2^t*H := by
    have z := shortcutSlope_mul_le_shortcutIterate t x
    rw [shortcutSlope_eq_three_pow] at z
    exact z.trans (Nat.mul_le_mul_left _ p)
  by_contra! r
  have q : 2^(t+1) ≤ x := (Nat.pow_le_pow_right (by decide : 0<2) r).trans e
  have f := Nat.mul_lt_mul_of_pos_left a (by positivity : 0 < 2^t)
  rw [← mul_assoc,← pow_succ,mul_comm (2^(t+1))] at f
  exact f.not_ge ((Nat.mul_le_mul_left _ q).trans g)

lemma linon_low (h : 2 ≤ H) (l : 2*x ≤ H) (e : 2^m ≤ x)
    (u : ChinoLate H (linonCut H) x) (a : T^[m] x ≤ x) :
    ∀ i ≤ m, 2*T^[i] x ≤ H := by
  intro i b
  by_contra! f
  have d : ∃ t, H < 2*T^[t] x := ⟨i,f⟩
  have p : ChinoExit H (Nat.find d) x :=
    ⟨Nat.find_spec d,fun t z => le_of_not_gt (Nat.find_min d z)⟩
  have k := linon_time h l e u p
  have w := Nat.find_min' d f
  rw [show i=m by omega] at f
  omega

lemma linon_preserve (p : LinonClosed H P) (l : 0 < x) (u : P x)
    (v : ∀ i ≤ m, 2*T^[i] x ≤ H) : P (T^[m] x) := by
  induction m with
  | zero => exact u
  | succ m ih =>
    have e := v (m+1) le_rfl
    rw [Function.iterate_succ_apply'] at e ⊢
    exact p _ (shortcutIterate_pos l _) (v m (by omega)) e
      (ih (fun _ z => v _ (by omega)))

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

noncomputable def linonBox (P : ℕ → Prop) (L : ℕ) :=
  (range L).filter fun x => 0<x ∧ Odd x ∧ P x

lemma linon_cover (p : LinonClosed H P) (h : 2 ≤ H) (a : H ≤ 2^(21*k+21))
    (l : 2*x ≤ H) (e : 2^(20*k) ≤ x) (q : x ∈ linonBox P L)
    (u : ChinoLate H (linonCut H) x)
    (v : linonG^k * T^[20*k] x < (x:ℝ)) :
    ∃ t ∈ range (41*k+22), BuckskinTo (fun _ => linonG^k) t (linonBox P L) x := by
  obtain ⟨r,b,_,w⟩ := mem_filter.mp q
  have E := mem_range.mp r
  have g : 1 ≤ linonG^k := one_le_pow₀ linon_large.le
  have f : T^[20*k] x ≤ x := by
    exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg _) g).trans v.le)
  have d := linon_low h l e u f
  obtain ⟨t,z,G,V⟩ := linon_drop (by linarith : 0 < linonG^k) v
  have I := G.start
  have y := linon_preserve p b w (m:=t) (fun i j => d i (j.trans z))
  obtain ⟨s,o,A,m,U,c,B⟩ := linon_odd p G (shortcutIterate_pos b _) (d t z) y
    (by omega : T^[t] x ≤ 2^(21*k+21))
  refine ⟨s,mem_range.mpr (by omega),T^[s] x,mem_filter.mpr
    ⟨mem_range.mpr (by omega),m,c,B⟩,A,?_⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr U) (by linarith)).trans V.le

lemma linon_dates (v : ∀ x ∈ S, ∃ t ∈ range (41*k+22),
      BuckskinTo (fun _ => linonG^k) t (linonBox P L) x) :
    baftMass S ≤ (12*((41:ℝ)*k+22)^2/linonG^k)*baftMass (linonBox P L) := by
  let A := linonBox P L
  let w := fun _ : ℕ => linonG^k
  have g := linon_pos
  have a : ∀ y ∈ A, 0<y := fun y z => (mem_filter.mp z).2.1
  refine le_trans (baft_cover S (range (41*k+22)) (fun t => BuckskinTo w t A)
    (fun _ => (12*((41:ℝ)*k+22)/linonG^k)*baftMass A) v ?_) ?_
  · intro t h
    have d : (t:ℝ) ≤ 41*k+21 := by exact_mod_cast (show t ≤ 41*k+21 by have := mem_range.mp h; omega)
    refine (buckskin_targets (w:=w) (t:=t) (by unfold w; positivity) a
      (fun x z => (mem_filter.mp z).2)).trans ?_
    have f : 0 ≤ baftMass A := by unfold baftMass; positivity
    apply mul_le_mul_of_nonneg_right _ f
    unfold buckskinRate w
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  unfold A
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

lemma linon_early (h : 12 ≤ H) (l : ∀ x ∈ S, 2*x ≤ H) :
    H*baftMass (S.filter fun x => ¬ ChinoLate H (linonCut H) x)
      ≤ 64*((linonCut H:ℝ)+1) := by
  let A := S.filter fun x => ¬ ChinoLate H (linonCut H) x
  let F (i x : ℕ) := ∃ t, ChinoVisit H t i x
  have f : ∀ x ∈ A, ∃ i ∈ range (linonCut H+1), F i x := by
    intro x e
    obtain ⟨u,v⟩ := mem_filter.mp e
    unfold ChinoLate at v
    push Not at v
    obtain ⟨t,a,b⟩ := v
    exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le b),t,rfl,a.high,a.top (by omega) (l x u)⟩
  have a : ∀ i ∈ range (linonCut H+1), baftMass (A.filter (F i)) ≤ 64/H := by
    intro i e
    have d := Nat.le_of_lt_succ (mem_range.mp e)
    have z : 3^i ≤ H/2 := (Nat.pow_le_pow_right (by decide : 0<3) d).trans
      (Nat.pow_log_le_self _ (by omega))
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact early_square_layer (j:=i) h (by omega) (fun _ z => (mem_filter.mp z).2)
  have o := baft_cover A (range (linonCut H+1)) F (fun _ => 64/H) f a
  refine (mul_le_mul_of_nonneg_left o (Nat.cast_nonneg H)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  field_simp

noncomputable def linonLate (P : ℕ → Prop) (H L : ℕ) :=
  (linonBox P L).filter (ChinoLate H (linonCut H))

lemma linon_total (h : 12 ≤ H) (l : L ≤ H/2+1) :
    H*baftMass (linonBox P L) ≤ H*baftMass (linonLate P H L) + 64*((linonCut H:ℝ)+1) := by
  have a := linon_early (S:=linonBox P L) h (fun x z => by
    have := mem_range.mp (mem_filter.mp z).1
    omega)
  unfold linonLate baftMass
  rw [← sum_filter_add_sum_filter_not (linonBox P L) (ChinoLate H (linonCut H)),mul_add]
  exact add_le_add le_rfl a

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

lemma linon_high_wide (h : H ≤ 2^(21*k+21))
    (u : ∀ x ∈ S, 2^(20*k) ≤ x)
    (v : ∀ x ∈ S, (x:ℝ) ≤ linonG^k*T^[20*k] x) :
    H*baftMass S ≤ 16777216/linonG^k := by
  have b := linon_high (H:=2^(21*k)) le_rfl u v
  have l : (H:ℝ) ≤ (2:ℝ)^21 * ↑((2:ℕ)^(21*k)) := by
    exact_mod_cast (show H ≤ 2^21*2^(21*k) by rwa [← pow_add,add_comm 21])
  refine (mul_le_mul_of_nonneg_right l (by unfold baftMass; positivity)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring)

noncomputable def linonBelow (P : ℕ → Prop) (H L N : ℕ) :=
  H * baftMass ((linonLate P H L).filter (fun x => x<N))

noncomputable def linonAbove (P : ℕ → Prop) (H L N : ℕ) :=
  H * baftMass ((linonLate P H L).filter (fun x => ¬x<N))

lemma linon_split (P : ℕ → Prop) (H L N : ℕ) :
    H*baftMass (linonLate P H L) = linonBelow P H L N + linonAbove P H L N := by
  unfold linonBelow linonAbove baftMass
  rw [← mul_add,sum_filter_add_sum_filter_not]

lemma linon_clock_bound (h : 12 ≤ H) (a : H ≤ 2^(21*k+21)) : linonCut H ≤ 21*k+21 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have v : 3^linonCut H ≤ H/2 := Nat.pow_log_le_self _ (by omega)
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (v.trans (by omega))

theorem linon_remainder (p : LinonClosed H P) (h : 12 ≤ H)
    (a : H ≤ 2^(21*k+21)) (l : L ≤ H/2+1) (b : 2^(20*k) ≤ N) :
    linonAbove P H L N ≤
      16777216/linonG^k + (12*((41:ℝ)*k+22)^2/linonG^k)*
        (linonBelow P H L N + linonAbove P H L N + 64*(21*k+22)) := by
  let S := (linonLate P H L).filter (fun x => ¬x<N)
  let R (x : ℕ) := (x:ℝ) ≤ linonG^k*T^[20*k] x
  have U (x : ℕ) (z : x ∈ S) : 2^(20*k) ≤ x :=
    b.trans (le_of_not_gt (mem_filter.mp z).2)
  have f := linon_high_wide (S:=S.filter R) a (fun x z => U x (mem_filter.mp z).1)
    (fun _ z => (mem_filter.mp z).2)
  have c : ∀ x ∈ S.filter (fun x => ¬ R x), ∃ t ∈ range (41*k+22),
      BuckskinTo (fun _ => linonG^k) t (linonBox P L) x := by
    intro x z
    obtain ⟨o,w⟩ := mem_filter.mp z
    obtain ⟨y,d⟩ := mem_filter.mp (mem_filter.mp o).1
    have r := mem_range.mp (mem_filter.mp y).1
    exact linon_cover p (by omega) a (by omega) (U _ o) y d (lt_of_not_ge w)
  change H*baftMass S ≤ _
  rw [show baftMass S = baftMass (S.filter R) + baftMass (S.filter fun x => ¬ R x)
        from (sum_filter_add_sum_filter_not S R _).symm,mul_add]
  refine add_le_add f ((mul_le_mul_of_nonneg_left (linon_dates c) (Nat.cast_nonneg H)).trans ?_)
  rw [mul_left_comm,← linon_split]
  have g := linon_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have u := linon_total (P:=P) h l
  have e : (linonCut H:ℝ) ≤ 21*k+21 := by exact_mod_cast linon_clock_bound h a
  exact u.trans (by linarith)

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

noncomputable def linonQ (k : ℕ) := (150000000:ℝ)*k^3/linonG^k

lemma linon_cubic (h : 1 ≤ X) :
    16777216 + 12*(41*X+22)^2*(64*(21*X+22)) ≤ 150000000*X^3 := by
  have a : 1 ≤ X^3 := one_le_pow₀ h
  have u : 0 < X := by linarith
  calc
    _ ≤ 16777216*X^3 + 12*(63*X)^2*(64*(43*X)) := by gcongr <;> linarith
    _ ≤ 150000000*X^3 := by linarith

lemma linon_control (e : 1 ≤ k) (v : 0 ≤ X) (w : 0 ≤ Y) (f : 2*linonQ k ≤ 1)
    (u : Y ≤ 16777216/linonG^k + (12*((41:ℝ)*k+22)^2/linonG^k)*(X+Y+64*(21*k+22))) :
    Y ≤ 2*linonQ k*(1+X) := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast e
  have b := linon_pos
  have c := linon_cubic a
  have d : 12*((41:ℝ)*k+22)^2 ≤ 150000000*k^3 := by
    refine le_trans ?_ c
    nlinarith only [mul_nonneg (sq_nonneg (41*(k:ℝ)+22))
      (show 0 ≤ 64*(21*(k:ℝ)+22)-1 by linarith)]
  have g : Y ≤ linonQ k*(1+X+Y) := by
    refine u.trans ?_
    unfold linonQ
    rw [div_mul_eq_mul_div,← add_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [c,mul_le_mul_of_nonneg_right d (add_nonneg v w)]
  linarith only [g,mul_le_mul_of_nonneg_right f w]

theorem linon_relative (p : LinonClosed H P) (h : 12 ≤ H)
    (a : H ≤ 2^(21*k+21)) (l : L ≤ H/2+1) (b : 2^(20*k) ≤ N)
    (e : 1 ≤ k) (f : 2*linonQ k ≤ 1) :
    linonAbove P H L N ≤ 2*linonQ k*(1+linonBelow P H L N) :=
  linon_control e (by unfold linonBelow baftMass; positivity)
    (by unfold linonAbove baftMass; positivity) f (linon_remainder p h a l b)

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

noncomputable def linonR : ℝ := 20001/20000

lemma linon_power (a : H ≤ 2^(21*k+21)) (l : 1 ≤ k) :
    (H:ℝ)^((1000000:ℝ)⁻¹) ≤ linonR^k := by
  have g : 1 < linonR := by norm_num [linonR]
  have z : 2 ≤ linonR^20000 := by
    have e := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/20000) 20000
    rw [show linonR = 1+1/20000 by norm_num [linonR]]
    exact le_trans (by norm_num) e
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (pow_nonneg (by linarith) _) (by norm_num)]
  rw [show (1000000:ℝ) = ↑(1000000:ℕ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ (2:ℝ)^(21*k+21) := by exact_mod_cast a
    _ ≤ (linonR^20000)^(21*k+21) := pow_le_pow_left₀ (by norm_num) z _
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ g.le (by omega)

lemma linon_q_power :
    ∀ᶠ k : ℕ in atTop, 2*linonQ k*linonR^k ≤ 1 := by
  have v := tendsto_pow_const_div_const_pow_of_one_lt 3
    (by norm_num [linonG,linonR] : 1 < linonG/linonR)
  have f : Tendsto (fun k : ℕ => 2*linonQ k*linonR^k) atTop (𝓝 0) := by
    have a := v.const_mul 300000000
    rw [mul_zero] at a
    refine a.congr' (Eventually.of_forall fun k => ?_)
    unfold linonQ
    rw [div_pow,div_div_eq_mul_div]
    ring
  exact (f.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h

def linonIndex (H : ℕ) := Nat.log 2 H / 21

lemma linon_index : Tendsto linonIndex atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^(b*21))] with H h
  exact (Nat.le_div_iff_mul_le (by decide : 0<21)).2
    (Nat.le_log_of_pow_le (by decide : 1<2) h)

lemma linon_height (h : 0 < H) (a : H^20 ≤ N^21) :
    H ≤ 2^(21*linonIndex H+21) ∧ 2^(20*linonIndex H) ≤ N := by
  unfold linonIndex
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) H).le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  apply (Nat.pow_le_pow_iff_left (by decide : 21 ≠ 0)).mp
  rw [← pow_mul,show 20*(Nat.log 2 H/21)*21=(Nat.log 2 H/21*21)*20 by ring,pow_mul]
  exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.div_mul_le_self (Nat.log 2 H) 21)).trans (Nat.pow_log_le_self _ h.ne')) 20).trans a

end CollatzConjecture.Ceiling.LateLaunchCutoff

namespace CollatzConjecture.Ceiling.LateLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

/-- The cutoff may be any N with N^21 at least H^20.
All quantifiers after the height are uniform. -/
theorem late_launch_cut :
    ∀ᶠ H : ℕ in atTop, ∀ (P : ℕ → Prop) (L N : ℕ),
      LinonClosed H P → L ≤ H/2+1 → H^20 ≤ N^21 →
      (H:ℝ)^((1000000:ℝ)⁻¹)*linonAbove P H L N ≤
        1+linonBelow P H L N := by
  filter_upwards [eventually_ge_atTop 12,linon_index.eventually (eventually_ge_atTop 1),
    linon_index.eventually linon_q_power] with H h e g
  intro P L N p l a
  obtain ⟨b,c⟩ := linon_height (by omega : 0 < H) a
  have u := linon_pos
  have q : 0 ≤ 2*linonQ (linonIndex H) := by unfold linonQ; positivity
  have r : 1 ≤ linonR^(linonIndex H) := one_le_pow₀ (by norm_num [linonR])
  have d := (le_mul_of_one_le_right q r).trans g
  have z : 0 ≤ linonBelow P H L N := by unfold linonBelow baftMass; positivity
  have y : 0 ≤ linonAbove P H L N := by unfold linonAbove baftMass; positivity
  refine (mul_le_mul (linon_power b e) (linon_relative p h b l c e d)
    y (by linarith)).trans ?_
  rw [← mul_assoc,mul_comm (linonR^_)]
  exact mul_le_of_le_one_left (by positivity) g

end CollatzConjecture.Ceiling.LateLaunchCutoff
