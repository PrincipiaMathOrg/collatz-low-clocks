import Collatz.Community.Ledger.SelectedLandingRates
import Collatz.Community.Ledger.CommonSetClockLaw
import Collatz.Community.Ledger.SparseNonperiodicCover
import Collatz.Community.Ledger.AnyDateVisit
import Collatz.Community.Ledger.MovingLandingLaw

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
# First retained records and a reciprocal upper bound

Part of n-643274cbc4. Based on Eric Hou's strict record argument
n-470c81cb72, the uniform passage estimates, the community estimates
for rare words and cycles, and Sven Ullrich's octave flux comparison.

Use the shortcut T, 1/2 <= C < 1 and C^m <= 1/2. Allow the sites P,
including all nonperiodic sites. Retain y if none of its next
floor(log2 y) shortcut values is both allowed and strictly below Cy.
P=True gives the plain finite test. P=nonperiodic keeps a nonperiodic
first retained site from every nonperiodic start (burlap_transient).

The first retained site, including the initial point, is a strict
record reached within m L^2 moves from x<2^L. Its law has an exponential
tail on the dyadic index, uniformly over all initial samples (burlap_tail).
Every test Q on this site has a limiting probability rho (burlap_limit).
If w is the sum of reciprocals of the positive retained sites passing Q
below 2^q, and D=m(4q+1)^2, then for every positive integer a,
uniformly for sufficiently large q,

  log(4/3) rho <= 6 (D+1)^2 w + B_a / q^a               (burlap_density)
  sample frequency <= B'_a (6 (D+1)^2 w + 1/q^a)        (burlap_upper).

For the limiting density of starts missing one, use Q = misses one
and prime to three (burlap_missing). The constants and onset are not
evaluated here. This does not establish that the reciprocal sum
on the sites missing one is zero, or either of the two open steps.
-/

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
/-- A permitted drop must end in P. For the plain rule take P identically
true. For transient agreement take the complement of ordinary cycles. -/
def BurlapSlow (C : ℝ) (P : ℕ → Prop) (x : ℕ) :=
  ¬ ∃ i : ℕ, 0 < i ∧ i ≤ Nat.log 2 x ∧ (T^[i] x:ℝ) < C*x ∧ P (T^[i] x)

structure BurlapControl (C : ℝ) (m : ℕ) : Prop where
  positive : 0 < C
  small : C < 1
  half : C^m ≤ 1/2

lemma burlap_zero (C : ℝ) (P : ℕ → Prop) : BurlapSlow C P 0 := by
  rintro ⟨i,u,v,_⟩
  simp at v
  omega

lemma burlap_next (g : BurlapControl C m) (p : ¬ BurlapSlow C P x) :
    ∃ i : ℕ, 0 < i ∧ i ≤ Nat.log 2 x ∧ (T^[i] x:ℝ) < C*x ∧ T^[i] x < x ∧ P (T^[i] x) := by
  obtain ⟨i,l,h,v,w⟩ := not_not.mp p
  have d := v.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg x) g.small.le)
  exact ⟨i,l,h,v,by exact_mod_cast d,w⟩

lemma burlap_advance (g : BurlapControl C m) (e : x < 2^L)
    (v : ∀ t ≤ n*L, ¬ BurlapSlow C P (T^[t] x)) :
    ∃ t ≤ n*L, T^[t] x < 2^L ∧ (T^[t] x:ℝ) ≤ C^n*x := by
  induction n with
  | zero => exact ⟨0,by omega,e,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at v ⊢
    obtain ⟨t,l,p,q⟩ := ih (fun i h => v i (by omega))
    have w := v t (by omega)
    have z : T^[t] x ≠ 0 := fun h => w (h.symm ▸ burlap_zero C P)
    obtain ⟨i,_,u,d,r,_⟩ := burlap_next g w
    have a := Nat.log_lt_of_lt_pow z p
    refine ⟨i+t,by omega,?_⟩
    rw [Function.iterate_add_apply,pow_succ',mul_assoc]
    exact ⟨r.trans p,d.le.trans (mul_le_mul_of_nonneg_left q g.positive.le)⟩

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
theorem burlap_time (g : BurlapControl C m) (P : ℕ → Prop) (e : x < 2^L) :
    ∃ t ≤ m*L^2, BurlapSlow C P (T^[t] x) := by
  by_contra! h
  rw [sq,← Nat.mul_assoc] at h
  obtain ⟨t,l,_,q⟩ := burlap_advance g e h
  have a : T^[t] x ≠ 0 := fun p => h t l (p.symm ▸ burlap_zero C P)
  have f : (1:ℝ) ≤ T^[t] x := by exact_mod_cast Nat.pos_of_ne_zero a
  rw [pow_mul] at q
  have v := pow_le_pow_left₀ (pow_nonneg g.positive.le m) g.half L
  have w := (f.trans q).trans (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg x))
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),one_mul] at w
  exact e.not_ge (by exact_mod_cast w)

lemma burlap_exists (g : BurlapControl C m) (P : ℕ → Prop) (x : ℕ) :
    ∃ t, BurlapSlow C P (T^[t] x) := by
  obtain ⟨t,_,p⟩ := burlap_time g P (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)
  exact ⟨t,p⟩

noncomputable def burlapDate (g : BurlapControl C m) (P : ℕ → Prop) (x : ℕ) :=
  Nat.find (burlap_exists g P x)

noncomputable def burlapSite (g : BurlapControl C m) (P : ℕ → Prop) (x : ℕ) :=
  T^[burlapDate g P x] x

lemma burlap_hit (g : BurlapControl C m) (P : ℕ → Prop) (x : ℕ) :
    BurlapSlow C P (burlapSite g P x) := Nat.find_spec (burlap_exists g P x)

lemma burlap_before (g : BurlapControl C m) (e : i < burlapDate g P x) :
    ¬ BurlapSlow C P (T^[i] x) := Nat.find_min (burlap_exists g P x) e

lemma burlap_date (g : BurlapControl C m) (P : ℕ → Prop) (e : x < 2^L) :
    burlapDate g P x ≤ m*L^2 := by
  obtain ⟨_,p,b⟩ := burlap_time g P e
  exact (Nat.find_min' (burlap_exists g P x) b).trans p

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
/-- Every point before the first retained site is strictly larger. -/
theorem burlap_record (g : BurlapControl C m) (P : ℕ → Prop) (x : ℕ) :
    RecordAt (burlapDate g P x) x (burlapSite g P x) := by
  refine ⟨rfl,?_⟩
  intro i e
  let t := burlapDate g P x
  have p : i ∈ range t := mem_range.mpr e
  obtain ⟨j,l,v⟩ := exists_min_image (range t) (fun u => T^[u] x) ⟨i,p⟩
  have f : j < t := mem_range.mp l
  have b := v i p
  apply lt_of_lt_of_le _ b
  by_contra! h
  obtain ⟨d,_,q,u,w,a⟩ := burlap_next g (burlap_before g (show j < burlapDate g P x from f))
  have z : t < d+j := by
    rw [← Function.iterate_add_apply] at w
    rcases lt_trichotomy (d+j) t with r|r|r
    · exact (w.not_ge (v _ (mem_range.mpr r))).elim
    · rw [r] at w
      exact (w.not_ge h).elim
    exact r
  have y : T^[d+j-t] (burlapSite g P x) = T^[d] (T^[j] x) := by
    change T^[d+j-t] (T^[t] x) = _
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.sub_add_cancel z.le]
  apply burlap_hit g P x
  refine ⟨d+j-t,by omega,?_,?_,by rw [y];exact a⟩
  · exact (show d+j-t ≤ d by omega).trans (q.trans (Nat.log_mono_right h))
  rw [y]
  exact u.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) g.positive.le)

lemma burlap_positive (g : BurlapControl C m) (P : ℕ → Prop) (p : 0 < x) :
    0 < burlapSite g P x := by
  have t := lower_clock x (burlapDate g P x)
  exact Nat.pos_of_ne_zero fun v => by
    change T^[burlapDate g P x] x = 0 at v
    rw [v,Nat.mul_zero] at t
    omega

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
lemma burlap_shift (g : BurlapControl C m) (l : i ≤ burlapDate g P x) :
    burlapSite g P (T^[i] x) = burlapSite g P x := by
  let t := burlapDate g P x
  let j := burlapDate g P (T^[i] x)
  have z : BurlapSlow C P (T^[t-i] (T^[i] x)) := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]
    exact burlap_hit g P x
  have v : j ≤ t-i := Nat.find_min' (burlap_exists g P _) z
  have q : t ≤ j+i := by
    apply Nat.find_min' (burlap_exists g P x)
    rw [Function.iterate_add_apply]
    exact burlap_hit g P _
  have f : i ≤ t := l
  change T^[j] (T^[i] x) = T^[t] x
  rw [← Function.iterate_add_apply,show j+i=t by omega]

lemma burlap_restart (g : BurlapControl C m) (p : burlapSite g P x ≤ R) :
    burlapSite g P (entry R x) = burlapSite g P x := by
  have h : ∃ t, T^[t] x ≤ R := ⟨_,p⟩
  have r : entry R x = T^[Nat.find h] x :=
    entry_at (Nat.find_spec h) (fun _ l => lt_of_not_ge (Nat.find_min h l))
  rw [r]
  exact burlap_shift g (Nat.find_min' h p)

lemma burlap_early (g : BurlapControl C m) (P : ℕ → Prop) (h : x ≤ R) :
    burlapSite g P (entry R x) = burlapSite g P x :=
  burlap_restart g ((burlap_record g P x).start.trans h)

theorem burlap_charge (g : BurlapControl C m) (P : ℕ → Prop)
    (v : 2*N ≤ 2^L) (a : ∀ y ∈ A, 0 < y) :
    (((Ico N (2*N)).filter fun x => burlapSite g P x ∈ A).card:ℝ) ≤
      6*((m:ℝ)*L^2+1)^2*N*targetFee A := by
  have z : ((m*L^2:ℕ):ℝ) = (m:ℝ)*L^2 := by push_cast;rfl
  rw [← z]
  refine records_charge (filter_subset ..) a ?_
  intro x h
  obtain ⟨l,p⟩ := mem_filter.mp h
  exact ⟨_,burlap_date g P ((mem_Ico.mp l).2.trans_le v),_,p,burlap_record g P x⟩

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
lemma burlap_track (x t : ℕ) : reachesTarget (T^[t] x) x := by
  induction t with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨i,u⟩ := ih
    refine ⟨(1+(T^[t] x)%2)+i,?_⟩
    rw [Function.iterate_add_apply,u,noon_step,Function.iterate_succ_apply']

lemma burlap_cyclic (h : Cyclic x) (t : ℕ) : Cyclic (T^[t] x) := by
  obtain ⟨i,v⟩ := burlap_track x t
  obtain ⟨d,p,b⟩ := h
  refine ⟨d,p,?_⟩
  rw [← v,← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,b]

/-- On the version that permits drops only to nonperiodic points, the
first retained point is still transient on every transient input. -/
theorem burlap_transient (g : BurlapControl C m) (p : ¬ Cyclic x) :
    ¬ Cyclic (burlapSite g (fun y => ¬ Cyclic y) x) := by
  let P := fun y => ¬ Cyclic y
  let t := burlapDate g P x
  intro u
  change Cyclic (T^[t] x) at u
  rcases t.eq_zero_or_pos with e|e
  · rw [e,Function.iterate_zero_apply] at u
    exact p u
  obtain ⟨i,v,_,_,_,a⟩ :=
    burlap_next g (burlap_before g (show t-1 < burlapDate g P x from Nat.sub_lt e (by decide)))
  apply a
  rw [← Function.iterate_add_apply,show i+(t-1)=i-1+t by omega,Function.iterate_add_apply]
  exact burlap_cyclic u _

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
lemma burlap_count_exp (h : 2^(20*j) ≤ 4*3^i) :
    429*(j+1) < 34*(i+14) := by
  have v := Nat.pow_le_pow_left h 34
  rw [mul_pow,← pow_mul,← pow_mul] at v
  have a : 3^(429*j) ≤ 2^(20*j*34) := by
    rw [show 20*j*34=680*j by ring,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (show 3^429 ≤ (2:ℕ)^680 by decide +kernel) _
  have f : 3^(429*j) < 3^(47+i*34) := by
    rw [pow_add]
    exact (a.trans v).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide : 4^34 < 3^47) (by positivity))
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp f
  omega

lemma burlap_high (l : cragH j ≤ x) (u : x < cragH (j+1))
    (v : x ≤ 2*T^[20*j] x) : x ∈ valeRare (j+1) := by
  have d := (shortcut_affine_bounds x (20*j)).2
  rw [odds_count] at d
  have b : 0 < x := (crag_pos _).trans_le l
  have r : 2^(20*j) ≤ x := l
  have g : 2^(20*j) ≤ 4*3^shortcutOddCount (20*j) x := by
    apply Nat.le_of_mul_le_mul_right _ b
    calc
      _ ≤ 2^(20*j)*(2*T^[20*j] x) := Nat.mul_le_mul_left _ v
      _ = 2*(2^(20*j)*T^[20*j] x) := by ring
      _ ≤ 2*(3^shortcutOddCount (20*j) x*(x+2^(20*j))) := Nat.mul_le_mul_left _ d
      _ ≤ 2*(3^shortcutOddCount (20*j) x*(x+x)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have a : shortcutOddCount (20*j) x ≤ shortcutOddCount (20*(j+1)) x := by
    apply (monotone_nat_of_le_succ (f:=fun i => shortcutOddCount i x)
      (fun i => by rw [shortcutOddCount_succ_last];omega)) (by omega)
  exact mem_filter.mpr ⟨mem_range.mpr u,by have := burlap_count_exp g; omega⟩

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
/-- Both the plain rule and the version that ignores drops onto a
cycle admit every nonperiodic destination. -/
def BurlapAllows (P : ℕ → Prop) := ∀ y, ¬ P y → Cyclic y

noncomputable def burlapCycles (N j : ℕ) :=
  (valeCycles (j+1)).filter (fun z => N ≤ 4*z)

lemma burlap_low (c : 1/2 ≤ C) (v : BurlapAllows P)
    (l : cragH j ≤ x) (u : x < cragH (j+1))
    (p : BurlapSlow C P x) (a : x ∉ valeRare (j+1)) (h : N ≤ x) :
    ∃ t ≤ 20*j, ∃ y ∈ burlapCycles N j, RecordAt t x y := by
  have b : 0 < x := (crag_pos _).trans_le l
  have f : ∃ t, 2*T^[t] x < x := ⟨20*j,lt_of_not_ge (fun z => a (burlap_high l u z))⟩
  let t := Nat.find f
  have d : 2*T^[t] x < x := Nat.find_spec f
  have g : t ≤ 20*j := Nat.find_min' f (lt_of_not_ge (fun z => a (burlap_high l u z)))
  have o : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e,Function.iterate_zero_apply] at d;omega
  have e : ∀ i < t, x ≤ 2*T^[i] x := fun _ q => le_of_not_gt (Nat.find_min f q)
  have z : Cyclic (T^[t] x) := by
    refine v _ fun w => p ⟨t,o,g.trans (Nat.le_log_of_pow_le (by decide) l),?_,w⟩
    have r : 2*(T^[t] x:ℝ) < x := by exact_mod_cast d
    linarith only [r,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg x)]
  have q : x ≤ 4*T^[t] x := by
    have r := lower_clock (T^[t-1] x) 1
    rw [← Function.iterate_add_apply,show 1+(t-1)=t by omega,pow_one] at r
    have y := e (t-1) (by omega)
    omega
  refine ⟨t,g,_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),z⟩,h.trans q⟩,
    rfl,fun i w => ?_⟩
  have := e i w
  omega

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
noncomputable def burlapShell (C : ℝ) (P : ℕ → Prop) (h : ℕ) :=
  (Ico (2^h) (2*(2^h))).filter (BurlapSlow C P)

lemma burlap_cyclic_fee (p : 0 < N) (j : ℕ) :
    (N:ℝ)*targetFee (burlapCycles N j) ≤ 4*(valeCycles (j+1)).card := by
  rw [targetFee,mul_sum]
  have z : burlapCycles N j ⊆ valeCycles (j+1) := filter_subset ..
  refine (sum_le_sum (g:=fun _ => (4:ℝ)) (fun y w => ?_)).trans ?_
  · have f := (mem_filter.mp w).2
    have d : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
    rw [← mul_div_assoc,mul_one,div_le_iff₀ d]
    exact_mod_cast f
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card z)) (by norm_num)

theorem burlap_count (c : 1/2 ≤ C) (v : BurlapAllows P)
    (l : 20*j ≤ k) (u : k < 20*(j+1)) :
    ((burlapShell C P k).card:ℝ) ≤
      1700*524272^(j+1)+24*(20*(j:ℝ)+1)^2*(3443*((j:ℝ)+2)^2*524272^(j+2)) := by
  let N := 2^k
  let A := burlapShell C P k \ valeRare (j+1)
  have f : 0 < N := by unfold N; positivity
  have r : A ⊆ Ico N (2*N) :=
    fun x e => (mem_filter.mp (mem_sdiff.mp e).1).1
  have w : ∀ y ∈ burlapCycles N j, 0 < y := by
    intro y d
    have := (mem_filter.mp d).2
    omega
  have z : (A.card:ℝ) ≤ 6*((↑(20*j:ℕ):ℝ)+1)^2*N*targetFee (burlapCycles N j) := by
    refine records_charge r w fun x a => ?_
    obtain ⟨h,n⟩ := mem_sdiff.mp a
    obtain ⟨b,d⟩ := mem_filter.mp h
    obtain ⟨e,g⟩ := mem_Ico.mp b
    rw [← pow_succ'] at g
    exact burlap_low c v ((Nat.pow_le_pow_right (by decide) l).trans e)
      (g.trans_le (Nat.pow_le_pow_right (by decide) u)) d n e
  have b : ((burlapShell C P k).card:ℝ) ≤ (valeRare (j+1)).card + (A.card:ℝ) := by
    have s : burlapShell C P k ⊆ valeRare (j+1) ∪ A := by
      intro x p
      by_cases e : x ∈ valeRare (j+1)
      · exact mem_union_left _ e
      exact mem_union_right _ (mem_sdiff.mpr ⟨p,e⟩)
    exact_mod_cast ((card_le_card s).trans (card_union_le ..))
  refine b.trans (add_le_add (by exact_mod_cast vale_small (j+1)) (z.trans ?_))
  push_cast
  have t : ((valeCycles (j+1)).card:ℝ) ≤ 3443*((j:ℝ)+2)^2*524272^(j+2) := by
    have b := Nat.cast_le (α:=ℝ) |>.mpr (vale_cycles (j+1))
    push_cast at b
    convert b using 1
    ring
  have h := (burlap_cyclic_fee f j).trans (mul_le_mul_of_nonneg_left t (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (20*(j:ℝ)+1))]

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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
lemma burlap_absorb :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ((j:ℝ)+2)^4*524272^j ≤ B*2^(19*j) := by
  obtain ⟨B,h,w⟩ := headland_exp 4 (z:=524272/(2^19)) (by norm_num) (by norm_num)
  refine ⟨B*(2^19)^2,by positivity,?_⟩
  intro j
  have v := w (j+2) (by omega)
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),pow_add,pow_add (2^19:ℝ)] at v
  push_cast at v
  rw [pow_mul]
  have z : (524272:ℝ)^j*524272^2*((j:ℝ)+2)^4 ≥ 524272^j*((j:ℝ)+2)^4 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num))
      (by positivity)
  linarith only [v,z]

lemma burlap_poly (j : ℕ) :
    1700*524272^(j+1)+24*(20*(j:ℝ)+1)^2*(3443*((j:ℝ)+2)^2*524272^(j+2)) ≤
      10^23*(((j:ℝ)+2)^4*524272^j) := by
  rw [pow_succ 524272,pow_add 524272]
  ring_nf
  gcongr <;> norm_num

theorem burlap_sparse :
    ∃ B : ℝ, 0 < B ∧ ∀ (C : ℝ), 1/2 ≤ C → ∀ P, BurlapAllows P →
    ∀ k : ℕ, ((burlapShell C P k).card:ℝ)*2^(k/20) ≤ B*2^k := by
  obtain ⟨B,h,w⟩ := burlap_absorb
  refine ⟨10^23*B,by positivity,?_⟩
  intro C c P v k
  let j := k/20
  have l : 20*j ≤ k := by unfold j;omega
  have u : k < 20*(j+1) := by unfold j;omega
  have g := ((burlap_count c v l u).trans (burlap_poly j)).trans
    (mul_le_mul_of_nonneg_left (w j) (by positivity))
  refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (2:ℝ)^(k/20))).trans ?_
  rw [← mul_assoc,mul_assoc (10^23*B),← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by unfold j; omega))
    (by positivity)

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

lemma burlap_square (n : ℕ) : ((n:ℝ)+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases n with _|n
    · norm_num
    rcases n with _|n
    · norm_num
    rw [pow_succ 2,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 2))
    push_cast
    nlinarith only [sq_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n]

lemma burlap_price (p : (A.card:ℝ)*2^(k/20) ≤ B*2^k) (r : 175*n ≤ k) :
    visitPrice k n A ≤ (371712*4*B+1)*2^k := by
  have t : (A.card:ℝ)*2^(8*n) ≤ B*2^k :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) (by positivity)) p
  unfold visitPrice
  calc
    _ ≤ 371712*(4*2^n)*(A.card:ℝ)*2^(7*n)+2^k := by gcongr; exact burlap_square n
    _ = 371712*4*((A.card:ℝ)*2^(8*n))+2^k := by
      rw [show 8*n=n+7*n by omega,pow_add]
      ring
    _ ≤ 371712*4*(B*2^k)+2^k := by gcongr
    _ = _ := by ring

lemma burlap_geometric (k : ℕ) :
    1 ≤ 32*(99/100:ℝ)^k*2^(5*(k/175)) := by
  let n := k/175
  have v : (1:ℝ)/2^5 ≤ (99/100)^175 := by norm_num
  have r : ((1:ℝ)/2^5)^(n+1) ≤ (99/100)^k := by
    refine (pow_le_pow_left₀ (by norm_num) v (n+1)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold n;omega)
  rw [div_pow,one_pow,← pow_mul,Nat.mul_add,Nat.mul_one,pow_add,
    div_le_iff₀ (by positivity)] at r
  change _ ≤ _ * (2:ℝ)^(5*n)
  linarith only [r]

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

lemma burlap_population (P : ℕ → Prop) (N : ℕ) :
    ((population P N).card:ℝ) ≤ N := by
  have v := card_le_card (show population P N ⊆ Icc 1 N from filter_subset ..)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at v
  exact_mod_cast v

theorem burlap_visit :
    ∃ B : ℝ, 0 < B ∧ ∀ (C : ℝ), 1/2 ≤ C → ∀ P, BurlapAllows P →
    ∀ k N : ℕ, ((population (BeforeFloor k (burlapShell C P k)) N).card:ℝ) ≤
      B*N*(99/100)^k := by
  obtain ⟨B,h,w⟩ := burlap_sparse
  obtain ⟨X,p,u⟩ := arbitrary_visit
  let L := X*(371712*4*B+1)
  have f : 0 < L := by unfold L; positivity
  refine ⟨32*(L+1),by positivity,?_⟩
  intro C c P v k N
  let A := burlapShell C P k
  let n := k/175
  have s : 175*n ≤ k := by unfold n;omega
  have y : ((population (BeforeFloor k A) N).card:ℝ)*2^(5*n) ≤ (L+1)*N := by
    rcases Nat.eq_zero_or_pos n with l|l
    · rw [l,mul_zero,pow_zero,mul_one]
      exact (burlap_population _ N).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have z := (u k n N l s A).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (burlap_price (w C c P v k) s) p.le) (Nat.cast_nonneg N))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^k)
    apply z.trans
    calc
      _ = L*N*2^k := by unfold L;ring
      _ ≤ _ := by gcongr;linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(5*n))
  refine y.trans ((le_mul_of_one_le_right (by positivity) (burlap_geometric k)).trans ?_)
  unfold n
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

def BurlapHigh (g : BurlapControl C m) (P : ℕ → Prop) (q x : ℕ) :=
  2^q ≤ burlapSite g P x

lemma burlap_cover (g : BurlapControl C m) (P : ℕ → Prop) (q N : ℕ) :
    population (BurlapHigh g P q) N ⊆
      (Ico q (q+N+1)).biUnion fun k => population (BeforeFloor k (burlapShell C P k)) N := by
  intro x a
  obtain ⟨b,v⟩ := mem_filter.mp a
  let y := burlapSite g P x
  let k := Nat.log 2 y
  have p := burlap_positive g P (mem_Icc.mp b).1
  have l : 2^k ≤ y := Nat.pow_log_le_self _ p.ne'
  have r : y < 2*2^k := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have f := burlap_record g P x
  have u : q ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) p.ne').mpr v
  have t : k ≤ N := (Nat.log_le_self _ y).trans (f.start.trans (mem_Icc.mp b).2)
  refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨u,by omega⟩,mem_filter.mpr ⟨b,?_⟩⟩
  refine ⟨burlapDate g P x,?_,mem_filter.mpr ⟨mem_Ico.mpr ⟨l,r⟩,burlap_hit g P x⟩⟩
  intro i e
  rcases e.eq_or_lt with rfl|e
  · exact l
  exact l.trans (f.2 _ e).le

theorem burlap_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ {C : ℝ}, 1/2 ≤ C → ∀ {m} (g : BurlapControl C m)
    {P}, BurlapAllows P → ∀ q N : ℕ,
    ((population (BurlapHigh g P q) N).card:ℝ) ≤ B*N*(99/100)^q := by
  obtain ⟨B,h,w⟩ := burlap_visit
  refine ⟨100*B,by positivity,?_⟩
  intro C c m g P v q N
  have l : q ≤ q+N+1 := by omega
  have u := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (burlap_cover g P q N)).trans card_biUnion_le)
  rw [Nat.cast_sum] at u
  refine u.trans ((sum_le_sum (g:=fun k => 100*B*N*((99/100:ℝ)^k-(99/100)^(k+1))) ?_).trans ?_)
  · intro k _
    refine (w C c P v k N).trans_eq ?_
    rw [pow_succ]
    ring
  rw [← mul_sum,sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ l,neg_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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


def BurlapEvent (g : BurlapControl C m) (P Q : ℕ → Prop) (x : ℕ) :=
  Q (burlapSite g P x)

def BurlapProxy (g : BurlapControl C m) (P Q : ℕ → Prop) (q x : ℕ) :=
  BurlapEvent g P Q (entry (2^q-1) x)

lemma burlap_rule (g : BurlapControl C m) (P Q : ℕ → Prop) (q : ℕ) :
    AboveRule (2^q) (BurlapProxy g P Q q) := by
  intro x v
  have p : 0 < (2:ℕ)^q := by positivity
  change BurlapProxy g P Q q (T x) ↔ _
  unfold BurlapProxy
  rw [entry_above (show 2^q-1 < x by omega)]

lemma burlap_match (g : BurlapControl C m) (P Q : ℕ → Prop)
    (e : ¬ BurlapHigh g P q x) :
    BurlapProxy g P Q q x ↔ BurlapEvent g P Q x := by
  unfold BurlapProxy BurlapEvent
  unfold BurlapHigh at e
  rw [burlap_restart g (show burlapSite g P x ≤ 2^q-1 by omega)]

lemma burlap_err {Q S : ℕ → Prop} (d : ∀ x, ¬ S x → (P x → Q x)) (N : ℕ) :
    ((population P N).card:ℝ) ≤ (population Q N).card + ((population S N).card:ℝ) := by
  have u : population P N ⊆ population Q N ∪ population S N := by
    intro x h
    obtain ⟨l,r⟩ := mem_filter.mp h
    by_cases e : S x
    · exact mem_union_right _ (mem_filter.mpr ⟨l,e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨l,d x e r⟩)
  exact_mod_cast (card_le_card u).trans (card_union_le _ _)

lemma burlap_distance (g : BurlapControl C m) (P Q : ℕ → Prop) (q : ℕ) (p : 0 < N)
    (h : ((population (BurlapHigh g P q) N).card:ℝ) ≤ B*N*(99/100)^q) :
    |positiveStartsFraction (BurlapEvent g P Q) N -
     positiveStartsFraction (BurlapProxy g P Q q) N| ≤ B*(99/100)^q := by
  have v := burlap_err (fun x e => (burlap_match (q:=q) (x:=x) g P Q e).mp) N
  have u := burlap_err (fun x e => (burlap_match (q:=q) (x:=x) g P Q e).mpr) N
  rw [← population_rate,← population_rate,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [v,u,h]

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

/-- First retained records have a limiting law on every set of sites.
The exponential tail is uniform even in the choice of allowed drops. -/
theorem burlap_limit (g : BurlapControl C m) (c : 1/2 ≤ C) (v : BurlapAllows P)
    (Q : ℕ → Prop) :
    ∃ ρ : ℝ, Tendsto (positiveStartsFraction (BurlapEvent g P Q)) atTop (𝓝 ρ) := by
  obtain ⟨B,h,w⟩ := burlap_tail
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε p => ?_
  have t : Tendsto (fun q : ℕ => B*(99/100:ℝ)^q) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100)
        (by norm_num)).const_mul B
  obtain ⟨q,a⟩ := (t.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))).exists
  obtain ⟨ρ,l⟩ := AboveRule.limit (burlap_rule g P Q q)
  obtain ⟨N,d⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and (Metric.tendsto_nhds.mp l (ε/4) (by positivity)))
  have f : ∀ i ≥ N, |positiveStartsFraction (BurlapEvent g P Q) i-ρ| < ε/2 := by
    intro i r
    obtain ⟨u,b⟩ := d i r
    rw [Real.dist_eq] at b
    have e := burlap_distance g P Q q u (w c g v q i)
    change B*(99/100:ℝ)^q < ε/4 at a
    rw [abs_lt] at b ⊢
    rw [abs_le] at e
    constructor <;> linarith
  refine ⟨N,fun n r => ?_⟩
  have i := abs_lt.mp (f n r)
  have j := abs_lt.mp (f N le_rfl)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

noncomputable def burlapCut (C : ℝ) (P Q : ℕ → Prop) (q : ℕ) :=
  (Ico 1 (2^q)).filter fun y => BurlapSlow C P y ∧ Q y

noncomputable def burlapBill (C : ℝ) (m : ℕ) (P Q : ℕ → Prop) (q : ℕ) :=
  6*((m:ℝ)*(4*(q:ℝ)+1)^2+1)^2*targetFee (burlapCut C P Q q)

lemma burlap_bill_nonneg (C : ℝ) (m : ℕ) (P Q : ℕ → Prop) (q : ℕ) :
    0 ≤ burlapBill C m P Q q := by
  unfold burlapBill targetFee
  positivity

lemma burlap_in_cut (g : BurlapControl C m) (P Q : ℕ → Prop)
    (l : 0 < x) (v : BurlapEvent g P Q x) (e : ¬ BurlapHigh g P q x) :
    burlapSite g P x ∈ burlapCut C P Q q :=
  mem_filter.mpr ⟨mem_Ico.mpr ⟨burlap_positive g P l,lt_of_not_ge e⟩,burlap_hit g P x,v⟩

lemma burlap_bill (g : BurlapControl C m) (P Q : ℕ → Prop) (l : N ≤ 16^q) :
    (((Ico N (2*N)).filter fun x => burlapSite g P x ∈ burlapCut C P Q q).card:ℝ) ≤
      burlapBill C m P Q q*N := by
  have t : 2*N ≤ 2^(4*q+1) := by
    rw [pow_succ,pow_mul,show (2:ℕ)^4=16 by decide,mul_comm (2:ℕ)]
    exact Nat.mul_le_mul_right _ l
  have w := burlap_charge (A:=burlapCut C P Q q) g P t (fun _ a =>
    (mem_Ico.mp (mem_filter.mp a).1).1)
  unfold burlapBill
  push_cast at w
  exact w.trans_eq (by ring)

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

lemma burlap_octave (g : BurlapControl C m) (P Q : ℕ → Prop) (q : ℕ)
    (u : 0 < N) (t : N ≤ 16^q)
    (h : ((population (BurlapHigh g P q) (2*N)).card:ℝ) ≤ B*(2*N)*(99/100)^q) :
    (∑ x ∈ Ico N (2*N), flag (BurlapProxy g P Q q x))/(N:ℝ) ≤
      burlapBill C m P Q q+2*B*(99/100)^q := by
  let A := burlapCut C P Q q
  have v : ((Ico N (2*N)).filter (BurlapProxy g P Q q)) ⊆
      ((Ico N (2*N)).filter fun x => burlapSite g P x ∈ A) ∪
        population (BurlapHigh g P q) (2*N) := by
    intro x e
    obtain ⟨l,m⟩ := mem_filter.mp e
    obtain ⟨a,b⟩ := mem_Ico.mp l
    by_cases y : BurlapHigh g P q x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨u.trans_le a,b.le⟩,y⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨l,burlap_in_cut g P Q (u.trans_le a) ((burlap_match g P Q y).mp m) y⟩)
  have f := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card v).trans (card_union_le _ _))
  rw [Nat.cast_add] at f
  simp only [flag,sum_boole]
  rw [div_le_iff₀ (by positivity)]
  exact (f.trans (add_le_add (burlap_bill g P Q t) h)).trans_eq (by ring)

lemma burlap_proxy_upper (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ {C : ℝ}, 1/2 ≤ C → ∀ {m}
    (g : BurlapControl C m) {P}, BurlapAllows P → ∀ Q : ℕ → Prop, ∀ ρ : ℝ,
    Tendsto (positiveStartsFraction (BurlapProxy g P Q q)) atTop (𝓝 ρ) →
    2*scale*ρ ≤ burlapBill C m P Q q+B/(q:ℝ)^a := by
  obtain ⟨D,X,_,p,w⟩ := headland_octave u
  obtain ⟨B,h,b⟩ := burlap_tail
  obtain ⟨L,l,r⟩ := headland_exp a (z:=99/100) (by norm_num) (by norm_num)
  refine ⟨X+2*B*L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_gt_atTop 0] with q d t
  intro C c m g P v Q ρ f
  let S := BurlapProxy g P Q q
  have j : 2^q*2^q ≤ (16:ℕ)^q := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have s : 0 ≤ ρ := ge_of_tendsto' f fun n => by rw [← population_rate]; positivity
  have e := burlap_rule g P Q q
  have i := (w q _ _ d le_rfl j (fun x => flag (S x))
    (fun x => (flag_bounds _).1) (fun x => by
      rw [abs_of_nonneg (flag_bounds _).1];exact (flag_bounds _).2)
    (skerry_stable (P:=S) e) ρ s (skerry_mean (P:=S) f)).1
  have z := b c g v q (2*16^q)
  rw [Nat.cast_mul,Nat.cast_ofNat] at z
  have k := i.trans (burlap_octave g P Q q (by positivity) le_rfl z)
  have y := mul_le_mul_of_nonneg_left (r q t) (by positivity : 0 ≤ 2*B)
  rw [← mul_div_assoc] at y
  rw [add_div]
  linarith only [k,y]

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

/-- The coefficient of the truncated reciprocal sum is explicit.
The uniform error estimate has a constant depending on a alone. -/
theorem burlap_density (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ {C : ℝ}, 1/2 ≤ C → ∀ {m}
    (g : BurlapControl C m) {P}, BurlapAllows P → ∀ Q : ℕ → Prop, ∀ ρ : ℝ,
    Tendsto (positiveStartsFraction (BurlapEvent g P Q)) atTop (𝓝 ρ) →
    2*scale*ρ ≤ burlapBill C m P Q q+B/(q:ℝ)^a := by
  obtain ⟨X,p,w⟩ := burlap_proxy_upper a u
  obtain ⟨B,h,b⟩ := burlap_tail
  obtain ⟨L,l,r⟩ := headland_exp a (z:=99/100) (by norm_num) (by norm_num)
  have s := scale_pos
  refine ⟨X+2*scale*B*L,by positivity,?_⟩
  filter_upwards [w,eventually_gt_atTop 0] with q d t
  intro C c m g P v Q ρ f
  obtain ⟨θ,e⟩ := AboveRule.limit (burlap_rule g P Q q)
  have i := d c g v Q θ e
  have j : |ρ-θ| ≤ B*(99/100)^q := by
    refine le_of_tendsto (f.sub e).abs ?_
    filter_upwards [eventually_gt_atTop 0] with N n
    exact burlap_distance g P Q q n (b c g v q N)
  have z := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (j.trans (mul_le_mul_of_nonneg_left (r q t) h.le)))
    (by positivity : 0 ≤ 2*scale)
  rw [← mul_assoc,← mul_div_assoc] at z
  rw [add_div]
  linarith only [i,z]

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

lemma burlap_prefix (g : BurlapControl C m) (P Q : ℕ → Prop) (q : ℕ)
    (l : N < 2^q) :
    ((population (BurlapEvent g P Q) N).card:ℝ) ≤ 2*burlapBill C m P Q q*N := by
  have b := burlap_bill_nonneg C m P Q q
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with u|u
    · simp [u,population]
    let r := N/2+1
    have e : N/2 < N := by omega
    have v : population (BurlapEvent g P Q) N ⊆
        population (BurlapEvent g P Q) (N/2) ∪
        ((Ico r (2*r)).filter fun x => burlapSite g P x ∈ burlapCut C P Q q) := by
      intro x a
      obtain ⟨f,w⟩ := mem_filter.mp a
      obtain ⟨s,t⟩ := mem_Icc.mp f
      rcases le_or_gt x (N/2) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨s,h⟩,w⟩)
      have j : ¬ BurlapHigh g P q x :=
        ((burlap_record g P x).start.trans_lt (t.trans_lt l)).not_ge
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,by unfold r;omega⟩,
        burlap_in_cut g P Q s w j⟩)
    have z := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card v).trans (card_union_le _ _))
    rw [Nat.cast_add] at z
    have a : r ≤ 16^q := (show r ≤ 2^q by unfold r;omega).trans
      (Nat.pow_le_pow_left (by decide) _)
    refine (z.trans (add_le_add (ih _ e (e.trans l)) (burlap_bill g P Q a))).trans ?_
    have d : 2*((N/2:ℕ):ℝ)+r ≤ 2*N := by
      exact_mod_cast (show 2*(N/2)+r ≤ 2*N by unfold r;omega)
    linarith only [mul_le_mul_of_nonneg_left d b]

lemma burlap_lower (g : BurlapControl C m) (P Q : ℕ → Prop) (q : ℕ) :
    2*((lowerMarks (2^q) (BurlapProxy g P Q q)).card:ℝ)/(2^q:ℕ) ≤
      4*burlapBill C m P Q q := by
  have t : 0 < (2:ℕ)^q := by positivity
  have v : lowerMarks (2^q) (BurlapProxy g P Q q) ⊆
      population (BurlapEvent g P Q) (2^q-1) := by
    intro x h
    obtain ⟨l,s,w⟩ := mem_filter.mp h
    have i := mem_range.mp l
    have j : ¬ BurlapHigh g P q x := ((burlap_record g P x).start.trans_lt i).not_ge
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(burlap_match g P Q j).mp w⟩
  have u := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card v)).trans
    (burlap_prefix g P Q q (Nat.sub_lt t (by decide)))
  have d : ((2^q-1:ℕ):ℝ) ≤ (↑(2^q:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have f := mul_le_mul_of_nonneg_left d (burlap_bill_nonneg C m P Q q)
  rw [div_le_iff₀ (by positivity)]
  linarith only [u,f]

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

lemma burlap_trim (g : BurlapControl C m) (P Q : ℕ → Prop) (q N : ℕ) :
    ((population (BurlapEvent g P Q) N).card:ℝ) ≤
      ((population (AbovePart (2^q) (BurlapProxy g P Q q)) N).card:ℝ) +
      ((population (BurlapHigh g P q) N).card:ℝ) + 2*burlapBill C m P Q q*N := by
  let R := min (2^q-1) N
  have t : 0 < (2:ℕ)^q := by positivity
  have u : population (BurlapEvent g P Q) N ⊆
      population (AbovePart (2^q) (BurlapProxy g P Q q)) N ∪
      population (BurlapHigh g P q) N ∪ population (BurlapEvent g P Q) R := by
    intro x h
    obtain ⟨l,w⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_Icc.mp l
    rcases lt_or_ge x (2^q) with v|v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨a,le_min (by omega) b⟩,w⟩)
    by_cases z : BurlapHigh g P q x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨l,z⟩))
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨l,v,(burlap_match g P Q z).mpr w⟩))
  have a := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card u).trans
    ((card_union_le ..).trans (add_le_add (card_union_le ..) le_rfl)))
  rw [Nat.cast_add,Nat.cast_add] at a
  refine a.trans (add_le_add le_rfl ((burlap_prefix g P Q q
    (show R < 2^q from (min_le_left _ _).trans_lt (Nat.sub_lt t (by decide)))).trans ?_))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _))
    (mul_nonneg (by norm_num) (burlap_bill_nonneg ..))

lemma burlap_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ {C : ℝ}, 1/2 ≤ C → ∀ {m}
    (g : BurlapControl C m) {P}, BurlapAllows P → ∀ (Q : ℕ → Prop) (q N : ℕ) (ρ : ℝ),
    Tendsto (positiveStartsFraction (BurlapProxy g P Q q)) atTop (𝓝 ρ) →
    ((population (BurlapEvent g P Q) N).card:ℝ) ≤
      (B*(ρ+(99/100)^q)+6*burlapBill C m P Q q)*N := by
  obtain ⟨X,p,w⟩ := maximal_above
  obtain ⟨B,h,b⟩ := burlap_tail
  refine ⟨X+B,by positivity,?_⟩
  intro C c m g P v Q q N ρ f
  have s : 0 ≤ ρ := ge_of_tendsto' f fun n => by rw [← population_rate]; positivity
  have r := (w (2^q) (by positivity) _ (burlap_rule g P Q q) ρ f N).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (burlap_lower g P Q q)) (Nat.cast_nonneg N))
  refine ((burlap_trim g P Q q N).trans
    (add_le_add (add_le_add r (b c g v q N)) le_rfl)).trans ?_
  linarith only [show 0 ≤ (B*ρ+X*(99/100)^q)*N by positivity]

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

/-- Uniform in the rule, the set of interest, and every initial sample.
The price uses only the reciprocal weights of retained sites below 2^q. -/
theorem burlap_upper (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ {C : ℝ}, 1/2 ≤ C → ∀ {m}
    (g : BurlapControl C m) {P}, BurlapAllows P → ∀ (Q : ℕ → Prop) (N : ℕ),
    ((population (BurlapEvent g P Q) N).card:ℝ) ≤
      B*(burlapBill C m P Q q+1/(q:ℝ)^a)*N := by
  obtain ⟨X,p,w⟩ := burlap_proxy_upper a u
  obtain ⟨B,h,b⟩ := burlap_uniform
  obtain ⟨L,l,r⟩ := headland_exp a (z:=99/100) (by norm_num) (by norm_num)
  have s := scale_pos
  refine ⟨B*((1+X)/(2*scale)+L)+6,by positivity,?_⟩
  filter_upwards [w,eventually_gt_atTop 0] with q d t
  intro C c m g P v Q N
  obtain ⟨ρ,f⟩ := AboveRule.limit (burlap_rule g P Q q)
  let Y := burlapBill C m P Q q
  have y : 0 ≤ Y := burlap_bill_nonneg ..
  have z : ρ ≤ (1+X)/(2*scale)*(Y+1/(q:ℝ)^a) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    refine (d c g v Q ρ f).trans ?_
    change Y+_ ≤ _
    rw [div_eq_mul_inv,one_div]
    linarith only [mul_nonneg p.le y,show 0 ≤ ((q:ℝ)^a)⁻¹ by positivity]
  have i : (99/100:ℝ)^q ≤ L*(Y+1/(q:ℝ)^a) := by
    refine (r q t).trans ?_
    rw [div_eq_mul_inv,one_div]
    linarith only [mul_nonneg l.le y]
  refine (b c g v Q q N ρ f).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
  rw [add_mul,mul_assoc,add_mul _ L]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add z i) h.le)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

lemma burlap_multiple (l : 3 ∣ T^[t] x) : x = 2^t*T^[t] x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at l ⊢
    have d : 3 ∣ T x := (ih l).symm ▸ dvd_mul_of_dvd_right l _
    have a : x = 2*T x := by
      rcases Nat.even_or_odd x with ⟨y,e⟩|o
      · rw [e,← two_mul,T_even]
      have := T_odd o
      omega
    rw [pow_succ',mul_assoc,← ih l]
    exact a

lemma burlap_bad_trit (l : 3 ∣ T^[t] x) (h : T^[t] x < 2^q) :
    x ≤ 2^q*2^q ∨ 2^q ∣ x := by
  rw [burlap_multiple l]
  rcases le_total t q with v|v
  · exact Or.inl (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) v) h.le)
  exact Or.inr (dvd_mul_of_dvd_left (pow_dvd_pow _ v) _)

def BurlapMod (H M x : ℕ) := x ≤ M ∨ H ∣ x

lemma burlap_mod_count (u : 0 < H) (M N : ℕ) :
    ((population (BurlapMod H M) N).card:ℝ) ≤ M+(N:ℝ)/H := by
  have v : population (BurlapMod H M) N ⊆
      Icc 1 M ∪ (Icc 1 (N/H)).image (H*·) := by
    intro x g
    obtain ⟨r,l|h⟩ := mem_filter.mp g
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp r).1,l⟩)
    obtain ⟨a,b⟩ := mem_Icc.mp r
    obtain ⟨y,rfl⟩ := h
    exact mem_union_right _ (mem_image.mpr
      ⟨y,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left a,(Nat.le_div_iff_mul_le u).mpr
        (by rwa [Nat.mul_comm])⟩,rfl⟩)
  have f := (card_le_card v).trans ((card_union_le ..).trans (add_le_add le_rfl card_image_le))
  rw [Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel] at f
  refine (Nat.cast_le (α:=ℝ) |>.mpr f).trans ?_
  rw [Nat.cast_add]
  exact add_le_add le_rfl (by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast Nat.mul_div_le N H)

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

def BurlapDiv (g : BurlapControl C m) (P : ℕ → Prop) (x : ℕ) :=
  3 ∣ burlapSite g P x

lemma burlap_div_small (g : BurlapControl C m) (P : ℕ → Prop) (q : ℕ) (u : 0 < N)
    (h : ((population (BurlapHigh g P q) N).card:ℝ) ≤ B*N*(99/100)^q) :
    positiveStartsFraction (BurlapDiv g P) N ≤
      ((2^q*2^q:ℕ):ℝ)/N+1/(2:ℝ)^q + B*(99/100)^q := by
  let H := 2^q
  have v := burlap_err (P:=BurlapDiv g P) (Q:=BurlapMod H (H*H))
    (S:=BurlapHigh g P q) (fun x e a =>
      burlap_bad_trit (t:=burlapDate g P x) a (lt_of_not_ge e)) N
  have r := v.trans (add_le_add (burlap_mod_count (by unfold H;positivity) _ N) h)
  rw [← population_rate,div_le_iff₀ (by positivity)]
  refine r.trans_eq ?_
  unfold H
  push_cast
  field_simp

theorem burlap_units (g : BurlapControl C m) (c : 1/2 ≤ C) (v : BurlapAllows P) :
    Tendsto (positiveStartsFraction (BurlapDiv g P)) atTop (𝓝 0) := by
  obtain ⟨B,h,b⟩ := burlap_tail
  obtain ⟨ρ,l⟩ := burlap_limit g c v (fun y => 3 ∣ y)
  change Tendsto (positiveStartsFraction (BurlapDiv g P)) atTop (𝓝 ρ) at l
  have r : ρ ≤ 0 := by
    have e : Tendsto (fun q : ℕ => 1/(2:ℝ)^q+B*(99/100)^q) atTop (𝓝 0) := by
      have z := tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
      simpa only [mul_zero,add_zero] using z.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100)
          (by norm_num)).const_mul B)
    refine ge_of_tendsto' e fun q => ?_
    have t : Tendsto (fun N : ℕ => ((2^q*2^q:ℕ):ℝ)/N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine le_of_tendsto_of_tendsto l
      (show Tendsto (fun N : ℕ => ((2^q*2^q:ℕ):ℝ)/N+1/(2:ℝ)^q + B*(99/100)^q)
        atTop (𝓝 (1/(2:ℝ)^q+B*(99/100)^q)) from
        by simpa only [zero_add] using (t.add_const (1/(2:ℝ)^q)).add_const (B*(99/100)^q)) ?_
    filter_upwards [eventually_gt_atTop 0] with N u
    exact burlap_div_small g P q u (b c g v q N)
  have f : 0 ≤ ρ := ge_of_tendsto' l fun n => by rw [← population_rate]; positivity
  rwa [le_antisymm r f] at l

end CollatzConjecture.Ceiling.RetainedRecordBounds

namespace CollatzConjecture.Ceiling.RetainedRecordBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
open MovingLanding (entry entry_at entry_above)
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

def BurlapMissing (x : ℕ) := ¬ 3 ∣ x ∧ ¬ ReachesOne x

theorem burlap_missing_limit (g : BurlapControl C m) (c : 1/2 ≤ C) (v : BurlapAllows P)
    (l : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto (positiveStartsFraction (BurlapEvent g P BurlapMissing)) atTop (𝓝 (1-ρ)) := by
  have t : Tendsto badStartFraction atTop (𝓝 (1-ρ)) := by
    refine (l.const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n a
    exact sub_eq_of_eq_add (by rw [add_comm,basinOneFraction_add_badStartFraction a])
  have s := t.sub (burlap_units g c v)
  rw [sub_zero] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le s t ?_ ?_
  · intro N
    have e : ∀ x, ¬ BurlapDiv g P x → ¬ ReachesOne x → BurlapEvent g P BurlapMissing x := by
      intro x a b
      exact ⟨a,fun z => b ((shortcut_one x (burlapDate g P x)).mpr z)⟩
    change badStartFraction N - _ ≤ _
    rw [sub_le_iff_le_add,badStartFraction,← population_rate,← population_rate,← population_rate,
      ← add_div]
    exact div_le_div_of_nonneg_right (burlap_err e N) (by positivity)
  intro N
  rw [badStartFraction,← population_rate,← population_rate]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x a
  obtain ⟨u,b⟩ := mem_filter.mp a
  have e : ¬ ReachesOne x := fun z => b.2 ((shortcut_one x (burlapDate g P x)).mp z)
  have add (R : ℕ → Prop) (i : R x) : x ∈ population R N := mem_filter.mpr ⟨u,i⟩
  exact add _ e

/-- Only the retained sites prime to three that miss one enter the main term.
The theorem supplies neither a numerical onset nor a vanishing assertion. -/
theorem burlap_missing (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ {C : ℝ}, 1/2 ≤ C → ∀ {m}
    (_g : BurlapControl C m) {P}, BurlapAllows P → ∀ ρ : ℝ,
    Tendsto basinOneFraction atTop (𝓝 ρ) →
    2*scale*(1-ρ) ≤ burlapBill C m P BurlapMissing q+B/(q:ℝ)^a := by
  obtain ⟨B,h,w⟩ := burlap_density a u
  refine ⟨B,h,?_⟩
  filter_upwards [w] with q d
  intro C c m g P v ρ f
  exact d c g v _ _ (burlap_missing_limit g c v f)

end CollatzConjecture.Ceiling.RetainedRecordBounds
