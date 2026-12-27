import Collatz.Community.Ledger.SharedArrowSurplus
import Collatz.Community.Ledger.SharedArrowEnergy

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
# Price the joint collision square by one signed trit profile

The discrete difference of the quadratic tangent on its own octave
is positive. Divide the trit excess by that exact difference before
taking the maximum. Use the actual upper data D(x)/(x^2-1) on the
strip K <= x < floor(3*K/2). No other boundary data is needed.

* talc_mass and talc_refine give a finite upper bound for ordinary
  prefix mass, sharpening the uniform comparison of SharedArrowSurplus.
* talcWeight counts the shell partners that meet a given unmarked
  starting point in the recorded table. It grows weakly along each
  required shortcut. Sum the signed trit contributions of all groups
  before taking positive parts.
* talc_energy bounds the lower-shell square of the high-stop and
  off-cycle entrance columns, with a credit for the prefix below
  the shell. talc_both transfers this bound to the original interval.

The measured upper strip and the signed terms still need estimates
on growing scales. Uses the ordinary trit comparison of PeakContrast,
Kudeba's approach and the community pooled-arrow and common-set work.
-/

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

def talcEdge (K : ℕ) := 3*K/2

noncomputable def talcQuad (x : ℕ) := (x:ℝ)^2-1

lemma talc_quad (a : 2 ≤ x) : 0 < talcQuad x := by
  unfold talcQuad
  have b : (2:ℝ) ≤ x := by exact_mod_cast a
  nlinarith only [b]

lemma talc_diff (x : ℕ) : 0 ≤ micaDiff talcQuad x := by
  obtain ⟨e,a,b⟩ := mica_nat x
  have z : ((x:ℝ)-2*↑(x/2:ℕ))^2 ≤ 1 :=
    (pow_le_pow_left₀ e a 2).trans_eq (one_pow _)
  unfold micaDiff talcQuad
  rw [b]
  linarith only [z]

lemma talc_compare (k : 2 ≤ K) (base : f 1 ≤ D₃ 1)
    (wall : ∀ x ∈ Ico K (talcEdge K), f x ≤ D₃ x)
    (step : ∀ x ∈ Ico 2 K, micaDiff f x ≤ micaDiff D₃ x)
    (j : 0 < y) (l : y < talcEdge K) : f y ≤ D₃ y := by
  let g := fun (F : ℕ → ℝ) (x : ℕ) => if x < talcEdge K then F x else 0
  have t : 1 < talcEdge K := by unfold talcEdge;omega
  have b : g f 1 ≤ g D₃ 1 := by simpa only [g,ite_eq_left t] using base
  have w (x : ℕ) (u : K ≤ x) : g f x ≤ g D₃ x := by
    by_cases h : x < talcEdge K
    · simpa only [g,ite_eq_left h] using wall x (mem_Ico.mpr ⟨u,h⟩)
    simp only [g,ite_eq_right h,le_refl]
  have s (x : ℕ) (v : x ∈ Ico 2 K) : micaDiff (g f) x ≤ micaDiff (g D₃) x := by
    have d := (mem_Ico.mp v).2
    have h : x < talcEdge K := by unfold talcEdge;omega
    have a : x/2 < talcEdge K := by omega
    have q : (3*x+1)/2 < talcEdge K := by unfold talcEdge;omega
    simpa only [micaDiff,g,ite_eq_left h,ite_eq_left a,ite_eq_left q] using step x v
  simpa only [g,ite_eq_left l] using mica_compare b w s j

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

noncomputable def talcMax (S : Finset ℕ) (f : ℕ → ℝ) :=
  (insert 0 (S.image f)).max' ⟨0,mem_insert_self ..⟩

lemma talc_zero (S : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ talcMax S f :=
  le_max' _ _ (mem_insert_self ..)

lemma talc_le (f : ℕ → ℝ) (u : x ∈ S) : f x ≤ talcMax S f :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem f u))

lemma talc_cap (c : 0 ≤ C) (a : ∀ x ∈ S, f x ≤ C) : talcMax S f ≤ C := by
  have t : talcMax S f ∈ insert 0 (S.image f) := max'_mem ..
  rcases mem_insert.mp t with p|p
  · exact p.le.trans c
  obtain ⟨x,h,q⟩ := mem_image.mp p
  exact q.ge.trans (a x h)

noncomputable def talcTop (K : ℕ) (f : ℕ → ℝ) :=
  talcMax (Ico K (talcEdge K)) fun x => f x/talcQuad x

noncomputable def talcFee (K : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  talcMax (micaBand K i) fun x => w x / micaDiff (micaFund (2^i)) x

lemma talc_at (u : x ∈ Ico 2 K) :
    0 < micaDiff (micaFund (2^x.log2)) x := by
  have a : 0 < x := by have := (mem_Ico.mp u).1;omega
  have b : x ≤ 2*2^x.log2 := by rw [← pow_succ'];exact Nat.lt_log2_self.le
  exact lt_of_lt_of_le (by positivity) (mica_price (by positivity) (Nat.log2_self_le a.ne') b)

lemma talc_cover (w : ℕ → ℝ) (u : x ∈ Ico 2 K) :
    w x ≤ talcFee K w x.log2 * micaDiff (micaFund (2^x.log2)) x :=
  (div_le_iff₀ (talc_at u)).mp (talc_le _ (mem_filter.mpr ⟨u,rfl⟩))

lemma talc_upper (k : 2 ≤ K) (f : ℕ → ℝ) (t : x ∈ Ico K (talcEdge K)) :
    f x ≤ talcTop K f*talcQuad x :=
  (div_le_iff₀ (talc_quad (k.trans (mem_Ico.mp t).1))).mp (talc_le _ t)

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

noncomputable def talcBill (K : ℕ) (f w : ℕ → ℝ) (x : ℕ) :=
  talcTop K f*talcQuad x+
    ∑ i ∈ micaLevels K, talcFee K w i*micaFund (2^i) x

lemma talc_expand (K x : ℕ) (f w : ℕ → ℝ) :
    micaDiff (talcBill K f w) x =
      talcTop K f*micaDiff talcQuad x+
        ∑ i ∈ micaLevels K, talcFee K w i*micaDiff (micaFund (2^i)) x := by
  unfold micaDiff talcBill
  rw [mul_add,mul_add,mul_sum,mul_sum]
  have z : (∑ i ∈ micaLevels K, talcFee K w i*(3*micaFund (2^i) x-
      3*micaFund (2^i) (x/2)-micaFund (2^i) ((3*x+1)/2))) =
      (∑ i ∈ micaLevels K, 3*(talcFee K w i*micaFund (2^i) x)) -
      (∑ i ∈ micaLevels K, 3*(talcFee K w i*micaFund (2^i) (x/2))) -
      (∑ i ∈ micaLevels K, talcFee K w i*micaFund (2^i) ((3*x+1)/2)) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [z]
  ring

lemma talc_step (f w : ℕ → ℝ) (h : x ∈ Ico 2 K) :
    w x ≤ micaDiff (talcBill K f w) x := by
  rw [talc_expand]
  refine le_add_of_nonneg_of_le (mul_nonneg (talc_zero ..) (talc_diff x)) ?_
  refine (talc_cover w h).trans (single_le_sum
    (f:=fun i => talcFee K w i*micaDiff (micaFund (2^i)) x) ?_ (mica_level h))
  exact fun _ _ => mul_nonneg (talc_zero ..) (mica_rise (by positivity) _)

theorem talc_price (k : 2 ≤ K) (a : f 1 = 0)
    (t : ∀ x ∈ Ico 2 K, micaDiff f x ≤ w x)
    (g : 0 < y) (l : y < talcEdge K) : f y ≤ talcBill K f w y := by
  have p (x : ℕ) (s : 0 < x) : talcTop K f*talcQuad x ≤ talcBill K f w x :=
    le_add_of_nonneg_right <| sum_nonneg fun _ _ =>
      mul_nonneg (talc_zero ..) (mica_positive (by positivity) s)
  refine talc_compare k ?_ ?_ (fun _ u => (t _ u).trans (talc_step f w u)) g l
  · rw [a]
    exact le_trans (by simp [talcQuad]) (p 1 (by decide))
  exact fun x u => (talc_upper k f u).trans
    (p x (by have := (mem_Ico.mp u).1;omega))

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

/-- Only the measured strip at the upper end and positive trit excess
relative to the exact local barrier difference are used. -/
noncomputable def talcBound (K : ℕ) (f : ℕ → ℝ) :=
  talcBill K (rawMass f) (fun x => countContrast f ((3*x+1)/2))

theorem talc_mass (k : 2 ≤ K) (a : f 1 = 0) (g : ∀ x, 0 ≤ f x)
    (t : ∀ x ∈ Ico 1 K, f x ≤ f (T x))
    (h : 0 < y) (l : y < talcEdge K) :
    rawMass f y ≤ talcBound K f y :=
  talc_price k (by simp [rawMass,a]) (fun _ u => mica_push g t u) h l

lemma talc_fee (K : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    talcFee K (fun x => countContrast f ((3*x+1)/2)) i ≤ 4*micaWeight K f i := by
  have t := mica_zero K f i
  apply talc_cap (by positivity)
  intro x v
  obtain ⟨g,rfl⟩ := mem_filter.mp v
  refine (div_le_iff₀ (talc_at g)).mpr ((mica_one f g).trans ?_)
  have a : 0 < x := by have := (mem_Ico.mp g).1;omega
  have b : x ≤ 2*2^x.log2 := by rw [← pow_succ'];exact Nat.lt_log2_self.le
  have s := mica_price (by positivity) (Nat.log2_self_le a.ne') b
  linarith only [mul_le_mul_of_nonneg_left s t]

lemma talc_barrier (k : 2 ≤ K) (b : ∀ x, f x ≤ 1) :
    talcTop K (rawMass f) ≤ 2/(K:ℝ) := by
  apply talc_cap (by positivity)
  intro x v
  have t := (mem_Ico.mp v).1
  have e := talc_quad (k.trans t)
  rw [div_le_div_iff₀ e (by positivity : 0 < (K:ℝ))]
  have w := mul_le_mul_of_nonneg_right (mica_unit b x) (Nat.cast_nonneg (α:=ℝ) K)
  have u : (2:ℝ) ≤ x := by exact_mod_cast k.trans t
  have h : (K:ℝ) ≤ x := by exact_mod_cast t
  unfold talcQuad
  nlinarith only [w,u,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) x)]

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

theorem talc_refine (k : 2 ≤ K) (b : ∀ x, f x ≤ 1) (g : 0 < y) :
    talcBound K f y ≤ (y:ℝ)*micaCost K (micaWeight K f) y := by
  unfold talcBound talcBill micaCost
  rw [mul_add,mul_sum]
  apply add_le_add
  · have a : 0 ≤ talcQuad y := by
      have u : (1:ℝ) ≤ y := by exact_mod_cast g
      unfold talcQuad
      nlinarith
    refine (mul_le_mul_of_nonneg_right (talc_barrier k b) a).trans ?_
    have v : talcQuad y ≤ (y:ℝ)^2 := sub_le_self _ (by norm_num)
    refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℝ)/K)).trans_eq ?_
    ring
  refine sum_le_sum fun i _ => ?_
  have t := mica_zero K f i
  have v := mica_cap (by positivity : 0 < 2^i) y
  push_cast at v
  rw [mul_left_comm (y:ℝ)]
  exact mul_le_mul (talc_fee ..) v (mica_positive (by positivity) g) (by positivity)

lemma talc_miss (l : 16 < N) (p : 2*N ≤ 3*2^n)
    (k : 2 ≤ K) (b : 3*K ≤ 2*N) (a : 0 < x) (q : x < talcEdge K) :
    rawMass (micaMiss N n) x ≤ talcBound K (micaMiss N n) x := by
  have u : micaMiss N n 1 = 0 := flag_no (by simp [MicaBad])
  exact talc_mass k u (fun _ => (flag_bounds _).1) (fun _ t => mica_read l p b t) a q

theorem talc_shell (g : 1 ≤ j) (l : 16 < N) (p : 2*N ≤ 3*2^n)
    (k : 2 ≤ K) (b : 3*K ≤ 2*N) (q : cragH j < talcEdge K) :
    (lapisScan N n j:ℝ) ≤ talcBound K (micaMiss N n) (cragH j) :=
  (mica_lower g N n).trans (talc_miss l p k b (crag_pos j) q)

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

/-- One-sided in x. A fixed reference y may come from any sample. -/
def TalcPair (N n x y : ℕ) :=
  MicaBad N n x ∧ ∃ a, RubyWalk (onyxSources N n) x a ∧ RubyWalk (onyxSources N n) y a

lemma talc_move (l : 16 < N) (p : 2*N ≤ 3*2^n) (a : 0 < x)
    (b : x < 2*N) (e : TalcPair N n x y) : TalcPair N n (collatzStep x) y := by
  obtain ⟨d,z,w,r⟩ := e
  have v := mica_move l p a b d
  have u : x ∈ onyxSources N n := by
    obtain ⟨i,t,f,g⟩ := d
    have m : x ≠ 8 := by rintro rfl;exact g (mica_eight ..)
    apply (onyx_sources ..).mpr
    by_cases q : x=3
    · exact q.symm ▸ mica_three l p
    have h : 3 ≤ x := by omega
    exact onyx_halves (by omega) m b (p.trans (Nat.mul_le_mul_right _ h))
  obtain ⟨_|i,g,h⟩ := w
  · change x = z at g
    subst z
    have s : RubyWalk (onyxSources N n) x (collatzStep x) := by
      refine ⟨1,rfl,?_⟩
      intro i e
      rw [show i=0 by omega]
      exact u
    exact ⟨v,_,beryl_refl ..,r.follow s⟩
  exact ⟨v,z,⟨i,g,fun k h₀ => h (k+1) (Nat.succ_lt_succ h₀)⟩,r⟩

lemma talc_shortcut (l : 16 < N) (p : 2*N ≤ 3*2^n) (a : 0 < x)
    (b : 3*x+1 < 2*N) (e : TalcPair N n x y) : TalcPair N n (T x) y := by
  have v := talc_move l p a (by omega) e
  rw [T]
  rw [collatzStep] at v
  split
  · rename_i h
    rwa [ite_eq_left h] at v
  rename_i h
  rw [ite_eq_right h] at v
  have u := talc_move l p (by omega) b v
  rwa [collatzStep,ite_eq_left (show Even (3*x+1) by
    simp only [Nat.even_iff] at h ⊢
    omega)] at u

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

noncomputable def talcWeight (N n : ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∑ y ∈ A, flag (TalcPair N n x y)

lemma talc_clean (N n : ℕ) (A : Finset ℕ) : talcWeight N n A 1 = 0 := by
  exact sum_eq_zero fun _ _ => flag_no (by simp [TalcPair,MicaBad])

lemma talc_nn (N n : ℕ) (A : Finset ℕ) (x : ℕ) : 0 ≤ talcWeight N n A x :=
  sum_nonneg fun _ _ => (flag_bounds _).1

lemma talc_grow (A : Finset ℕ) (l : 16 < N) (p : 2*N ≤ 3*2^n)
    (b : 3*K ≤ 2*N) (t : x ∈ Ico 1 K) :
    talcWeight N n A x ≤ talcWeight N n A (T x) := by
  obtain ⟨s,w⟩ := mem_Ico.mp t
  refine sum_le_sum fun y _ => ?_
  by_cases u : TalcPair N n x y
  · rw [flag_yes u,flag_yes (talc_shortcut l p s (by omega) u)]
  rw [flag_no u]
  exact (flag_bounds _).1

lemma talc_sum (A : Finset ℕ) (l : 16 < N) (p : 2*N ≤ 3*2^n)
    (k : 2 ≤ K) (b : 3*K ≤ 2*N) (a : 0 < x) (q : x < talcEdge K) :
    rawMass (talcWeight N n A) x ≤ talcBound K (talcWeight N n A) x :=
  talc_mass k (talc_clean ..) (talc_nn N n A) (fun _ t => talc_grow A l p b t) a q

lemma talc_visit (l : cragH j < 2*N) (u : a ∈ garnetBins N n (cragH j))
    (t : FlintGate N n a x) : RubyWalk (onyxSources N n) x a := by
  rcases flint_kind l u t with p|p
  · exact p.2
  exact p.2

lemma talc_flag (l : cragH j < 2*N) (b : 1 ≤ j) (u : a ∈ garnetBins N n (cragH j))
    (r : x ∈ Ico (cragH j/2) (cragH j))
    (s : FlintGate N n a x) (t : FlintGate N n a y) : TalcPair N n x y := by
  have g : 16 < cragH j :=
    lt_of_lt_of_le (by decide : 16 < 2^5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 20*j))
  have m := (mem_Ico.mp r).1
  refine ⟨⟨by omega,by omega,by omega,?_⟩,a,talc_visit l u s,talc_visit l u t⟩
  intro h
  have e := garnet_stop h
  rw [FlintGate] at s
  split at s
  · have := s.unique e
    omega
  rcases mem_union.mp u with q|q
  · have := (mem_filter.mp q).2.1
    omega
  exact garnet_separate q s e

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma talc_cell (l : cragH j < 2*N) (b : 1 ≤ j) (r : x ∈ Ico (cragH j/2) (cragH j))
    (n y : ℕ) :
    (∑ a ∈ garnetBins N n (cragH j), flag (FlintGate N n a x)*flag (FlintGate N n a y))
      ≤ flag (TalcPair N n x y) := by
  let S := garnetBins N n (cragH j)
  by_cases e : ∃ a ∈ S, FlintGate N n a x ∧ FlintGate N n a y
  · obtain ⟨a,u,s,t⟩ := e
    rw [sum_eq_single_of_mem a u]
    · rw [flag_yes s,flag_yes t,flag_yes (talc_flag l b u r s t),mul_one]
    intro i p q
    have h : ¬FlintGate N n i x := fun v => q ((flint_labels l n).2 i p a u _ v s)
    rw [flag_no h,zero_mul]
  refine le_trans (le_of_eq (sum_eq_zero ?_)) (flag_bounds _).1
  intro i p
  by_cases h : FlintGate N n i x
  · have g : ¬FlintGate N n i y := fun v => e ⟨i,p,h,v⟩
    rw [flag_no g,mul_zero]
  rw [flag_no h,zero_mul]

lemma talc_reorder (A S : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ a ∈ S, (∑ x ∈ A, g a x)^2) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ a ∈ S, g a x * g a y := by
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

def talcShell (j : ℕ) := Ico (cragH j/2) (cragH j)

lemma talc_strip (b : 1 ≤ j) (f : ℕ → ℝ) :
    rawMass f (cragH j-1)-rawMass f (cragH j/2-1) = ∑ x ∈ talcShell j, f x := by
  have t := beryl_eight b
  have e : Icc 1 (cragH j-1) = Icc 1 (cragH j/2-1) ∪ talcShell j := by
    ext x
    simp only [talcShell,mem_union,mem_Icc,mem_Ico]
    omega
  have w : Disjoint (Icc 1 (cragH j/2-1)) (talcShell j) := by
    refine disjoint_left.mpr fun x v u => ?_
    have a := (mem_Icc.mp v).2
    have d := (mem_Ico.mp u).1
    omega
  rw [rawMass,rawMass,e,sum_union w,add_sub_cancel_left]

lemma talc_square (l : cragH j < 2*N) (b : 1 ≤ j) (n : ℕ) :
    (flintRoot (flintShell j) (garnetBins N n (cragH j)) (FlintGate N n))^2 ≤
      (rawMass (talcWeight N n (talcShell j)) (cragH j-1)-
        rawMass (talcWeight N n (talcShell j)) (cragH j/2-1))/(cragH j:ℝ)^2 := by
  let A := talcShell j
  let S := garnetBins N n (cragH j)
  let g := fun a x => flag (FlintGate N n a x)
  have f (a : ℕ) : flintShell j (FlintGate N n a) = (∑ x ∈ A, g a x)/(cragH j:ℝ) := by
    simp only [A,g,talcShell,flintShell,lapisCount,flag,sum_boole]
  have z : 0 ≤ ∑ a ∈ S, (flintShell j (FlintGate N n a))^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [flintRoot, Real.sq_sqrt z]
  simp only [f,div_pow,← sum_div]
  rw [talc_reorder A S g]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [talc_strip b]
  exact sum_le_sum fun _ h => sum_le_sum fun _ _ => talc_cell l b h _ _

noncomputable def talcEnergy (N n K j : ℕ) :=
  (talcBound K (talcWeight N n (talcShell j)) (cragH j-1)-
    rawMass (talcWeight N n (talcShell j)) (cragH j/2-1))/(cragH j:ℝ)^2

theorem talc_energy (g : 1 ≤ j) (l : 16 < N) (p : 2*N ≤ 3*2^n)
    (k : 2 ≤ K) (b : 3*K ≤ 2*N) (q : cragH j ≤ talcEdge K) :
    (flintRoot (flintShell j) (garnetBins N n (cragH j)) (FlintGate N n))^2 ≤
      talcEnergy N n K j := by
  have e := beryl_eight g
  unfold talcEdge at q
  exact (talc_square (by omega) g n).trans (div_le_div_of_nonneg_right
    (sub_le_sub (talc_sum _ l p k b (by omega) (by unfold talcEdge;omega)) le_rfl)
      (by positivity))

end CollatzConjecture.Ceiling.SharedArrowPairSurplus

namespace CollatzConjecture.Ceiling.SharedArrowPairSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowTransfer SharedArrowShell SharedArrowGates SharedArrowEnergy SharedArrowSurplus PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma talc_power (v : 0 ≤ X) (p : ℕ) (u : Y^2 ≤ Z)
    (t : (max (X-B) 0)^(p+1) ≤ C*Y^p) :
    (max (X^2-2*B^2) 0)^(p+1) ≤ 2^(p+1)*C^2*Z^p := by
  let W := max (X-B) 0
  have a : 0 ≤ W := le_max_right ..
  have b : X ≤ W+B := sub_le_iff_le_add.mp (le_max_left ..)
  have g : max (X^2-2*B^2) 0 ≤ 2*W^2 := by
    refine max_le ?_ (by positivity)
    linarith only [pow_le_pow_left₀ v b 2,sq_nonneg (W-B)]
  have l := pow_le_pow_left₀ (le_max_right ..) g (p+1)
  have h := pow_le_pow_left₀ (by change 0 ≤ W^(p+1);positivity) t 2
  rw [mul_pow,← pow_mul W,mul_comm 2 (p+1),pow_mul] at l
  rw [mul_pow,← pow_mul Y,mul_comm p 2,pow_mul] at h
  rw [mul_assoc]
  exact l.trans (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) u p) (sq_nonneg _)))
    (by positivity))

lemma talc_root (N n M : ℕ) :
    (flintRoot (onyxMean N) (garnetBins N n M) (FlintGate N n))^2 = flintPrice N n M :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- A signed, pair-weighted trit estimate for the complete positive
parent test. The square is taken on the original ordinary interval. -/
theorem talc_both (p : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N n K : ℕ,
    cragH j ≤ talcEdge K → 2*N ≤ 3*2^n → 33*j ≤ n → 2 ≤ K → 3*K ≤ 2*N →
      (max (flintPrice N n (cragH j)-B/4^j) 0)^(p+1) ≤ C*(talcEnergy N n K j)^p := by
  obtain ⟨B,C,h,c,w⟩ := flint_both p
  refine ⟨2*B^2,2^(p+1)*C^2,by positivity,by positivity,?_⟩
  filter_upwards [w,eventually_ge_atTop 1] with j f g N n K l v q a b
  have x : 16 < cragH j :=
    lt_of_lt_of_le (by decide : 16 < 2^5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 20*j))
  have u : cragH j ≤ N := by unfold talcEdge at l;omega
  have t := f N n u (v.trans (Nat.mul_le_mul_right _ (by omega))) q
  have z := talc_power (Real.sqrt_nonneg _) p (talc_energy g (x.trans_le u) v a b l) t
  have d : 2*(B/2^j)^2 = 2*B^2/4^j := by
    rw [div_pow,← pow_mul,mul_comm j,pow_mul,← mul_div_assoc]
    norm_num
  rw [← talc_root,← d]
  exact z

end CollatzConjecture.Ceiling.SharedArrowPairSurplus
