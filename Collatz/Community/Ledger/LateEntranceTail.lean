import Collatz.Community.Ledger.LeastFailurePeak
import Collatz.Community.Ledger.ShellAgreementPowers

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
# Linear tail and weak moment after deleting early exits

Finite estimate of n-04df4e874f (1) for the positive ordinary graph.
Use the shell bound of n-578acbd329 and the count through one
ceiling of n-5599df3df7. H is the sample, R the smaller sample
and N the ordinary ceiling kept fixed in both counts.

* chambrayD H N z counts entrances at z into retained cycles
  from outside or first exits at z with more than floor(log_3 N)
  earlier odd departures. An exit never counts its last departure
  toward that cutoff. All interior payments are retained, even 4.
* chambray_late. For any list wholly unpaid through R, the sum
  of the above counts divided by H is O(R^(-1/70)), uniformly
  for 1 <= R <= H <= N. The sample R has no deletion.
* chambray_late_rank. At most j-1 rows can exceed C H/j^(71/70)
  for one constant C, even if a separate set is chosen every time.
* chambray_tail and chambray_rank apply to the larger counts
  obtained by imposing only the shortcut crest check.

A retained entrance may occur before the low visit. For this
reason the proof pairs the in-box low visit from UpperTargetMaximal
with the unrestricted visit to a low nonperiodic point supplied by
ShellAgreementPowers. Silesia's local lemma combines them.

The entropy formula and the two-ceiling criterion in the paper
are separate from the estimate proved in this file. No bound
forcing the largest share to vanish is claimed.
-/

namespace CollatzConjecture.Ceiling.LateEntranceTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers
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

lemma chambray_initial (H : ℕ) (P : ℕ → Prop) :
    ((population P H).card:ℝ) ≤ H := by
  have b : (population P H).card ≤ (Icc 1 H).card := card_le_card (filter_subset ..)
  rw [Nat.card_Icc] at b
  exact_mod_cast (show (population P H).card ≤ H by omega)

/-- A low nonperiodic visit without any ceiling constraint.
The estimate is uniform over all larger samples. -/
theorem chambray_access :
    ∃ B : ℝ, 0 < B ∧ ∀ n H : ℕ, 2^(20*n) ≤ H →
      ((population (fun x => ¬CayenneLow (20*n) x) H).card:ℝ) ≤ (B/2^n)*H := by
  obtain ⟨m,a,B,g⟩ := pimento_twenty
  obtain ⟨D,t,u⟩ := cayenne_access g
  obtain ⟨c,w⟩ := eventually_atTop.1 u
  refine ⟨D+2^c,by positivity,fun n H v => ?_⟩
  rcases le_total c n with b|b
  · have l := w n b H v
    have r : 0 < H := (Nat.two_pow_pos _).trans_le v
    rw [← population_rate,div_le_iff₀ (by positivity)] at l
    exact l.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
      (by positivity))
  have p : (2:ℝ)^n ≤ D+2^c :=
    (pow_le_pow_right₀ (by norm_num) b).trans (le_add_of_nonneg_left t.le)
  exact (chambray_initial H _).trans
    (le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).mpr p))

end CollatzConjecture.Ceiling.LateEntranceTail

namespace CollatzConjecture.Ceiling.LateEntranceTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers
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

/-- Payments at z from the first H starts passing the k-step
ordinary crest check against ceiling N. -/
noncomputable def chambrayBill (H N k z : ℕ) :=
  ∑ x ∈ crestRows H N k, velvetAt N x z

lemma chambray_nonneg (H N k z : ℕ) : 0 ≤ chambrayBill H N k z :=
  sum_nonneg fun _ _ => velvet_nonneg ..

lemma chambray_upper (H N k z : ℕ) : chambrayBill H N k z ≤ ginghamBill H N z := by
  rw [velvet_column]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => velvet_nonneg ..

lemma chambray_inside (e : H ≤ N) (d : z ≤ N) (k : ℕ) :
    chambrayBill H N k z = ginghamBill H N z := by
  rw [velvet_column]
  refine sum_subset (filter_subset ..) fun x p b => le_antisymm ?_ (velvet_nonneg ..)
  apply le_of_not_gt
  intro v
  exact (taffeta_paid_high (k:=k) (fun u => b (mem_filter.mpr ⟨p,u⟩))
    ((mem_Icc.mp p).2.trans e) v).not_ge d

noncomputable def chambrayAvoid (H N k h : ℕ) :=
  (crestRows H N k).filter (fun x => ¬Low N (2^h) x)

variable {h : ℕ}

lemma chambray_row (e : H ≤ N) (a : 2^h ≤ R) (u : 2^j ≤ R)
    (s : S ⊆ ginghamRange N) (p : ∀ z ∈ S, ginghamBill R N z = 0)
    (t : x ∈ crestRows H N k) :
    (∑ z ∈ S, velvetAt N x z) ≤ mark (chambrayAvoid H N k h) x +
      mark (population (fun i => ¬CayenneLow j i) H) x := by
  obtain ⟨m,_⟩ := mem_filter.mp t
  obtain ⟨v,b⟩ := mem_Icc.mp m
  have g := velvet_once (b.trans e) s
  have d := taffeta_nn (chambrayAvoid H N k h) x
  have f := taffeta_nn (population (fun i => ¬CayenneLow j i) H) x
  by_cases l : Low N (2^h) x
  case neg =>
    rw [marked (show x ∈ chambrayAvoid H N k h from mem_filter.mpr ⟨t,l⟩)]
    exact g.trans (le_add_of_nonneg_right f)
  by_cases w : CayenneLow j x
  case neg =>
    rw [marked (show x ∈ population (fun i => ¬CayenneLow j i) H from crest_pop.mpr ⟨m,w⟩)]
    exact g.trans (le_add_of_nonneg_left d)
  obtain ⟨y,c,r⟩ := l
  obtain ⟨z,l,q,r'⟩ := w
  have L : Low N R x := ⟨y,c.trans a,r⟩
  refine le_trans (sum_nonpos fun i m' => le_of_not_gt fun t' => ?_) (add_nonneg d f)
  exact (silesia_local v t' L (fun _ => ⟨z,l.le.trans u,r',q⟩)).ne' (p i m')

end CollatzConjecture.Ceiling.LateEntranceTail

namespace CollatzConjecture.Ceiling.LateEntranceTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers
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

/-- Only one error for the whole omitted list. No cardinality
restriction on this set and no relation between its labels. -/
theorem chambray_mass :
    ∃ B : ℝ, 0 < B ∧ ∀ n k H N R : ℕ, 1 ≤ n → H ≤ N → 2^(350*n) ≤ R → R ≤ H →
      ∀ S ⊆ ginghamRange N, (∀ z ∈ S, ginghamBill R N z = 0) →
        (∑ z ∈ S, chambrayBill H N k z) ≤ (480*crestRatio^k+B/2^(5*n))*H := by
  obtain ⟨B,p,b⟩ := fustian_avoid
  obtain ⟨D,t,d⟩ := chambray_access
  refine ⟨B+D,by positivity,fun n k H N R i e a u S s w => ?_⟩
  let A := chambrayAvoid H N k (350*n)
  have f : A ⊆ Icc 1 H := (filter_subset ..).trans (filter_subset ..)
  have l := b (350*n) k H N (by omega) A f fun x m =>
    ⟨(mem_filter.mp (mem_filter.mp m).1).2,(mem_filter.mp m).2⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 350)] at l
  have v : 2^(20*(5*n)) ≤ R :=
    (Nat.pow_le_pow_right (by decide) (by omega : 20*(5*n) ≤ 350*n)).trans a
  have g := d (5*n) H (v.trans u)
  unfold chambrayBill
  rw [sum_comm]
  refine (sum_le_sum fun x m => chambray_row e a v s w m).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add ((taffeta_mark_le ..).trans l)
    ((taffeta_mark_le ..).trans g)).trans_eq (by ring)

end CollatzConjecture.Ceiling.LateEntranceTail

namespace CollatzConjecture.Ceiling.LateEntranceTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers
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

lemma chambray_budget (e : H ≤ N) (s : S ⊆ ginghamRange N) (k : ℕ) :
    (∑ z ∈ S, chambrayBill H N k z) ≤ H := by
  refine (sum_le_sum fun z _ => chambray_upper H N k z).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => gingham_nonneg ..).trans
    (gingham_budget e)

lemma chambray_ratio (e : 2^(350*n) ≤ N) :
    crestRatio^(Nat.log 3 N)*2^(5*n) ≤ 1 := by
  have v : 3^(28*(5*n)) ≤ 2^(350*n) := calc
    _ ≤ (2^2)^(28*(5*n)) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have f : 28*(5*n) ≤ Nat.log 3 N :=
    Nat.le_log_of_pow_le (by decide) (v.trans e)
  exact (le_div_iff₀ (by positivity)).mp
    ((pow_le_pow_of_le_one (by norm_num [crestRatio]) (by norm_num [crestRatio]) f).trans
      (saxony_ratio (5*n)))

theorem chambray_dyadic :
    ∃ B : ℝ, 0 < B ∧ ∀ n H N R : ℕ, H ≤ N → 2^(350*n) ≤ R → R ≤ H →
      ∀ S ⊆ ginghamRange N, (∀ z ∈ S, ginghamBill R N z = 0) →
        (∑ z ∈ S, chambrayBill H N (Nat.log 3 N) z)*2^(5*n) ≤ B*H := by
  obtain ⟨B,p,b⟩ := chambray_mass
  refine ⟨480+B,by positivity,fun n H N R e a u S s w => ?_⟩
  by_cases q : n = 0
  · simp only [q,mul_zero,pow_zero,mul_one]
    exact (chambray_budget e s _).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have g := b n (Nat.log 3 N) H N R (by omega) e a u S s w
  refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (2:ℝ)^(5*n))).trans ?_
  rw [mul_right_comm,add_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have l := chambray_ratio (a.trans (u.trans e))
  exact mul_le_mul_of_nonneg_right (by linarith only [l]) (by positivity)

end CollatzConjecture.Ceiling.LateEntranceTail

namespace CollatzConjecture.Ceiling.LateEntranceTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers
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

/-- Linear tail at every sample size. R selects the rows before
any crest deletion. The cost concerns payments passing the crest
test, including every interior payment, in the sample through H. -/
theorem chambray_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ H N R : ℕ, H ≤ N → R ≤ H →
      ∀ S ⊆ ginghamRange N, (∀ z ∈ S, ginghamBill R N z = 0) →
        (∑ z ∈ S, chambrayBill H N (Nat.log 3 N) z)^70 * R ≤ B*(H:ℝ)^70 := by
  obtain ⟨B,p,b⟩ := chambray_dyadic
  refine ⟨B^70*2^350,by positivity,fun H N R e u S s w => ?_⟩
  let n := Nat.log 2 R / 350
  by_cases q : R = 0
  · rw [q,Nat.cast_zero,mul_zero]
    positivity
  have v : (R:ℝ) ≤ 2^(350*n)*2^350 := by
    rw [← pow_add]
    have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
    have d := Nat.pow_le_pow_right (by decide : 0<2)
      (show Nat.log 2 R+1 ≤ 350*n+350 by unfold n;omega)
    exact_mod_cast a.le.trans d
  have a := (Nat.pow_le_pow_right (by decide : 0<2)
    (show 350*n ≤ Nat.log 2 R from Nat.mul_div_le ..)).trans (Nat.pow_log_le_self _ q)
  have f : 0 ≤ ∑ z ∈ S, chambrayBill H N (Nat.log 3 N) z :=
    sum_nonneg fun _ _ => chambray_nonneg ..
  have t := pow_le_pow_left₀ (by positivity) (b n H N R e a u S s w) 70
  rw [mul_pow,mul_pow,← pow_mul,show 5*n*70=350*n by ring] at t
  exact (mul_le_mul_of_nonneg_left v (pow_nonneg f 70)).trans
    (by rw [← mul_assoc,mul_right_comm (B^70)];exact mul_le_mul_of_nonneg_right t (by positivity))

end CollatzConjecture.Ceiling.LateEntranceTail

namespace CollatzConjecture.Ceiling.LateEntranceTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers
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

lemma chambray_cut (e : H ≤ N) (s : S ⊆ ginghamRange N) (p : 0 < X)
    (v : ∀ z ∈ S, X ≤ chambrayBill H N k z) : S.card ≤ H := by
  refine le_trans (card_le_card ?_) (taffeta_size e)
  intro z m
  exact mem_filter.mpr ⟨s m,p.trans_le ((v z m).trans (chambray_upper ..))⟩

lemma chambray_half (a : R ≤ N) (p : 0 ≤ X)
    (v : ∀ z ∈ S, X ≤ chambrayBill H N k z) (u : 2*R ≤ S.card) :
    X*S.card ≤ 2*∑ z ∈ S \ taffetaTags R N, chambrayBill H N k z := by
  let A := S \ taffetaTags R N
  have g : S.card ≤ 2*A.card := by
    have d := card_sdiff_add_card_inter S (taffetaTags R N)
    have f : (S ∩ taffetaTags R N).card ≤ R :=
      (card_le_card inter_subset_right).trans (taffeta_size a)
    unfold A
    omega
  calc
    _ ≤ X*(2*A.card) := mul_le_mul_of_nonneg_left (by exact_mod_cast g) p
    _ = 2*∑ _z ∈ A, X := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum
      (fun z m => v z (mem_sdiff.mp m).1)) (by norm_num)

/-- A weak moment bound with no rounding of the observed charge.
X is a lower bound for all labels of a finite selected set. -/
theorem chambray_rank :
    ∃ B : ℝ, 0 < B ∧ ∀ H N : ℕ, H ≤ N → ∀ S ⊆ ginghamRange N, ∀ X : ℝ, 0 ≤ X →
      (∀ z ∈ S, X ≤ chambrayBill H N (Nat.log 3 N) z) →
        X^70*(S.card:ℝ)^71 ≤ B*(H:ℝ)^70 := by
  obtain ⟨B,p,b⟩ := chambray_tail
  refine ⟨1+2^70*3*B,by positivity,fun H N e S s X t v => ?_⟩
  rcases t.eq_or_lt with rfl|u
  · rw [zero_pow (by decide : 70 ≠ 0),zero_mul]
    positivity
  have l := chambray_cut e s u v
  by_cases q : S.card ≤ 1
  · have d : X*S.card ≤ (H:ℝ) := by
      refine le_trans ?_ (chambray_budget e s (Nat.log 3 N))
      simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum v
    rw [show (S.card:ℝ)^71=(S.card:ℝ)^70*S.card by ring,← mul_assoc,← mul_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) d 70)
      (by exact_mod_cast q : (S.card:ℝ) ≤ 1) (by positivity) (by positivity)).trans ?_
    rw [mul_one]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  let R := S.card / 2
  have f : R ≤ H := (Nat.div_le_self ..).trans l
  let A := S \ taffetaTags R N
  have w : A ⊆ ginghamRange N := sdiff_subset.trans s
  have g := b H N R e f A w fun z m =>
    le_antisymm (le_of_not_gt fun h => (mem_sdiff.mp m).2
      (mem_filter.mpr ⟨w m,h⟩)) (gingham_nonneg ..)
  let Y := ∑ z ∈ A, chambrayBill H N (Nat.log 3 N) z
  have j : 0 ≤ Y := sum_nonneg fun _ _ => chambray_nonneg ..
  have o : X*S.card ≤ 2*Y := chambray_half (f.trans e) t v (Nat.mul_div_le ..)
  have c : (S.card:ℝ) ≤ 3*R := by exact_mod_cast (show S.card ≤ 3*R by unfold R;omega)
  calc
    _ = (X*S.card)^70*S.card := by rw [mul_pow,mul_assoc,← pow_succ]
    _ ≤ (2*Y)^70*(3*R) := mul_le_mul (pow_le_pow_left₀ (by positivity) o 70)
      c (by positivity) (by positivity)
    _ = 2^70*3*(Y^70*R) := by rw [mul_pow];ring
    _ ≤ 2^70*3*(B*(H:ℝ)^70) := mul_le_mul_of_nonneg_left g (by positivity)
    _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right
                    (le_add_of_nonneg_left (by norm_num)) (by positivity)

end CollatzConjecture.Ceiling.LateEntranceTail

namespace CollatzConjecture.Ceiling.LateEntranceTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers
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

/-- Number of odd departures among the first i ordinary arrows.
The state after these i arrows is not counted. -/
def chambrayOdd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, x => chambrayOdd i (collatzStep x) + if Even x then 0 else 1

lemma chambray_slow (x i : ℕ) :
    2*chambrayOdd i x ≤ i + if Even x then 0 else 1 := by
  induction i generalizing x with
  | zero => simp [chambrayOdd]
  | succ i ih =>
    have t := ih (collatzStep x)
    rw [chambrayOdd]
    by_cases v : Even x
    · rw [ite_eq_left v]
      split at t <;> omega
    have d : Even (collatzStep x) := by
      rw [collatzStep,ite_eq_right v]
      simp only [Nat.even_iff] at v ⊢
      omega
    rw [ite_eq_left d] at t
    rw [ite_eq_right v]
    omega

/-- Keep each interior charge. An exterior payment is retained
only with more than k earlier odd departures, stopping the count
strictly before the step out of the box. -/
def ChambrayLate (N k x z : ℕ) : Prop :=
  z ≤ N ∨ ∃ i, Visible i N x ∧ collatzStep (collatzStep^[i] x) = z ∧ k < chambrayOdd i x

lemma chambray_survives (a : x ≤ N) (t : 0 < velvetAt N x z)
    (w : ChambrayLate N k x z) : UnderCrest k N x := by
  rcases w with l|⟨i,v,_,f⟩
  · exact Classical.byContradiction fun p => (taffeta_paid_high p a t).not_ge l
  have b : 2*k ≤ i := by
    have d := chambray_slow x i
    split at d <;> omega
  exact crest_of_visible fun j m => v j (m.trans b)

end CollatzConjecture.Ceiling.LateEntranceTail

namespace CollatzConjecture.Ceiling.LateEntranceTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers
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

noncomputable def chambrayD (H N z : ℕ) :=
  ∑ x ∈ (Icc 1 H).filter (fun x => ChambrayLate N (Nat.log 3 N) x z),
    velvetAt N x z

lemma chambray_D_nonneg (H N z : ℕ) : 0 ≤ chambrayD H N z :=
  sum_nonneg fun _ _ => velvet_nonneg ..

lemma chambray_D_inside (a : z ≤ N) (H : ℕ) :
    chambrayD H N z = ginghamBill H N z := by
  simp [chambrayD,velvet_column,ChambrayLate,a]

lemma chambray_compare (e : H ≤ N) (z : ℕ) :
    chambrayD H N z ≤ chambrayBill H N (Nat.log 3 N) z := by
  rw [chambrayD,chambrayBill,show crestRows H N (Nat.log 3 N) =
    (Icc 1 H).filter (UnderCrest (Nat.log 3 N) N) from rfl,sum_filter,sum_filter]
  refine sum_le_sum fun x m => ?_
  by_cases g : ChambrayLate N (Nat.log 3 N) x z
  · rw [ite_eq_left g]
    by_cases v : 0 < velvetAt N x z
    · rw [ite_eq_left (chambray_survives ((mem_Icc.mp m).2.trans e) v g)]
    exact (le_of_not_gt v).trans (ite_nonneg (velvet_nonneg ..) le_rfl)
  rw [ite_eq_right g]
  exact ite_nonneg (velvet_nonneg ..) le_rfl

theorem chambray_late :
    ∃ B : ℝ, 0 < B ∧ ∀ H N R : ℕ, H ≤ N → R ≤ H →
      ∀ S ⊆ ginghamRange N, (∀ z ∈ S, ginghamBill R N z = 0) →
        (∑ z ∈ S, chambrayD H N z)^70 * R ≤ B*(H:ℝ)^70 := by
  obtain ⟨B,p,b⟩ := chambray_tail
  refine ⟨B,p,fun H N R e u S s w => ?_⟩
  refine le_trans ?_ (b H N R e u S s w)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (sum_nonneg fun _ _ => chambray_D_nonneg ..) (sum_le_sum fun z _ =>
      chambray_compare e z) 70) (by positivity)

theorem chambray_late_rank :
    ∃ B : ℝ, 0 < B ∧ ∀ H N : ℕ, H ≤ N → ∀ S ⊆ ginghamRange N, ∀ X : ℝ, 0 ≤ X →
      (∀ z ∈ S, X ≤ chambrayD H N z) →
        X^70*(S.card:ℝ)^71 ≤ B*(H:ℝ)^70 := by
  obtain ⟨B,p,b⟩ := chambray_rank
  exact ⟨B,p,fun H N e S s X v w =>
    b H N e S s X v fun z m => (w z m).trans (chambray_compare e z)⟩

end CollatzConjecture.Ceiling.LateEntranceTail
