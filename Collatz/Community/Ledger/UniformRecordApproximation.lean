import Collatz.Community.Ledger.GeometricRecordClock
import Collatz.Community.Ledger.RetainedRecordBounds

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
# One exceptional set for the minimum and its date

Formalizes the single-input assertions of n-94453df37c.
Use T for the shortcut and collatzStep for the ordinary map.
The reference CamletFirst takes C=1 and allows all future times.
A destination predicate P must include every nonperiodic site.

* pique_tail. The chance under any initial interval of a strict
  record at a base retained site >= 2^q is at most B (99/100)^q.
  The base allows nonperiodic targets, C=0.9999999 and lookahead
  floor(log2 x). The argument uses SparseNonperiodicCover and
  AnyDateVisit as in RetainedRecordBounds.
* pique_uniform. With probability tending to one uniformly in the
  interval length, every P, tilt C in [1-1/(k+1)^2,1] and lookahead
  including all positive dates through max(k,floor(log2 x)) give
  exactly the reference date and site for that P. The event is
  simultaneous over all such choices and all later precisions.
* pique_joint and pique_finite_rule. For the nonperiodic reference,
  one can use any intermediate predicate between nonperiodicity
  and no positive ordinary return through k. In particular an
  entirely finite test recovers that minimum and date with the same
  uniformity. Its clock is bounded by (k+1)^2 (1+floor(log2 x)).
  We include a periodic start among its own choices at date zero.

The result gives no effective precision cutoff. No assertion of
either open Collatz step or of a vanishing probability of misses.
-/

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

noncomputable def piqueRate : ℝ := 524272/524280

lemma pique_pos : 0 < piqueRate := by norm_num [piqueRate]
lemma pique_small : piqueRate ≤ 1 := by norm_num [piqueRate]

lemma pique_count_exp (h : (2:ℝ)^(20*j)*piqueRate^j ≤ 4*3^i) :
    429*(j+1) < 34*(i+14) := by
  have v := pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg pique_pos.le _)) h 34
  have a : (3:ℝ)^(429*j) ≤ ((2:ℝ)^(20*j)*piqueRate^j)^34 := by
    rw [pow_mul 2,← mul_pow,← pow_mul,Nat.mul_comm j,pow_mul,pow_mul _ 34]
    exact pow_le_pow_left₀ (by norm_num) (by rw [show 429=200+229 by rfl,pow_add]; norm_num [piqueRate]) _
  rw [mul_pow (4:ℝ),← pow_mul (3:ℝ)] at v
  have f : (3:ℝ)^(429*j) < 3^(47+i*34) := by
    rw [pow_add]
    exact (a.trans v).trans_lt
      (mul_lt_mul_of_pos_right (by norm_num : (4:ℝ)^34 < 3^47) (by positivity))
  have b := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).mp f
  omega

lemma pique_high (l : cragH j ≤ x) (u : x < cragH (j+1))
    (v : piqueRate^j*x ≤ 2*(T^[20*j] x:ℝ)) : x ∈ valeRare (j+1) := by
  have d := (shortcut_affine_bounds x (20*j)).2
  rw [odds_count] at d
  have b : 0 < x := (crag_pos _).trans_le l
  have r : 2^(20*j) ≤ x := l
  have f : 2^(20*j)*T^[20*j] x ≤ 3^shortcutOddCount (20*j) x*(x+x) :=
    d.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left r _))
  have s : (2:ℝ)^(20*j)*T^[20*j] x ≤ 3^shortcutOddCount (20*j) x*((x:ℝ)+x) :=
    by exact_mod_cast f
  have g : (2:ℝ)^(20*j)*piqueRate^j ≤ 4*3^shortcutOddCount (20*j) x := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (x:ℝ))
    linarith only [s,mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℝ)^(20*j))]
  have a : shortcutOddCount (20*j) x ≤ shortcutOddCount (20*(j+1)) x := by
    apply (monotone_nat_of_le_succ (f:=fun i => shortcutOddCount i x)
      (fun i => by rw [shortcutOddCount_succ_last];omega)) (by omega)
  exact mem_filter.mpr ⟨mem_range.mpr u,by have := pique_count_exp g; omega⟩

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

noncomputable def piqueBase : ℝ := 9999999/10000000

def PiqueSite := CamletStay piqueBase (fun y => ¬ Cyclic y) camletLog

noncomputable def piqueCycles (N j : ℕ) : Finset ℕ :=
  (valeCycles (j+1)).filter fun (z : ℕ) => piqueRate^j*N ≤ 4*(z:ℝ)

lemma pique_threshold (t : ℕ) (u : t ≤ 20*j) : piqueRate^j ≤ piqueBase^t := by
  have v : piqueRate ≤ piqueBase^20 := by norm_num [piqueRate,piqueBase]
  have s := pow_le_pow_left₀ pique_pos.le v j
  rw [← pow_mul] at s
  exact s.trans (pow_le_pow_of_le_one (by norm_num [piqueBase]) (by norm_num [piqueBase]) u)

lemma pique_low (l : cragH j ≤ x) (u : x < cragH (j+1))
    (p : PiqueSite x) (a : x ∉ valeRare (j+1)) (h : N ≤ x) :
    ∃ t ≤ 20*j, ∃ y : ℕ, y ∈ piqueCycles N j ∧ RecordAt t x y := by
  have b : 0 < x := (crag_pos _).trans_le l
  have g : 2*(T^[20*j] x:ℝ) < piqueRate^j*x := lt_of_not_ge (fun z => a (pique_high l u z))
  have f : ∃ t, 2*(T^[t] x:ℝ) < piqueRate^j*x := ⟨20*j,g⟩
  let t := Nat.find f
  have d : 2*(T^[t] x:ℝ) < piqueRate^j*x := Nat.find_spec f
  have s : t ≤ 20*j := Nat.find_min' f g
  have r : (T^[t] x:ℝ) < piqueRate^j*x := by linarith only [d,Nat.cast_nonneg (α:=ℝ) (T^[t] x)]
  have w : (T^[t] x:ℝ) < x := r.trans_le
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ pique_pos.le pique_small))
  have i : T^[t] x < x := Nat.cast_lt.mp w
  have o : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e,Function.iterate_zero_apply] at i;omega
  have e : ∀ i < t, piqueRate^j*x ≤ 2*(T^[i] x:ℝ) := fun _ q => le_of_not_gt (Nat.find_min f q)
  have z : Cyclic (T^[t] x) := by
    by_contra v
    exact p ⟨t,o,s.trans (Nat.le_log_of_pow_le (by decide) l),
      r.trans_le (mul_le_mul_of_nonneg_right (pique_threshold t s) (by positivity)),v⟩
  have q : piqueRate^j*N ≤ 4*(T^[t] x:ℝ) := by
    have m := lower_clock (T^[t-1] x) 1
    rw [← Function.iterate_add_apply,show 1+(t-1)=t by omega,pow_one] at m
    have y := e (t-1) (by omega)
    have v : (T^[t-1] x:ℝ) ≤ 2*(T^[t] x:ℝ) := by exact_mod_cast m
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (pow_nonneg pique_pos.le _)).trans ?_
    linarith only [v,y]
  refine ⟨t,s,_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),z⟩,q⟩,
    rfl,fun i v => (Nat.cast_lt (α:=ℝ)).mp ?_⟩
  linarith only [d,e i v]

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

noncomputable def piqueShell (h : ℕ) :=
  (Ico (2^h) (2*(2^h))).filter PiqueSite

lemma pique_fee (p : 0 < N) (j : ℕ) :
    piqueRate^j*(N:ℝ)*targetFee (piqueCycles N j) ≤ 4*(valeCycles (j+1)).card := by
  rw [targetFee,mul_sum]
  have z : piqueCycles N j ⊆ valeCycles (j+1) := filter_subset ..
  have r := pique_pos
  refine (sum_le_sum (g:=fun _ => (4:ℝ)) (fun y w => ?_)).trans ?_
  · have f := (mem_filter.mp w).2
    have d : 0 < (y:ℝ) := by
      have u : 0 < piqueRate^j*(N:ℝ) := by positivity
      linarith only [f,u]
    rw [← mul_div_assoc,mul_one,div_le_iff₀ d]
    exact f
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card z)) (by norm_num)

theorem pique_count (l : 20*j ≤ k) (u : k < 20*(j+1)) :
    piqueRate^j*((piqueShell k).card:ℝ) ≤
      1700*524272^(j+1)+24*(20*(j:ℝ)+1)^2*(3443*((j:ℝ)+2)^2*524272^(j+2)) := by
  let N := 2^k
  let A := piqueShell k \ valeRare (j+1)
  have f : 0 < N := by unfold N; positivity
  have p := pique_pos
  have r : A ⊆ Ico N (2*N) :=
    fun x e => (mem_filter.mp (mem_sdiff.mp e).1).1
  have w : ∀ y : ℕ, y ∈ piqueCycles N j → 0 < y := by
    intro y d
    have e := (mem_filter.mp d).2
    have h : 0 < piqueRate^j*(N:ℝ) := by positivity
    exact Nat.pos_of_ne_zero fun i => by rw [i,Nat.cast_zero,mul_zero] at e;exact h.not_ge e
  have z : (A.card:ℝ) ≤ 6*((↑(20*j:ℕ):ℝ)+1)^2*N*targetFee (piqueCycles N j) := by
    refine records_charge r w fun x a => ?_
    obtain ⟨h,n⟩ := mem_sdiff.mp a
    obtain ⟨b,d⟩ := mem_filter.mp h
    obtain ⟨e,g⟩ := mem_Ico.mp b
    rw [← pow_succ'] at g
    exact pique_low ((Nat.pow_le_pow_right (by decide) l).trans e)
      (g.trans_le (Nat.pow_le_pow_right (by decide) u)) d n e
  have b : ((piqueShell k).card:ℝ) ≤ (valeRare (j+1)).card + (A.card:ℝ) := by
    have s : piqueShell k ⊆ valeRare (j+1) ∪ A := by
      intro x p
      by_cases e : x ∈ valeRare (j+1)
      · exact mem_union_left _ e
      exact mem_union_right _ (mem_sdiff.mpr ⟨p,e⟩)
    exact_mod_cast ((card_le_card s).trans (card_union_le ..))
  refine (mul_le_mul_of_nonneg_left b (pow_nonneg p.le j)).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ p.le pique_small)).trans (by exact_mod_cast vale_small (j+1)))
    ((mul_le_mul_of_nonneg_left z (pow_nonneg p.le j)).trans ?_)
  push_cast
  have t : ((valeCycles (j+1)).card:ℝ) ≤ 3443*((j:ℝ)+2)^2*524272^(j+2) := by
    have b := Nat.cast_le (α:=ℝ) |>.mpr (vale_cycles (j+1))
    push_cast at b
    convert b using 1
    ring
  have h := (pique_fee f j).trans (mul_le_mul_of_nonneg_left t (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (20*(j:ℝ)+1))]

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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
lemma pique_absorb :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ((j:ℝ)+2)^4*524280^j ≤ B*2^(19*j) := by
  obtain ⟨B,h,w⟩ := headland_exp 4 (z:=524280/(2^19)) (by norm_num) (by norm_num)
  refine ⟨B*(2^19)^2,by positivity,?_⟩
  intro j
  have v := w (j+2) (by omega)
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),pow_add,pow_add (2^19:ℝ)] at v
  push_cast at v
  rw [pow_mul]
  have z : (524280:ℝ)^j*524280^2*((j:ℝ)+2)^4 ≥ 524280^j*((j:ℝ)+2)^4 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num))
      (by positivity)
  linarith only [v,z]

theorem pique_sparse :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ((piqueShell k).card:ℝ)*2^(k/20) ≤ B*2^k := by
  obtain ⟨B,h,w⟩ := pique_absorb
  refine ⟨10^23*B,by positivity,?_⟩
  intro k
  let j := k/20
  have l : 20*j ≤ k := by unfold j;omega
  have u : k < 20*(j+1) := by unfold j;omega
  have f := (pique_count l u).trans (burlap_poly j)
  have p := pique_pos
  have r : ((piqueShell k).card:ℝ) ≤ 10^23*(((j:ℝ)+2)^4*524280^j) := by
    apply le_of_mul_le_mul_left _ (pow_pos p j)
    refine f.trans_eq ?_
    have t : (524272:ℝ)^j = piqueRate^j*524280^j := by
      rw [← mul_pow]; norm_num [piqueRate]
    rw [t]
    ring
  have g := r.trans (mul_le_mul_of_nonneg_left (w j) (by positivity))
  refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (2:ℝ)^(k/20))).trans ?_
  rw [← mul_assoc,mul_assoc (10^23*B),← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by unfold j; omega))
    (by positivity)

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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
theorem pique_visit :
    ∃ B : ℝ, 0 < B ∧ ∀ k N : ℕ, ((population (BeforeFloor k (piqueShell k)) N).card:ℝ) ≤
      B*N*(99/100)^k := by
  obtain ⟨B,h,w⟩ := pique_sparse
  obtain ⟨X,p,u⟩ := arbitrary_visit
  let L := X*(371712*4*B+1)
  have f : 0 < L := by unfold L; positivity
  refine ⟨32*(L+1),by positivity,?_⟩
  intro k N
  let A := piqueShell k
  let n := k/175
  have s : 175*n ≤ k := by unfold n;omega
  have y : ((population (BeforeFloor k A) N).card:ℝ)*2^(5*n) ≤ (L+1)*N := by
    rcases Nat.eq_zero_or_pos n with l|l
    · rw [l,mul_zero,pow_zero,mul_one]
      exact (burlap_population _ N).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have z := (u k n N l s A).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (burlap_price (w k) s) p.le) (Nat.cast_nonneg N))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^k)
    apply z.trans
    calc
      _ = L*N*2^k := by unfold L;ring
      _ ≤ _ := by gcongr;linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(5*n))
  refine y.trans ((le_mul_of_one_le_right (by positivity) (burlap_geometric k)).trans ?_)
  unfold n
  exact le_of_eq (by ring)


def PiqueHigh (q x : ℕ) :=
  ∃ t y : ℕ, RecordAt t x y ∧ PiqueSite y ∧ 2^q ≤ y

lemma pique_cover (q N : ℕ) :
    population (PiqueHigh q) N ⊆
      (Ico q (q+N+1)).biUnion fun k => population (BeforeFloor k (piqueShell k)) N := by
  intro x a
  obtain ⟨b,t,y,f,r,v⟩ := mem_filter.mp a
  let k := Nat.log 2 y
  have p : 0 < y := lt_of_lt_of_le (by positivity) v
  have l : 2^k ≤ y := Nat.pow_log_le_self _ p.ne'
  have d : y < 2*2^k := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have u : q ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) p.ne').mpr v
  have i : k ≤ N := (Nat.log_le_self _ y).trans (f.start.trans (mem_Icc.mp b).2)
  refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨u,by omega⟩,mem_filter.mpr ⟨b,?_⟩⟩
  refine ⟨t,?_,?_⟩
  · intro j e
    rcases e.eq_or_lt with rfl|e
    · rwa [f.1]
    exact l.trans (f.2 _ e).le
  rw [f.1]
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,d⟩,r⟩

/-- One high-tail event covers all rules under consideration. -/
theorem pique_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ q N : ℕ,
    ((population (PiqueHigh q) N).card:ℝ) ≤ B*N*(99/100)^q := by
  obtain ⟨B,h,w⟩ := pique_visit
  refine ⟨100*B,by positivity,?_⟩
  intro q N
  have l : q ≤ q+N+1 := by omega
  have u := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (pique_cover q N)).trans card_biUnion_le)
  rw [Nat.cast_sum] at u
  refine u.trans ((sum_le_sum (g:=fun k => 100*B*N*((99/100:ℝ)^k-(99/100)^(k+1))) ?_).trans ?_)
  · intro k _
    refine (w k N).trans_eq ?_
    rw [pow_succ]
    ring
  rw [← mul_sum,sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ l,neg_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

structure PiqueTest (k : ℕ) (C : ℝ) (W₀ : ℕ → ℕ → Prop) : Prop where
  lower : piqueBase ≤ C
  upper : C ≤ 1
  close : 1-1/((k:ℝ)+1)^2 ≤ C
  fresh : ∀ x i, i ≤ k → W₀ x i
  log : ∀ x i, camletLog x i → W₀ x i

lemma PiqueTest.pos (a : PiqueTest k C W₀) : 0 < C :=
  lt_of_lt_of_le (by norm_num [piqueBase]) a.lower

lemma PiqueTest.accept (a : PiqueTest k C W₀) (h : i ≤ k) (v : x ≤ k) (s : y < x) :
    (y:ℝ) < C^i*x := by
  have b := a.pos
  have u := one_add_mul_le_pow (show (-2:ℝ) ≤ C-1 by linarith) i
  rw [show 1+(C-1)=C by ring] at u
  have e : (y:ℝ)+1 ≤ x := by exact_mod_cast s
  have p : (i:ℝ)*x ≤ (k:ℝ)*k := by gcongr
  have z : ((i:ℝ)*x)*(1/((k:ℝ)+1)^2) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith only [p,Nat.cast_nonneg (α:=ℝ) k]
  have r := mul_le_mul_of_nonneg_left a.close (by positivity : 0 ≤ (i:ℝ)*x)
  linarith only [e,z,r,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg x)]

/-- On each bounded set, all possible choices of allowed destinations can
be made together. Picking an earlier date with the same destination is safe. -/
lemma pique_witness (x y : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {P : ℕ → Prop}, P y → y < x → (∃ i, T^[i] x = y) →
    ∀ {C : ℝ} {W₀}, PiqueTest k C W₀ → ¬ CamletStay C P W₀ x := by
  by_cases v : ∃ i, T^[i] x = y
  · obtain ⟨i,rfl⟩ := v
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop x] with k a b
    intro P f h _ C W₀ u
    have d : 0 < i := Nat.pos_of_ne_zero fun p => by simp [p] at h
    exact fun e => e ⟨i,d,u.fresh _ _ a,u.accept a b h,f⟩
  filter_upwards with k
  intro P _ _ a
  exact (v a).elim

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

lemma pique_single (x : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {P : ℕ → Prop}, ¬CamletStay 1 P (fun _ _ => True) x →
    ∀ {C : ℝ} {W₀}, PiqueTest k C W₀ → ¬ CamletStay C P W₀ x := by
  have v := (eventually_all_finset (range x)).mpr (fun y _ => pique_witness x y)
  filter_upwards [v] with k a
  intro P p C W₀ u
  obtain ⟨i,_,_,f,e⟩ := not_not.mp p
  rw [one_pow,one_mul] at f
  have l := Nat.cast_lt.mp f
  exact a _ (mem_range.mpr l) e l ⟨i,rfl⟩ u

lemma pique_unique (p : RecordAt t x y) (d : RecordAt s x y) : t = s := by
  rcases lt_trichotomy t s with h|h|h
  · exact ((d.2 _ h).ne p.1.symm).elim
  · exact h
  exact ((p.2 _ h).ne d.1.symm).elim

lemma pique_record (x y : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {P : ℕ → Prop} {t}, CamletFirst 1 P (fun _ _ => True) t x y →
    ∀ {C : ℝ} {W₀}, PiqueTest k C W₀ → CamletFirst C P W₀ t x y := by
  by_cases v : ∃ t, RecordAt t x y
  · obtain ⟨t,r⟩ := v
    have d := (eventually_all_finset (range t)).mpr (fun i _ => pique_single (T^[i] x))
    filter_upwards [d] with k a
    intro P s f C W₀ b
    obtain rfl := pique_unique r (f.record_one camlet_all)
    exact ⟨f.endpt,camlet_nested b.pos b.upper (fun _ h => h) (fun _ _ _ => trivial) f.stop,
      fun i w => a i (mem_range.mpr w) (f.before i w) b⟩
  filter_upwards with k
  intro P t f
  exact (v ⟨t,f.record_one camlet_all⟩).elim

lemma pique_finite (H : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ x < H, ∀ {P : ℕ → Prop} {t y},
    CamletFirst 1 P (fun _ _ => True) t x y →
    ∀ {C : ℝ} {W₀}, PiqueTest k C W₀ → CamletFirst C P W₀ t x y := by
  have u := (eventually_all_finset (range H)).mpr (fun x _ =>
    (eventually_all_finset (range H)).mpr (fun y _ => pique_record x y))
  filter_upwards [u] with k a
  intro x l P t y v C W₀ b
  have s := (v.record_one camlet_all).start.trans_lt l
  exact a _ (mem_range.mpr l) _ (mem_range.mpr s) v b

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

lemma pique_allowed (p : BurlapAllows P) (y : ℕ) (u : ¬ Cyclic y) : P y :=
  by_contra fun h => u (p y h)

lemma pique_early (q : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ x, ¬ PiqueHigh q x → ∀ {P : ℕ → Prop}, BurlapAllows P →
    ∀ {t y}, CamletFirst 1 P (fun _ _ => True) t x y →
    ∀ {C : ℝ} {W₀}, PiqueTest k C W₀ → CamletFirst C P W₀ t x y := by
  filter_upwards [pique_finite (2^q)] with k b
  intro x a P p t y v C W₀ d
  have c : 0 < piqueBase := by norm_num [piqueBase]
  have r : piqueBase < 1 := by norm_num [piqueBase]
  obtain ⟨s,z,h⟩ := camlet_first c r (fun y => ¬ Cyclic y) camletLog x
  have u : z < 2^q := lt_of_not_ge fun f => a ⟨s,z,h.record camlet_log c r,h.stop,f⟩
  obtain ⟨l,g⟩ := h.nested c r.le (pique_allowed p) (fun _ _ _ => trivial) v
  have m := b z u g d
  refine ⟨v.endpt,m.stop,?_⟩
  intro i e f
  rcases lt_or_ge i s with j|j
  · exact h.before _ j (camlet_nested c d.lower (pique_allowed p) d.log f)
  apply m.before (i-s) (by omega)
  rwa [← h.endpt,← Function.iterate_add_apply,Nat.sub_add_cancel j]

/-- A start is charged once if *any* choice of threshold, horizon and
allowed sites can still change its strict, full-future date or site. -/
def PiqueChange (k x : ℕ) :=
  ∃ (P : ℕ → Prop) (C : ℝ) (W₀ : ℕ → ℕ → Prop) (t y : ℕ),
    BurlapAllows P ∧ PiqueTest k C W₀ ∧ CamletFirst 1 P (fun _ _ => True) t x y ∧
    ¬ CamletFirst C P W₀ t x y

theorem pique_uniform (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, ((population (PiqueChange k) N).card:ℝ) ≤ ε*N := by
  obtain ⟨B,h,w⟩ := pique_tail
  have t : Tendsto (fun q : ℕ => B*(99/100:ℝ)^q) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100)
        (by norm_num)).const_mul B
  obtain ⟨q,a⟩ := (t.eventually (gt_mem_nhds e)).exists
  filter_upwards [pique_early q] with k b
  intro N
  have u : population (PiqueChange k) N ⊆ population (PiqueHigh q) N := by
    intro x h
    obtain ⟨l,P,C,W₀,t,y,p,d,v,r⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨l,by_contra fun f => r (b x f p v d)⟩
  refine ((Nat.cast_le (α:=ℝ) |>.mpr (card_le_card u)).trans (w q N)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt a) (Nat.cast_nonneg N)

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

/-- The state has no positive return of length at most k in ordinary time. -/
def PiqueShort (k z : ℕ) :=
  ¬ ∃ d : ℕ, 0 < d ∧ d ≤ k ∧ collatzStep^[d] z = z

def PiqueScreen (k : ℕ) (Q : ℕ → Prop) :=
  BurlapAllows Q ∧ ∀ z, Q z → PiqueShort k z

lemma pique_screen (k : ℕ) : PiqueScreen k (PiqueShort k) := by
  refine ⟨?_,fun _ h => h⟩
  intro z h
  obtain ⟨d,p,_,b⟩ := not_not.mp h
  exact ⟨d,p,b⟩

/-- After a single finite initial precision, all states accessible from z
are classified correctly at once, even those far beyond the first cycle entry. -/
theorem pique_orbit (z : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {Q : ℕ → Prop}, PiqueScreen k Q → ∀ {x}, reachesTarget x z →
    (Q x ↔ ¬ Cyclic x) := by
  by_cases v : ∃ t, Cyclic (collatzStep^[t] z)
  · let t := Nat.find v
    obtain ⟨d,p,e⟩ := (show Cyclic (collatzStep^[t] z) from Nat.find_spec v)
    filter_upwards [eventually_ge_atTop d] with k a
    intro Q g x w
    obtain ⟨i,rfl⟩ := w
    refine ⟨fun h b => ?_,pique_allowed g.1 _⟩
    have l : t ≤ i := Nat.find_min' v b
    apply g.2 _ h
    refine ⟨d,p,a,?_⟩
    have f : collatzStep^[i] z = collatzStep^[i-t] (collatzStep^[t] z) := by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]
    rw [f,← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,e]
  filter_upwards with k
  intro Q g x w
  obtain ⟨i,rfl⟩ := w
  exact ⟨fun _ h => v ⟨i,h⟩,pique_allowed g.1 _⟩

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

def PiqueTrue := CamletFirst 1 (fun y => ¬ Cyclic y) (fun _ _ => True)

lemma pique_bounded (a : ¬ PiqueHigh q x) (v : PiqueTrue t x y) : y < 2^q := by
  have c : 0 < piqueBase := by norm_num [piqueBase]
  have r : piqueBase < 1 := by norm_num [piqueBase]
  obtain ⟨s,z,h⟩ := camlet_first c r (fun y => ¬ Cyclic y) camletLog x
  have u : z < 2^q := lt_of_not_ge fun f => a ⟨s,z,h.record camlet_log c r,h.stop,f⟩
  have j : CamletFirst 1 (fun y => ¬ Cyclic y) (fun _ _ => True) t x y := v
  obtain ⟨_,g⟩ := h.nested c r.le (fun _ l => l) (fun _ _ _ => trivial) j
  exact (g.record_one camlet_all).start.trans_lt u

theorem pique_agree (q : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {x t y}, ¬ PiqueHigh q x → PiqueTrue t x y →
    ∀ {Q : ℕ → Prop} {C : ℝ} {W₀}, PiqueScreen k Q → PiqueTest k C W₀ →
    CamletFirst C Q W₀ t x y := by
  have u := (eventually_all_finset (range (2^q))).mpr (fun y _ => pique_orbit y)
  filter_upwards [pique_early q,u] with k b g
  intro x t y a v Q C W₀ d j
  have l := pique_bounded a v
  unfold PiqueTrue at v
  refine b x a d.1 ?_ j
  refine ⟨v.endpt,?_,fun i h s => v.before i h
    (camlet_nested (by norm_num : (0:ℝ) < 1) le_rfl (pique_allowed d.1) (fun _ _ _ => trivial) s)⟩
  rintro ⟨i,p,w,r,e⟩
  exact v.stop ⟨i,p,w,r,(g _ (mem_range.mpr l) d (burlap_track y i)).mp e⟩

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

/-- Fix one exceptional set, at once for every later precision, including
the tests that replace nonperiodicity by bounded return times. -/
theorem pique_joint (e : 0 < ε) :
    ∃ (E : ℕ → Prop) (H : ℕ), (∀ N : ℕ, ((population E N).card:ℝ) ≤ ε*N) ∧
    ∀ᶠ k : ℕ in atTop, ∀ {x}, ¬ E x →
      (∀ {P : ℕ → Prop} {C : ℝ} {W₀} {t y}, BurlapAllows P → PiqueTest k C W₀ →
        CamletFirst 1 P (fun _ _ => True) t x y → CamletFirst C P W₀ t x y) ∧
      (∀ {Q : ℕ → Prop} {C : ℝ} {W₀} {t y}, PiqueScreen k Q → PiqueTest k C W₀ →
        PiqueTrue t x y → y < H ∧ CamletFirst C Q W₀ t x y) := by
  obtain ⟨B,h,w⟩ := pique_tail
  have t : Tendsto (fun q : ℕ => B*(99/100:ℝ)^q) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100)
        (by norm_num)).const_mul B
  obtain ⟨q,a⟩ := (t.eventually (gt_mem_nhds e)).exists
  refine ⟨PiqueHigh q,2^q,fun N => (w q N).trans ?_,?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt a) (Nat.cast_nonneg N)
  filter_upwards [pique_early q,pique_agree q] with k b g
  intro x f
  exact ⟨fun p d v => b _ f p v d,fun p d v => ⟨pique_bounded f v,g f v p d⟩⟩

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

noncomputable def piqueTilt (k : ℕ) : ℝ := 1-1/((k:ℝ)+1)^2

def piqueWindow (k x i : ℕ) := i ≤ max k (Nat.log 2 x)

lemma pique_rule (k : ℕ) : CamletRule (piqueWindow k) := by
  intro x s i h
  rcases le_max_iff.mp h with l|l
  · exact le_max_of_le_left (by omega)
  exact le_max_of_le_right (camlet_log x s i l)

lemma pique_test (h : 10000 ≤ k) : PiqueTest k (piqueTilt k) (piqueWindow k) := by
  have f : (10000:ℝ) ≤ k := by exact_mod_cast h
  have b : (1:ℝ)/((k:ℝ)+1)^2 ≤ 1/10000000 := by
    gcongr
    nlinarith
  exact ⟨by unfold piqueBase piqueTilt;linarith,sub_le_self _ (by positivity),le_rfl,
    fun _ _ i => le_max_of_le_left i,fun _ _ i => le_max_of_le_right i⟩

lemma pique_half (h : 10000 ≤ k) : piqueTilt k ^ ((k+1)^2) ≤ 1/2 := by
  let R : ℝ := ((k:ℝ)+1)^2
  have r : 0 < R := by unfold R; positivity
  have c := (pique_test h).pos
  have v := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/R by linarith [one_div_pos.mpr r]) ((k+1)^2)
  have f : (((k+1)^2:ℕ):ℝ) = R := by unfold R; push_cast; rfl
  rw [f,mul_one_div,div_self r.ne'] at v
  have e : (1+1/R)*piqueTilt k ≤ 1 := by
    change (1+1/R)*(1-1/R) ≤ 1
    nlinarith only [sq_nonneg (1/R)]
  have l := mul_le_mul_of_nonneg_right v (pow_nonneg c.le ((k+1)^2))
  rw [← mul_pow] at l
  have b := l.trans (pow_le_one₀ (by positivity) e)
  linarith only [b]

theorem pique_clock (h : 10000 ≤ k) (p : 0 < x)
    (v : CamletFirst (piqueTilt k) P (piqueWindow k) t x y) :
    t ≤ (k+1)^2*(Nat.log 2 x+1) :=
  v.time (pique_rule k) (pique_test h).pos (by unfold piqueTilt; exact sub_lt_self _ (by positivity))
    (pique_half h) p (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)

end CollatzConjecture.Ceiling.UniformRecordApproximation

namespace CollatzConjecture.Ceiling.UniformRecordApproximation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux PassageCount ComponentContrast AnyDateVisit SparseNonperiodicCover CommonOrbitTwentieth GeometricRecordClock RetainedRecordBounds
open Frontier hiding flag path_limit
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

def PiqueFinite (k : ℕ) :=
  CamletFirst (piqueTilt k) (PiqueShort k) (piqueWindow k)

lemma pique_true (x : ℕ) : ∃ t y, PiqueTrue t x y :=
  camlet_one _ _ _

lemma pique_computable (h : 10000 ≤ k) (x : ℕ) : ∃ t y, PiqueFinite k t x y :=
  camlet_first (pique_test h).pos (by unfold piqueTilt; exact sub_lt_self _ (by positivity)) _ _ _

lemma PiqueTrue.minimum (v : PiqueTrue t x y) :
    RecordAt t x y ∧ (t = 0 ∨ ¬ Cyclic y) ∧ ∀ s, ¬ Cyclic (T^[s] x) → y ≤ T^[s] x := by
  unfold PiqueTrue at v
  exact v.minimum (fun i _ h a => h (burlap_cyclic a i))

/-- The finite clock and return test recover the exact first transient
minimum, simultaneously for all later precisions and all sample sizes. -/
theorem pique_finite_rule (e : 0 < ε) :
    ∃ (E : ℕ → Prop) (H : ℕ), (∀ N : ℕ, ((population E N).card:ℝ) ≤ ε*N) ∧
    ∀ᶠ k : ℕ in atTop, ∀ {x t y}, ¬ E x → 0 < x → PiqueFinite k t x y →
      PiqueTrue t x y ∧ y < H ∧ t ≤ (k+1)^2*(Nat.log 2 x+1) := by
  obtain ⟨E,H,w,a⟩ := pique_joint e
  refine ⟨E,H,w,?_⟩
  filter_upwards [a,eventually_ge_atTop 10000] with k b h
  intro x t y f p d
  obtain ⟨s,z,v⟩ := pique_true x
  obtain ⟨u,i⟩ := (b f).2 (pique_screen k) (pique_test h) v
  obtain ⟨rfl,rfl⟩ := i.unique d
  exact ⟨v,u,pique_clock h p i⟩

end CollatzConjecture.Ceiling.UniformRecordApproximation
