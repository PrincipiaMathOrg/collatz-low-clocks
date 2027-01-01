import Collatz.Community.Ledger.BinaryGainOccupation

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
One exceptional set for every site and every date. A cut at a tilted path minimum converts high visits to a sum of finite binary words on the ternary target. Includes the simultaneous two-parent choice suggested by Matthew Hart. Uses the price and the marked-head bound of TiltedRecordUpper and SimultaneousRecordTail.
-/

namespace CollatzConjecture.Ceiling.FiniteRecordMajorant
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock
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


lemma carbasine_slope : CoutilSlope boltonC := by
  refine ⟨by norm_num [boltonC],by norm_num [boltonC],?_⟩
  have v := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/1000000) by norm_num) 150
  rw [show (1:ℝ)+ -(1/1000000) = boltonC by norm_num [boltonC]] at v
  exact le_trans (by norm_num) v

noncomputable def carbasineScore (x t : ℕ) := boltonC^t/verelGain t x

lemma carbasine_order (p : carbasineScore x i ≤ carbasineScore x t) (u : i ≤ t) :
    coutilR i (shortcutOddCount i x) ≤ boltonC^(t-i)*coutilR t (shortcutOddCount t x) := by
  rw [verel_inverse,verel_inverse]
  apply le_of_mul_le_mul_left _ (pow_pos carbasine_slope.pos i)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le u,mul_one_div,mul_one_div]
  exact p

lemma carbasine_alive (h : carbasineScore x (i+j) ≤ carbasineScore x i) :
    boltonC^j ≤ verelGain j (shortcutStep^[i] x) := by
  rw [carbasineScore,carbasineScore,verel_add,pow_add] at h
  have c := pow_pos carbasine_slope.pos i
  have g := verel_pos i x
  have e := verel_pos j (shortcutStep^[i] x)
  field_simp at h
  exact h

theorem carbasine_cut (x t : ℕ) : ∃ i ≤ t,
    CoutilPath boltonC i x ∧ VerelAlive (t-i) (shortcutStep^[i] x) := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (t+1)) (carbasineScore x)
    ⟨0,mem_range.mpr (by omega)⟩
  have r := mem_range.mp hi
  refine ⟨i,by omega,fun j u => carbasine_order (h j (mem_range.mpr (by omega))) u,?_⟩
  intro j hj
  exact carbasine_alive (h (i+j) (mem_range.mpr (by omega)))

end CollatzConjecture.Ceiling.FiniteRecordMajorant

namespace CollatzConjecture.Ceiling.FiniteRecordMajorant
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock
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


def CarbasineBad (H x : ℕ) :=
  ∃ y : ℕ, H < y ∧ BoltonUnion boltonC y ∧ CoutilVisit boltonC y x

lemma carbasine_long (a : VerelAlive t y) (p : Nat.log 2 y ≤ t) :
    BoltonUnion boltonC y := by
  refine ⟨boltonC,fun _ => True,le_rfl,fun _ h => (h trivial).elim,?_⟩
  rintro ⟨i,_,u,r,_⟩
  apply r.not_ge
  change _ ≤ (shortcutStep^[i] y : ℝ)
  rw [← verel_affine]
  exact mul_le_mul (a i (le_trans u p))
    (le_add_of_nonneg_left (sub_nonneg.mpr (verel_stretch_one i y))) (by positivity)
    (verel_pos i y).le

noncomputable def carbasineBad (H N : ℕ) := (Icc 1 N).filter (CarbasineBad H)

/-- All marked arrivals, without specifying a future site or a horizon. -/
theorem carbasine_bad :
    ∃ B : ℝ, 0 < B ∧ ∀ {H N n : ℕ}, 2^(20*n) ≤ H →
      ((carbasineBad H N).card : ℝ) ≤ B*N/2^n := by
  obtain ⟨M,a,l⟩ := bolton_power
  obtain ⟨W,b,c⟩ := coutil_visit carbasine_slope
  refine ⟨W*M,by positivity,?_⟩
  intro H N n h
  let S := carbasineBad H N
  have p (x) (hx : x ∈ S) : ∃ y : ℕ, H < y ∧
      BoltonUnion boltonC y ∧ CoutilVisit boltonC y x := (mem_filter.mp hx).2
  choose! f d e r using p
  let U := S.image f
  have yb : ∀ y ∈ U, H < y ∧ BoltonUnion boltonC y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨d x hx,e x hx⟩
  have v := l (S:=U) (k:=n) (fun y hy => h.trans (yb y hy).1.le) (fun y hy => (yb y hy).2)
  have w (x) (hx : x ∈ S) : ∃ y ∈ U, CoutilVisit boltonC y x :=
    ⟨_,mem_image_of_mem f hx,r x hx⟩
  have t := verel_union (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) w
  simp only [sum_const,nsmul_eq_mul,mul_one] at t
  refine le_trans t ?_
  have j (y) (hy : y ∈ U) :
      ((S.filter (CoutilVisit boltonC y)).card:ℝ) ≤ W*N*(1/(y:ℝ)) := by
    have g : 0 < y := Nat.lt_of_le_of_lt (Nat.zero_le _) (yb y hy).1
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact c N y g _ (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1)
      (fun x hx => (mem_filter.mp hx).2)
  refine le_trans (sum_le_sum j) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ W*N)).trans_eq (by ring)

end CollatzConjecture.Ceiling.FiniteRecordMajorant

namespace CollatzConjecture.Ceiling.FiniteRecordMajorant
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock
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


def carbasineTrit (s : ℕ × ℕ) := shortcutOddCount s.1 s.2

def CarbasineLegal (y : ℕ) (s : ℕ × ℕ) :=
  Nat.ModEq (3^carbasineTrit s) (2^s.1*y) (interceptAt s.1 s.2)

noncomputable def carbasineGain (s : ℕ × ℕ) := verelGain s.1 s.2

lemma carbasine_pos (s : ℕ × ℕ) : 0 < carbasineGain s := verel_pos _ _

lemma carbasine_mass (s : ℕ × ℕ) :
    carbasineGain s = 3^carbasineTrit s * verelMass s := by
  rw [carbasineGain,verelGain,carbasineTrit,verelMass,mul_one_div]

lemma carbasine_horizon (p : VerelAlive t x) (q : 3^shortcutOddCount t x ≤ M) :
    t ≤ 2*M := by
  have a := (le_div_iff₀ (by positivity)).mp
    (show boltonC^t ≤ (3:ℝ)^shortcutOddCount t x / 2^t from p t le_rfl)
  rw [← mul_pow] at a
  have b : (3:ℝ)^shortcutOddCount t x ≤ M := by exact_mod_cast q
  have c := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) t
  have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1/2)
    (by norm_num [boltonC] : (1:ℝ)+1/2 ≤ boltonC*2) t
  have w : (t:ℝ) ≤ 2*M := by linarith only [c,v,a,b]
  exact_mod_cast w

noncomputable def carbasineWords (M : ℕ) :=
  ((range (2*M+1)).biUnion fun t => ({t}: Finset ℕ) ×ˢ range (2^t)).filter
    fun s => VerelAlive s.1 s.2 ∧ 3^carbasineTrit s ≤ M

lemma carbasine_mem {s : ℕ × ℕ} : s ∈ carbasineWords M ↔
    s.2 < 2^s.1 ∧ VerelAlive s.1 s.2 ∧ 3^carbasineTrit s ≤ M := by
  simp only [carbasineWords,mem_filter,mem_biUnion,mem_product,mem_singleton,mem_range]
  constructor
  · rintro ⟨⟨t,_,e,w⟩,q,r⟩
    exact ⟨e.symm ▸ w,q,r⟩
  · rintro ⟨w,q,r⟩
    exact ⟨⟨_,Nat.lt_succ_of_le (carbasine_horizon q r),rfl,w⟩,q,r⟩

noncomputable def carbasineSupport (M y : ℕ) :=
  (carbasineWords M).filter (CarbasineLegal y)

noncomputable def carbasineSum (M y : ℕ) :=
  ∑ s ∈ carbasineSupport M y, carbasineGain s

end CollatzConjecture.Ceiling.FiniteRecordMajorant

namespace CollatzConjecture.Ceiling.FiniteRecordMajorant
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock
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


lemma carbasine_mod (h : VerelAlive t x) : VerelAlive t (x%2^t) := by
  intro i hi
  rw [← verel_mod i,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hi),verel_mod]
  exact h i hi

lemma carbasine_span (a : t < Nat.log 2 x) (q : shortcutStep^[t] x = y) :
    2*3^shortcutOddCount t x ≤ y ∧
    (y:ℝ) ≤ 2*verelGain t x * x := by
  have p : x ≠ 0 := by intro e; simp [e] at a
  have z : 2^(t+1) ≤ x := (Nat.le_log_iff_pow_le (by decide : 1 < 2) p).mp a
  rw [pow_succ] at z
  have d := shortcut_affine_bounds x t
  rw [odds_count] at d
  change 3^shortcutOddCount t x * x ≤ 2^t*shortcutStep^[t] x ∧
    2^t * shortcutStep^[t] x ≤ _ at d
  rw [q] at d
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^t)
    refine le_trans ?_ d.1
    rw [← mul_assoc,mul_comm _ (3^_)]
    exact Nat.mul_le_mul_left _ z
  · have w : 2^t*y ≤ 2*3^shortcutOddCount t x*x := by
      refine d.2.trans ?_
      rw [mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [verelGain,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast w

lemma carbasine_code (h : VerelAlive t x) (a : t < Nat.log 2 x)
    (q : shortcutStep^[t] x = y) (r : y ≤ 2*M) :
    (t,x%2^t) ∈ carbasineSupport M y := by
  have p : 3^shortcutOddCount t x ≤ M := by have := (carbasine_span a q).1; omega
  refine mem_filter.mpr ⟨carbasine_mem.mpr ⟨Nat.mod_lt _ (by positivity),
    carbasine_mod h,?_⟩,?_⟩
  · change 3^shortcutOddCount t (x%2^t) ≤ M
    rwa [shortcutOddCount_mod_pow]
  · change Nat.ModEq (3^shortcutOddCount t (x%2^t)) (2^t*y) (interceptAt t (x%2^t))
    rw [shortcutOddCount_mod_pow,loden_residue,← q,← intercept_sum]
    simp [Nat.ModEq,Nat.add_mod]

end CollatzConjecture.Ceiling.FiniteRecordMajorant

namespace CollatzConjecture.Ceiling.FiniteRecordMajorant
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock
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


def CarbasineHit (H y x : ℕ) :=
  ∃ t, shortcutStep^[t] x = y ∧ ∀ i ≤ t, H < shortcutStep^[i] x

def CarbasineFeed (y : ℕ) (s : ℕ × ℕ) (x : ℕ) :=
  ∃ w : ℕ, 0 < w ∧ s.1 < Nat.log 2 w ∧ w%2^s.1 = s.2 ∧
    shortcutStep^[s.1] w = y ∧ CoutilVisit boltonC w x

lemma carbasine_feed (p : ¬CarbasineBad H x)
    (q : CarbasineHit H y x) (r : y ≤ 2*M) :
    ∃ s ∈ carbasineSupport M y, CarbasineFeed y s x := by
  obtain ⟨t,h,u⟩ := q
  obtain ⟨i,l,a,g⟩ := carbasine_cut x t
  let w := shortcutStep^[i] x
  have v : CoutilVisit boltonC w x := ⟨i,rfl,a⟩
  have k : H < w := u i l
  have d : t-i < Nat.log 2 w := by
    exact lt_of_not_ge fun f => p ⟨w,k,carbasine_long g f,v⟩
  have e : shortcutStep^[t-i] w = y := by
    change shortcutStep^[t-i] (shortcutStep^[i] x) = y
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel l,h]
  exact ⟨_,carbasine_code g d e r, w,Nat.lt_of_le_of_lt (Nat.zero_le H) k,d,rfl,e,v⟩

lemma carbasine_same (e : u%2^t = v%2^t)
    (a : shortcutStep^[t] u = y) (b : shortcutStep^[t] v = y) : u = v := by
  have p := intercept_sum t u
  rw [a,← b,← intercept_sum,← loden_residue u t,e,loden_residue,
    ← shortcutOddCount_mod_pow t u,e,shortcutOddCount_mod_pow] at p
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel p)

lemma carbasine_price (a : 0 < B)
    (c : ∀ (N y : ℕ), 0 < y → ∀ S : Finset ℕ,
      S ⊆ Icc 1 N → (∀ x ∈ S, CoutilVisit boltonC y x) → (S.card:ℝ)*y ≤ B*N)
    {s : ℕ × ℕ} (p : S ⊆ Icc 1 N) (h : ∀ x ∈ S, CarbasineFeed y s x) :
    (S.card:ℝ) * y ≤ 2*B*N * carbasineGain s := by
  by_cases q : S.Nonempty
  · obtain ⟨x,hx⟩ := q
    obtain ⟨w,b,d,u,e,_⟩ := h x hx
    have r (z) (hz : z ∈ S) : CoutilVisit boltonC w z := by
      obtain ⟨v,_,_,l,g,r⟩ := h z hz
      rwa [← carbasine_same (l.trans u.symm) g e]
    have v := c N w b S p r
    have f := (carbasine_span d e).2
    rw [carbasineGain,← u,verel_mod]
    exact (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg S.card)).trans
      ((le_of_eq (by ring : (S.card:ℝ) * (2*verelGain s.1 w*w) =
        2*((S.card:ℝ)*w)*verelGain s.1 w)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2))
          (verel_pos s.1 w).le).trans_eq (by ring)))
  rw [not_nonempty_iff_eq_empty.mp q,card_empty,Nat.cast_zero,zero_mul]
  have := carbasine_pos s
  positivity

end CollatzConjecture.Ceiling.FiniteRecordMajorant

namespace CollatzConjecture.Ceiling.FiniteRecordMajorant
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock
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


noncomputable def carbasineGood (N H : ℕ) := Icc 1 N \ carbasineBad H N

noncomputable def carbasineVisits (N H y : ℕ) :=
  (carbasineGood N H).filter (CarbasineHit H y)

lemma carbasine_sum_nn (M y : ℕ) : 0 ≤ carbasineSum M y :=
  sum_nonneg fun s _ => (carbasine_pos s).le

/-- Uniform in the sample, floor, target and observation date, on one set of good starts. -/
theorem carbasine_visit :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H M y : ℕ}, y ≤ 2*M →
      ((carbasineVisits N H y).card : ℝ) * y ≤ B*N * carbasineSum M y := by
  obtain ⟨B,a,c⟩ := coutil_visit carbasine_slope
  refine ⟨2*B,by positivity,?_⟩
  intro N H M y u
  let S := carbasineVisits N H y
  have p : S ⊆ Icc 1 N := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have n (x) (hx : x ∈ S) : ∃ s ∈ carbasineSupport M y, CarbasineFeed y s x := by
    obtain ⟨h,g⟩ := mem_filter.mp hx
    refine carbasine_feed (fun d => ?_) g u
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨p hx,d⟩)
  have f := verel_union (a:=fun _ => (y:ℝ)) (fun _ => by positivity) n
  simp only [sum_const,nsmul_eq_mul] at f
  refine le_trans f ?_
  rw [carbasineSum,mul_sum]
  exact sum_le_sum fun _ _ => carbasine_price a c
    (fun x hx => p (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)

/-- Simultaneous majorant for every finite collection of selected sites. -/
theorem carbasine_list :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H K M : ℕ} {S A : Finset ℕ},
      (∀ y ∈ A, K ≤ y ∧ y ≤ 2*M) →
      S ⊆ carbasineGood N H →
      (∀ x ∈ S, ∃ y ∈ A, CarbasineHit H y x) →
      (S.card:ℝ)*K ≤ B*N * ∑ y ∈ A, carbasineSum M y := by
  obtain ⟨B,b,r⟩ := carbasine_visit
  refine ⟨B,b,?_⟩
  intro N H K M S A p q n
  have f := verel_union (a:=fun _ => (K:ℝ)) (fun _ => by positivity) n
  simp only [sum_const,nsmul_eq_mul] at f
  refine le_trans f ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => le_trans ?_ (r (N:=N) (H:=H) (p y hy).2)
  exact mul_le_mul (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ q)))
    (Nat.cast_le.mpr (p y hy).1) (by positivity) (by positivity)

end CollatzConjecture.Ceiling.FiniteRecordMajorant

namespace CollatzConjecture.Ceiling.FiniteRecordMajorant
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock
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


noncomputable def carbasineRate (M y : ℕ) :=
  carbasineSum M y / (y:ℝ)

/-- The decision is independent of the sample size and the floor. -/
noncomputable def carbasineDoor (M u v : ℕ) :=
  if carbasineRate M u ≤ carbasineRate M v then u else v

lemma carbasine_door (M u v : ℕ) :
    (carbasineDoor M u v = u ∨ carbasineDoor M u v = v) ∧
    carbasineRate M (carbasineDoor M u v) =
      min (carbasineRate M u) (carbasineRate M v) := by
  unfold carbasineDoor
  split_ifs with h
  · exact ⟨Or.inl rfl,(min_eq_left h).symm⟩
  · exact ⟨Or.inr rfl,(min_eq_right (le_of_not_ge h)).symm⟩

/-- Two possible entrances for each site. Covers repeated or overlapping entrances.
For a shortcut meeting y the entrances are 2y and (2y-1)/3 on active sites. -/
theorem carbasine_pair :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H M : ℕ} {S A : Finset ℕ} (u v : ℕ → ℕ),
      (∀ y ∈ A, 0 < u y ∧ u y ≤ 2*M ∧ 0 < v y ∧ v y ≤ 2*M) →
      S ⊆ carbasineGood N H →
      (∀ x ∈ S, ∃ y ∈ A, CarbasineHit H (carbasineDoor M (u y) (v y)) x) →
      (S.card:ℝ) ≤ B*N * ∑ y ∈ A, min (carbasineRate M (u y)) (carbasineRate M (v y)) := by
  obtain ⟨B,b,r⟩ := carbasine_visit
  refine ⟨B,b,?_⟩
  intro N H M S A u v p q n
  let f y := carbasineDoor M (u y) (v y)
  have w := verel_union (R:=fun y => CarbasineHit H (f y))
    (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) n
  simp only [sum_const,nsmul_eq_mul,mul_one] at w
  refine le_trans w ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  have h : 0 < f y ∧ f y ≤ 2*M := by
    obtain ⟨a,d,e,g⟩ := p y hy
    rcases (carbasine_door M (u y) (v y)).1 with k|k <;> unfold f <;> rw [k] <;> tauto
  rw [← (carbasine_door M (u y) (v y)).2,carbasineRate,← mul_div_assoc]
  have z : 0 < (f y : ℝ) := by exact_mod_cast h.1
  refine (le_div_iff₀ z).mpr ?_
  exact le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter (CarbasineHit H (f y)) q))) z.le)
    (r (N:=N) (H:=H) h.2)

end CollatzConjecture.Ceiling.FiniteRecordMajorant
