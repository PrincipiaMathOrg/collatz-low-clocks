import Collatz.Community.Ledger.PairMergeRate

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
Cost of the distinct-clock cover, following the phase law of first passage

For a label invariant above a fixed bound, take an integer clock that
drops by one there. Give site x the closed logarithmic arc from x-4 to x,
translated by minus log 2 times the clock, modulo log 3. Count distinct
clock values over t dyadic bands at a phase. The main theorem
marceline_cover bounds the length cost of covering its upper level sets.
It uses PairMergeRate and charges a terminal site only to its own clock.
Existence of many such clock values for typical starts is a separate step.
-/

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- A label and remaining time, above a finite exceptional range. -/
structure MarcelineClock (Z : ℕ) (P : ℕ → Prop) (l : ℕ → ℤ) : Prop where
  step : ∀ x, Z < x → (P x ↔ P (T x))
  time : ∀ x, Z < x → P x → l (T x) = l x - 1

variable {l : ℕ → ℤ}

lemma marceline_floor (x : ℕ) : x ≤ 2*T x := by
  simp only [T,Nat.even_iff]
  split <;> omega

lemma marceline_track (a : MarcelineClock M P l) (d : 2^n*M < x) :
    (P x ↔ P (T^[n] x)) ∧ (P x → l (T^[n] x) = l x - (n:ℤ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_right_comm] at d
    have g : M < x := by
      have := Nat.mul_le_mul_right M (Nat.two_pow_pos n)
      omega
    have h : 2^n*M < T x := by have := marceline_floor x; omega
    obtain ⟨u,v⟩ := ih h
    rw [Function.iterate_succ_apply]
    refine ⟨(a.step _ g).trans u,fun p => ?_⟩
    rw [v ((a.step _ g).mp p),a.time x g p]
    omega

lemma marceline_mate (a : MarcelineClock M P l) (d : 2^n*M < x) (q : x ≤ y)
    (p : P x) (e : T^[n] x = T^[n] y) : P y ∧ l y = l x := by
  obtain ⟨u,v⟩ := marceline_track a d
  obtain ⟨r,s⟩ := marceline_track a (d.trans_le q)
  rw [e] at u v
  have b := r.mpr (u.mp p)
  exact ⟨b,by have := (v p).symm.trans (s b); omega⟩

/-- The pullback of a closed arc modulo log 3, with its clock shift. -/
def MarcelineArc (l : ℕ → ℤ) (x : ℕ) (θ : ℝ) :=
  ∃ k : ℤ, Real.log ((x:ℝ)-4) ≤ θ + (l x:ℝ)*Real.log 2 + (k:ℝ)*Real.log 3 ∧
    θ + (l x:ℝ)*Real.log 2 + (k:ℝ)*Real.log 3 ≤ Real.log x

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


variable {l : ℕ → ℤ}

def MarcelineGood (n x : ℕ) := ∀ a ≤ 8, T^[n] x = T^[n] (3*x-a)

lemma marceline_exp (a : 8 ≤ x) (g : Real.log ((x:ℝ)-4) ≤ X)
    (h : X ≤ Real.log x) :
    ∃ i ≤ 8, Real.log ((↑(3*x-i:ℕ):ℝ)-4) ≤ X+Real.log 3 ∧
      X+Real.log 3 ≤ Real.log (3*x-i:ℕ) := by
  have b : (8:ℝ) ≤ x := by exact_mod_cast a
  have p := Real.exp_le_exp.mpr g
  have q := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by linarith)] at p
  rw [Real.exp_log (by linarith)] at q
  have u : ∃ i : ℕ, i ≤ 8 ∧
      3*(x:ℝ)-i-4 ≤ Real.exp X*3 ∧ Real.exp X*3 ≤ 3*(x:ℝ)-i := by
    rcases le_total (3*(x:ℝ)-4) (Real.exp X*3) with v|v
    · exact ⟨0,by decide,by push_cast; linarith,by push_cast; linarith⟩
    rcases le_total (3*(x:ℝ)-8) (Real.exp X*3) with d|d
    · exact ⟨4,by decide,by push_cast; linarith,by push_cast; linarith⟩
    exact ⟨8,by decide,by push_cast; linarith,by push_cast; linarith⟩
  obtain ⟨i,d,c,e⟩ := u
  have l₁ : (i:ℝ) ≤ 8 := by exact_mod_cast d
  refine ⟨i,d,?_⟩
  rw [Nat.cast_sub (by omega : i ≤ 3*x),Nat.cast_mul,Nat.cast_ofNat,
    ← Real.exp_le_exp,← Real.exp_le_exp (y:=Real.log (3*(x:ℝ)-i)),
    Real.exp_log (by linarith),Real.exp_log (by linarith),
    Real.exp_add,Real.exp_log (by norm_num)]
  exact ⟨c,e⟩

/-- Move a point of the arc to a larger site while retaining its clock. -/
theorem marceline_expand (a : MarcelineClock M P l) (d : 2^n*M < x) (e : 8 ≤ x)
    (b : P x) (q : MarcelineGood n x) (h : MarcelineArc l x θ) :
    ∃ y, x < y ∧ y ≤ 3*x ∧ P y ∧ l y = l x ∧ MarcelineArc l y θ := by
  obtain ⟨k,g,w⟩ := h
  obtain ⟨i,p,v,r⟩ := marceline_exp e g w
  obtain ⟨t,z⟩ := marceline_mate a d (by omega : x ≤ 3*x-i) b (q i p)
  refine ⟨3*x-i,by omega,by omega,t,z,k+1,?_⟩
  rw [z,Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc]
  exact ⟨v,r⟩

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


variable {l : ℕ → ℤ}

/-- The list is independent of the labels and clocks. -/
noncomputable def marcelineList (n H K : ℕ) :=
  (Ico H (3*K)).filter fun y => K ≤ y ∨ ¬MarcelineGood n y

/-- All the phases of one clock are covered by the same clock on
the terminal list. -/
theorem marceline_terminal (a : MarcelineClock M P l) (d : 2^n*M < H)
    (e : 8 ≤ H) (h : H ≤ x) (t : x < K) (p : P x) (v : MarcelineArc l x θ) :
    ∃ y ∈ marcelineList n H K, P y ∧ l y = l x ∧ MarcelineArc l y θ := by
  let S := (Ico H (3*K)).filter fun y => P y ∧ l y = l x ∧ MarcelineArc l y θ
  have b : x ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨h,by omega⟩,p,rfl,v⟩
  obtain ⟨y,c,g⟩ := S.exists_max_image id ⟨x,b⟩
  obtain ⟨r,u,j,s⟩ := mem_filter.mp c
  refine ⟨y,mem_filter.mpr ⟨r,?_⟩,u,j,s⟩
  by_contra! w
  have o := (mem_Ico.mp r).1
  obtain ⟨z,f,q,m,b₁,b₂⟩ := marceline_expand a (d.trans_le o) (e.trans o) u w.2 s
  have h₁ : z ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,m,b₁.trans j,b₂⟩
  exact f.not_ge (g z h₁)

lemma marceline_bad_sum (n x : ℕ) (h : 8 ≤ x) :
    (∑ i ∈ range (2^n), bitMark (¬ MarcelineGood n (x+i))) ≤
      ∑ a ∈ range 9, unpaired 1 n x (3*x-a) := by
  unfold unpaired
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases b : MarcelineGood n (x+i)
  · rw [bitMark,ite_eq_right (not_not.mpr b)]
    exact sum_nonneg fun _ _ => (bit_bounds _).1
  obtain ⟨a,p,q⟩ : ∃ a ≤ 8, T^[n] (x+i) ≠ T^[n] (3*(x+i)-a) := by
    unfold MarcelineGood at b
    push Not at b
    exact b
  rw [show 3*(x+i)-a=3*x-a+3^1*i by rw [pow_one]; omega] at q
  have u : ¬Aligned 1 n (x+i) (3*x-a+3^1*i) := fun j => q j.1.symm
  refine le_trans ?_ (single_le_sum (fun _ _ => (bit_bounds _).1)
    (mem_range.mpr (by omega : a < 9)))
  rw [bitMark,bitMark,ite_eq_left b,ite_eq_left u]

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


def MarcelineRate (C : ℝ) :=
  ∀ n x : ℕ, 8 ≤ x → Real.sqrt ((n:ℝ)+1) *
    (∑ i ∈ range (2^n), bitMark (¬ MarcelineGood n (x+i))) ≤ C * 2^n

theorem marceline_rate : ∃ C : ℝ, 0 < C ∧ MarcelineRate C := by
  obtain ⟨C,c,h⟩ := affine_block_rate
  refine ⟨36*C,by linarith,fun n x v => ?_⟩
  refine (mul_le_mul_of_nonneg_left (marceline_bad_sum n x v) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_sum]
  have g : ∀ a ∈ range 9, Real.sqrt ((n:ℝ)+1) * unpaired 1 n x (3*x-a) ≤
      C * 4 * 2^n := by
    intro a p
    have := mem_range.mp p
    have b := h 1 n x (3*x-a) 4 (-(a:ℤ)-2) (by rw [relation,pow_one];omega) (by norm_num;omega)
    rw [show Real.sqrt (4:ℕ) = 2 by norm_num] at b
    norm_num at b
    linarith only [b]
  refine (sum_le_sum g).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

lemma marceline_bad_count (b : 0 < C) (a : MarcelineRate C) (n H : ℕ) (e : 8 ≤ H)
    (d : 2^n ≤ H) : Real.sqrt ((n:ℝ)+1) *
    (#((Ico H (2*H)).filter fun x => ¬MarcelineGood n x):ℝ) ≤ 2*C*H := by
  have g := finite_chunks (k:=n) (f:=fun i => bitMark (¬MarcelineGood n (H+i)))
    (Real.sqrt_nonneg ((n:ℝ)+1)) b.le (fun _ => (bit_bounds _).1)
    (fun x => by simp only [← Nat.add_assoc]; exact a n (H+x) (by omega)) H
  rw [← marked_card,sum_Ico_eq_sum_range,show 2*H-H=H by omega]
  have v : (2:ℝ)^n ≤ H := by exact_mod_cast d
  exact g.trans (by nlinarith only [b,v])

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


noncomputable def marcelineSpan (x : ℕ) := Real.log x - Real.log ((x:ℝ)-4)

lemma marceline_span (e : 8 ≤ H) (p : H ≤ x) :
    0 ≤ marcelineSpan x ∧ marcelineSpan x ≤ 8/(H:ℝ) := by
  have a : (8:ℝ) ≤ H := by exact_mod_cast e
  have b : (H:ℝ) ≤ x := by exact_mod_cast p
  have d : 0 < (x:ℝ)-4 := by linarith
  have g : 0 < (x:ℝ) := by linarith
  have h : 0 < (H:ℝ) := by linarith
  unfold marcelineSpan
  refine ⟨sub_nonneg.mpr (Real.log_le_log d (by linarith)),?_⟩
  rw [← Real.log_div g.ne' d.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos g d)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ d]
  field_simp
  nlinarith only [a,b]

lemma marceline_cost (e : 8 ≤ H) (u : ∀ x ∈ S, H ≤ x) :
    (∑ x ∈ S, marcelineSpan x) ≤ (S.card:ℝ) * (8/H) := by
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ p => (marceline_span e (u _ p)).2

lemma marceline_top (e : 8 ≤ K) :
    (∑ x ∈ Ico K (3*K), marcelineSpan x) ≤ 16 := by
  refine (marceline_cost e (fun x p => (mem_Ico.mp p).1)).trans ?_
  have h : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  rw [Nat.card_Ico,show 3*K-K=2*K by omega]
  push_cast
  exact le_of_eq (by field_simp; ring)

lemma marceline_band (b : 0 < C) (a : MarcelineRate C) (n H : ℕ) (e : 8 ≤ H)
    (d : 2^n ≤ H) :
    (∑ x ∈ Ico H (2*H) with ¬MarcelineGood n x, marcelineSpan x) ≤
      16*C / Real.sqrt ((n:ℝ)+1) := by
  have v := marceline_bad_count b a n H e d
  have h : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  refine (marceline_cost e (fun x p => (mem_Ico.mp (mem_filter.mp p).1).1)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith only [v]

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


lemma marceline_octs (b : 0 < C) (a : MarcelineRate C) (n H t : ℕ) (e : 8 ≤ H)
    (d : 2^n ≤ H) :
    (∑ x ∈ Ico H (2^t*H) with ¬MarcelineGood n x, marcelineSpan x) ≤
      t * (16*C / Real.sqrt ((n:ℝ)+1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have u : H ≤ 2^t * H := by simpa using Nat.mul_le_mul_right H (Nat.two_pow_pos t)
    have h := marceline_band b a n (2^t*H) (e.trans u) (d.trans u)
    simp only [sum_filter] at ih h ⊢
    rw [pow_succ',mul_assoc,← sum_Ico_consecutive _ u (by omega),Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih h

lemma marceline_cost_list (e : 8 ≤ H) (p : H ≤ K) :
    (∑ x ∈ marcelineList n H K, marcelineSpan x) ≤
      (∑ x ∈ Ico H K with ¬MarcelineGood n x, marcelineSpan x) + 16 := by
  rw [marcelineList,sum_filter,← sum_Ico_consecutive _ p (by omega)]
  apply add_le_add
  · rw [sum_filter]
    refine le_of_eq (sum_congr rfl fun x h => ?_)
    simp [(mem_Ico.mp h).2.not_ge]
  refine le_trans (sum_le_sum fun x h => ?_) (marceline_top (e.trans p))
  simp [(mem_Ico.mp h).1]

/-- Total logarithmic lengths of the terminal arcs, charged once per
terminal site. The bound is uniform in the size of the lower cutoff. -/
theorem marceline_length : ∃ C : ℝ, 0 < C ∧ ∀ n H t : ℕ, 8 ≤ H → 2^n ≤ H →
    (∑ x ∈ marcelineList n H (2^t*H), marcelineSpan x) ≤
      16 + C*t / Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨C,c,f⟩ := marceline_rate
  refine ⟨16*C,by positivity,fun n H t p q => ?_⟩
  have u : H ≤ 2^t*H := by simpa using Nat.mul_le_mul_right H (Nat.two_pow_pos t)
  exact (marceline_cost_list p u).trans ((add_le_add_left (marceline_octs c f n H t p q) 16).trans_eq
    (by ring))

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


variable {l : ℕ → ℤ}

noncomputable def marcelineHigh (l : ℕ → ℤ) (x : ℕ) :=
  Real.log x - (l x:ℝ)*Real.log 2

noncomputable def marcelineLift (l : ℕ → ℤ) (x : ℕ) (k : ℤ) :=
  Set.Icc (marcelineHigh l x - k*Real.log 3 - marcelineSpan x)
    (marcelineHigh l x - k*Real.log 3)

/-- Two translates of the interval suffice on a fundamental interval. -/
noncomputable def marcelinePatch (l : ℕ → ℤ) (x : ℕ) :=
  let k := ⌊marcelineHigh l x / Real.log 3⌋
  marcelineLift l x k ∪ marcelineLift l x (k-1)

lemma marceline_short (p : 8 ≤ x) : marcelineSpan x ≤ Real.log 3 := by
  have v : (8:ℝ) ≤ x := by exact_mod_cast p
  have b : 0 < (x:ℝ) := by linarith
  have c : 0 < (x:ℝ)-4 := by linarith
  rw [marcelineSpan,← Real.log_div b.ne' c.ne']
  exact Real.log_le_log (div_pos b c) ((div_le_iff₀ c).mpr (by linarith))

lemma marceline_index (p : 0 < Y) (u : θ ∈ Set.Ico (0:ℝ) Y)
    {j : ℤ} (a : X-Y ≤ θ+j*Y) (c : θ+j*Y ≤ X) :
    j = ⌊X/Y⌋ ∨ j = ⌊X/Y⌋-1 := by
  have b : j ≤ ⌊X/Y⌋ := Int.le_floor.mpr ((le_div_iff₀ p).mpr (by linarith [u.1]))
  have h : ⌊X/Y⌋ < j+2 := by
    refine Int.floor_lt.mpr ((div_lt_iff₀ p).mpr ?_)
    push_cast
    linarith [u.2]
  omega

lemma marceline_patch (p : 8 ≤ x) (u : θ ∈ Set.Ico 0 (Real.log 3)) (b : MarcelineArc l x θ) :
    θ ∈ marcelinePatch l x := by
  obtain ⟨j,a,c⟩ := b
  have d : θ ∈ marcelineLift l x j := by
    rw [marcelineLift,Set.mem_Icc,marcelineHigh,marcelineSpan]
    constructor <;> linarith only [a,c]
  have v : marcelineHigh l x-Real.log 3 ≤ θ+j*Real.log 3 := by
    have := marceline_short p
    unfold marcelineHigh marcelineSpan at *
    linarith
  have w : θ+j*Real.log 3 ≤ marcelineHigh l x := by unfold marcelineHigh; linarith
  rcases marceline_index (Real.log_pos (by norm_num)) u v w with q|q
  · exact Or.inl (q ▸ d)
  exact Or.inr (q ▸ d)

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


open MeasureTheory

variable {l : ℕ → ℤ}

lemma marceline_patch_meas (l : ℕ → ℤ) (x : ℕ) : MeasurableSet (marcelinePatch l x) :=
  measurableSet_Icc.union measurableSet_Icc

lemma marceline_lift_cost (l : ℕ → ℤ) (p : 8 ≤ x) (j : ℤ) :
    MeasureTheory.volume.real (marcelineLift l x j) = marcelineSpan x := by
  rw [marcelineLift,Real.volume_real_Icc,sub_sub_cancel,max_eq_left (marceline_span p le_rfl).1]

lemma marceline_patch_cost (l : ℕ → ℤ) (p : 8 ≤ x) :
    MeasureTheory.volume.real (marcelinePatch l x) ≤ 2*marcelineSpan x := by
  rw [two_mul]
  let k := ⌊marcelineHigh l x / Real.log 3⌋
  exact (measureReal_union_le (μ:=MeasureTheory.volume) (marcelineLift l x k)
    (marcelineLift l x (k-1))).trans_eq
      (congrArg₂ (·+·) (marceline_lift_cost l p _) (marceline_lift_cost l p _))

noncomputable def marcelineWeight (l : ℕ → ℤ) (S : Finset ℕ) (θ : ℝ) :=
  ∑ x ∈ S, (marcelinePatch l x).indicator (fun _ => (1:ℝ)) θ

lemma marceline_weight_nn (l : ℕ → ℤ) (S : Finset ℕ) (θ : ℝ) :
    0 ≤ marcelineWeight l S θ :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma marceline_piece (l : ℕ → ℤ) (x : ℕ) :
    Integrable ((marcelinePatch l x).indicator (fun _ => (1:ℝ))) MeasureTheory.volume :=
  (integrable_indicator_iff (marceline_patch_meas l x)).mpr
    (integrableOn_const (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne)

lemma marceline_integral (l : ℕ → ℤ) (h : ∀ x ∈ S, 8 ≤ x) :
    (∫ θ, marcelineWeight l S θ) ≤ 2 * ∑ x ∈ S, marcelineSpan x := by
  unfold marcelineWeight
  rw [integral_finsetSum S (fun x _ => marceline_piece l x),mul_sum]
  refine sum_le_sum fun x p => ?_
  rw [integral_indicator_const _ (marceline_patch_meas ..),smul_eq_mul,mul_one]
  exact marceline_patch_cost l (h _ p)

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


open MeasureTheory
variable {l : ℕ → ℤ}

/-- Count only distinct clocks. -/
noncomputable def marcelineTimes (l : ℕ → ℤ) (P : ℕ → Prop) (H K : ℕ) (θ : ℝ) :=
  (((Ico H K).filter (fun x => P x ∧ MarcelineArc l x θ)).image l)

lemma marceline_read (a : MarcelineClock M P l) (d : 2^n*M < H)
    (e : 8 ≤ H) (u : θ ∈ Set.Ico 0 (Real.log 3)) :
    (#(marcelineTimes l P H K θ):ℝ) ≤ marcelineWeight l (marcelineList n H K) θ := by
  let S := (marcelineList n H K).filter (fun y => θ ∈ marcelinePatch l y)
  have f : marcelineTimes l P H K θ ⊆ S.image l := by
    intro i p
    obtain ⟨x,b,rfl⟩ := mem_image.mp p
    obtain ⟨c,q,v⟩ := mem_filter.mp b
    obtain ⟨h,t⟩ := mem_Ico.mp c
    obtain ⟨y,g,_,s,r⟩ := marceline_terminal a d e h t q v
    have j := e.trans (mem_Ico.mp (mem_filter.mp g).1).1
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨g,marceline_patch j u r⟩,s⟩
  have b : #(marcelineTimes l P H K θ) ≤ #S := (card_le_card f).trans card_image_le
  refine le_trans (Nat.cast_le.mpr b) ?_
  unfold S marcelineWeight
  rw [← marked_card]
  refine le_of_eq (sum_congr rfl fun y _ => ?_)
  by_cases p : θ ∈ marcelinePatch l y <;> simp [bitMark,p]

lemma marceline_measurable (l : ℕ → ℤ) (S : Finset ℕ) :
    Measurable (marcelineWeight l S) := by
  induction S using Finset.induction_on with
  | empty => unfold marcelineWeight; simp
  | @insert x S h ih =>
    have u : Measurable ((marcelinePatch l x).indicator (fun _ => (1:ℝ))) :=
      measurable_const.indicator (marceline_patch_meas l x)
    unfold marcelineWeight at ih ⊢
    simpa [sum_insert h,Pi.add_def] using u.add ih

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


open MeasureTheory

/-- A measurable superset that counts *sites*, after reducing to
terminal representatives. -/
noncomputable def marcelineLevel (l : ℕ → ℤ) (S : Finset ℕ) (X : ℝ) :=
  Set.Ico (0:ℝ) (Real.log 3) ∩ {θ | X ≤ marcelineWeight l S θ}

lemma marceline_level_meas (l : ℕ → ℤ) (S : Finset ℕ) (X : ℝ) :
    MeasurableSet (marcelineLevel l S X) :=
  measurableSet_Ico.inter (measurableSet_le measurable_const (marceline_measurable l S))

lemma marceline_level_cost (l : ℕ → ℤ) (X : ℝ) (h : ∀ x ∈ S, 8 ≤ x) :
    MeasureTheory.volume.real (marcelineLevel l S X) * X ≤
      2 * ∑ x ∈ S, marcelineSpan x := by
  let E := marcelineLevel l S X
  have hm : MeasurableSet E := marceline_level_meas ..
  have ht : MeasureTheory.volume E ≠ ⊤ :=
    measure_ne_top_of_subset (Set.inter_subset_left.trans Set.Ico_subset_Icc_self)
      measure_Icc_lt_top.ne
  have p : E.indicator (fun _ => X) ≤ marcelineWeight l S := by
    intro θ
    by_cases q : θ ∈ E
    · rw [Set.indicator_of_mem q]
      exact q.2
    rw [Set.indicator_of_notMem q]
    exact marceline_weight_nn ..
  have u : Integrable (E.indicator (fun _ => X)) MeasureTheory.volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const ht)
  have v : Integrable (marcelineWeight l S) MeasureTheory.volume := by
    unfold marcelineWeight
    exact integrable_finsetSum S (fun x _ => marceline_piece l x)
  have b := integral_mono u v p
  rw [integral_indicator_const _ hm,smul_eq_mul] at b
  exact b.trans (marceline_integral l h)

end CollatzConjecture.Ceiling.PhaseCoverCost

namespace CollatzConjecture.Ceiling.PhaseCoverCost
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


open MeasureTheory

/-- All phases observed at X or more distinct remaining dates in the
specified bands lie in a measurable set with the displayed volume bound. -/
theorem marceline_cover : ∃ C : ℝ, 0 < C ∧
    ∀ {M : ℕ} {P : ℕ → Prop} {l : ℕ → ℤ}, MarcelineClock M P l →
    ∀ n H t : ℕ, 8 ≤ H → 2^n ≤ H → 2^n*M < H → ∀ X : ℝ,
      ∃ E : Set ℝ, MeasurableSet E ∧
        (∀ θ ∈ Set.Ico 0 (Real.log 3),
          X ≤ (#(marcelineTimes l P H (2^t*H) θ):ℝ) → θ ∈ E) ∧
        MeasureTheory.volume.real E * X ≤ 2*(16 + C*t / Real.sqrt ((n:ℝ)+1)) := by
  obtain ⟨C,c,f⟩ := marceline_length
  refine ⟨C,c,?_⟩
  intro M P l a n H t p q d X
  let S := marcelineList n H (2^t*H)
  have h : ∀ x ∈ S, 8 ≤ x := fun x j =>
    p.trans (mem_Ico.mp (mem_filter.mp j).1).1
  exact ⟨marcelineLevel l S X, marceline_level_meas ..,
    fun θ u v => ⟨u,v.trans (marceline_read a d p u)⟩,
    (marceline_level_cost l X h).trans (mul_le_mul_of_nonneg_left (f n H t p q) (by norm_num))⟩

end CollatzConjecture.Ceiling.PhaseCoverCost
