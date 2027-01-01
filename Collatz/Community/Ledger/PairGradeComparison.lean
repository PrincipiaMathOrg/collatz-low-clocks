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
# Approximate linearity of the survival cost in the grade gap

For a pair in shifted coordinates z'=3^r z+b, let S_N be the chance
of still having different forms at date N. This is afterBits N pairLive.
The initial offset can have either sign. No statement about eventual
class labels follows from nonalignment at any fixed date alone.

* yuzu_law. Average S_n over 0 <= n < H^2, multiply by H. For
  0 <= r <= m <= H and |b| <= 2^(8m), this differs from lambda*r
  by O(sqrt(m) + m*(1+r)/H), with one lambda >= 1/2 for all pairs.
* durian_law. At a single date H^2 <= N <= (2H)^2, H S_N differs
  from lambda'*r by O(1+sqrt(d)+sqrt(m)+m^2/H) for |b| <= 2^d.
  The new slope lambda' >= 1/4 is again common to all these pairs.

Uses PairMergeRate and the project's shifted pair chain. See the
paper proof n-a6bb32670a, Anton Shakov n-ee39a1208b and n-8d88a97183
for sorted cuts and certificates, and jtsonis n-40799f2529. The
fixed date follows by bounding the failure of additivity on three
arms at every earlier date and then using a maximum on [0,m].
The proof below works on finite blocks with arbitrary initial offsets.
No sharp asymptotic pair constant or convergence theorem for them
is assumed.
-/

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma durian_measure (w : PairSite) (l : ℕ) :
    bitSize w l = 1 + gapSize w + Real.sqrt l := rfl

def CitrusRate (C : ℝ) : Prop :=
  ∀ (v : PairSite) (d n : ℕ), v.2.natAbs ≤ 3^v.1*2^d →
    Real.sqrt ((n:ℝ)+1)*afterBits n pairLive v ≤ C*bitSize v d

noncomputable def citrus (H : ℕ) (v : PairSite) :=
  occupation (H^2) pairLive v / H

lemma citrus_nonneg (H : ℕ) (v : PairSite) : 0 ≤ citrus H v :=
  div_nonneg (occ_pos (fun _ => (bit_bounds _).1) _ _) (Nat.cast_nonneg _)

lemma citrus_zero (H : ℕ) : citrus H (0,0) = 0 := by
  simp [citrus,occupation,live_zero]

lemma citrus_lower {v : PairSite} (h : 0 < H) (u : v.1 ≤ H) :
    gapSize v / 2 ≤ citrus H v := by
  have t : ∑ _i ∈ range (H^2), gapSize v ≤
      ∑ i ∈ range (H^2), (2*(H:ℝ))*afterBits i pairLive v :=
    sum_le_sum fun i hi => lower_gap h (mem_range.mp hi).le u
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow] at t
  change _ ≤ _ * occupation (H^2) pairLive v at t
  have a : (0:ℝ) < H := by exact_mod_cast h
  rw [citrus,le_div_iff₀ a]
  apply le_of_mul_le_mul_left _ a
  linarith only [t]

lemma citrus_sqrt (i : ℕ) :
    1 ≤ 2*(Real.sqrt ((i:ℝ)+1)-Real.sqrt i)*Real.sqrt ((i:ℝ)+1) := by
  have p := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) i)
  have q := Real.sq_sqrt (show (0:ℝ) ≤ i+1 by positivity)
  linarith only [p,q,sq_nonneg (Real.sqrt ((i:ℝ)+1)-Real.sqrt i)]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

variable {v₁ : PairSite}

lemma citrus_one (rate : CitrusRate C) (a : v₁.2.natAbs ≤ 3^v₁.1*2^d) (i : ℕ) :
    afterBits i pairLive v₁ ≤
      2 * (C * bitSize v₁ d) * (Real.sqrt ((i:ℝ)+1) - Real.sqrt i) := by
  have v := rate v₁ d i a
  have w := mul_le_mul_of_nonneg_right (citrus_sqrt i)
    (pair_pos (f:=pairLive) (fun _ => (bit_bounds _).1) i v₁)
  have f := mul_le_mul_of_nonneg_right v
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (show (0:ℝ) ≤ 1 by norm_num) : (i:ℝ) ≤ i+1)))
  linarith only [w,f]

lemma citrus_total (rate : CitrusRate C) (a : v₁.2.natAbs ≤ 3^v₁.1*2^d) (j : ℕ) :
    occupation j pairLive v₁ ≤ 2*(C*bitSize v₁ d)*Real.sqrt j := by
  have t := sum_le_sum (s:=range j) (fun i _ => citrus_one rate a i)
  rw [← mul_sum] at t
  have z : ∑ i ∈ range j, (Real.sqrt ((i:ℝ)+1)-Real.sqrt i) = Real.sqrt j := by
    simpa using sum_range_sub (fun i : ℕ => Real.sqrt i) j
  rwa [z] at t

lemma citrus_upper (rate : CitrusRate C) (h : 0 < H)
    (a : v₁.2.natAbs ≤ 3^v₁.1*2^d) :
    citrus H v₁ ≤ 2*(C*bitSize v₁ d) := by
  rw [citrus,div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < H)]
  have t := citrus_total rate a (H^2)
  have e : ((H^2:ℕ):ℝ) = (H:ℝ)^2 := by norm_cast
  rwa [e,Real.sqrt_sq (Nat.cast_nonneg _)] at t

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

open PairChainDescent

lemma citrus_drift (v : PairSite) (H : ℕ) :
    |citrus H v - coinMean (citrus H) v| ≤ 1/(H:ℝ) := by
  have t := occ_drop (H^2) pairLive v
  have p := pair_pos (f:=pairLive) (fun _ => (bit_bounds _).1) (H^2) v
  have u := live_le (H^2) v
  have z : 0 ≤ pairLive v ∧ pairLive v ≤ 1 := bit_bounds _
  have f : |pairLive v - afterBits (H^2) pairLive v| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [p,u,z.1,z.2]
  have e : citrus H v - coinMean (citrus H) v =
      (pairLive v - afterBits (H^2) pairLive v)/H := by
    rw [← t]
    simp only [citrus,occupation,after_diff,after_last,sum_sub_distrib]
    simp only [afterBits,coinMean,citrus,occupation,← sum_div,sum_add_distrib]
    ring
  rw [e,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
  exact div_le_div_of_nonneg_right f (Nat.cast_nonneg _)

lemma citrus_mark (p q r : Prop) (h : q → r → p) :
    bitMark (¬p) ≤ bitMark (¬q) + bitMark (¬r) := by
  by_cases a : q
  · by_cases b : r
    · simp [bitMark,h a b,a,b]
    simp [bitMark,a,b]
    split <;> norm_num
  have e : bitMark (¬q) = 1 := by simp [bitMark,a]
  rw [e]
  exact (bit_bounds _).2.trans (le_add_of_nonneg_right (bit_bounds _).1)

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

open PairChainMerge

/-- An arm (a,x) starts at x + 3^a t. After n more low bits
we compare the new slope exponent as well as the new start. -/
abbrev CitrusArm := ℕ × ℕ

def citrusRead (v : CitrusArm) (i n : ℕ) : CitrusArm :=
  let x := v.2 + 3^v.1*i
  (v.1 + shortcutOddCount n x,shortcutStep^[n] x)

def citrusSite (v w : CitrusArm) : PairSite :=
  (w.1-v.1,(w.2:ℤ)+1-3^(w.1-v.1)*((v.2:ℤ)+1))

lemma citrus_rel {v w : CitrusArm} (g : v.1 ≤ w.1) (i : ℕ) :
    relation (w.1-v.1) (citrusSite v w).2 (v.2+3^v.1*i) (w.2+3^w.1*i) := by
  simp only [relation,citrusSite]
  push_cast
  have t : (3:ℤ)^w.1 = 3^(w.1-v.1)*3^v.1 := by rw [← pow_add,Nat.sub_add_cancel g]
  rw [t];ring

lemma citrus_read_eq {v w : CitrusArm} (g : v.1 ≤ w.1) (i n : ℕ) :
    Aligned (w.1-v.1) n (v.2+3^v.1*i) (w.2+3^w.1*i) ↔
      citrusRead v i n = citrusRead w i n := by
  simp only [Aligned,citrusRead,Prod.mk.injEq]
  omega

theorem citrus_block {v w : CitrusArm} (g : v.1 ≤ w.1) (n : ℕ) :
    ∑ i ∈ range (2^n), bitMark (citrusRead v i n ≠ citrusRead w i n) =
      (2:ℝ)^n*afterBits n pairLive (citrusSite v w) := by
  let j := w.1-v.1
  let b := (citrusSite v w).2
  have h (k : ℕ) : Odd ((3:ℤ)^k) := Odd.pow (show Odd (3:ℤ) from ⟨1,rfl⟩)
  have f := affine_average n (affStart j b v.2 w.2) (h v.1) (h w.1) pairLive
  refine Eq.trans ?_ f
  refine sum_congr rfl fun i _ => ?_
  have e : affState (affStart j b v.2 w.2) (3^v.1) (3^w.1) i =
      affStart j b (v.2+3^v.1*i) (w.2+3^w.1*i) := by
    simp [affStart,affState,add_right_comm]
  simp only [e,pairLive,Ne,j,b,aff_iff (citrus_rel g i),citrus_read_eq g]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma citrus_at {v w u : CitrusArm} (g : v.1 ≤ w.1) (e : w.1 = u.1) (n : ℕ) :
    |afterBits n pairLive (citrusSite v w) - afterBits n pairLive (citrusSite v u)| ≤
      afterBits n pairLive (citrusSite w u) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^n by positivity),← abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ 2^n by positivity),mul_sub,
    ← citrus_block g,← citrus_block (g.trans_eq e),← citrus_block e.le,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_le]
  have a := citrus_mark (citrusRead v i n = citrusRead w i n)
    (citrusRead v i n = citrusRead u i n) (citrusRead w i n = citrusRead u i n)
    (fun p q => p.trans q.symm)
  have b := citrus_mark (citrusRead v i n = citrusRead u i n)
    (citrusRead v i n = citrusRead w i n) (citrusRead w i n = citrusRead u i n)
    (fun p q => p.trans q)
  unfold Ne
  constructor <;> linarith only [a,b]

lemma citrus_triangle {v w u : CitrusArm} (g : v.1 ≤ w.1) (e : w.1 = u.1) (H : ℕ) :
    |citrus H (citrusSite v w) - citrus H (citrusSite v u)| ≤ citrus H (citrusSite w u) := by
  have t := citrus_at g e
  rw [citrus,citrus,citrus,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [occupation,occupation,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => t i)

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma citrus_shift {F : PairTest} (tri : ∀ {v w u : CitrusArm}, v.1 ≤ w.1 → w.1 = u.1 →
    |F (citrusSite v w) - F (citrusSite v u)| ≤ F (citrusSite w u)) (r : ℕ) (b : ℤ) :
    |F (r,b) - F (r,0)| ≤ F (0,-b) := by
  let x := b.natAbs
  let y := 3^r * (x+1)-1
  let z := ((y:ℤ)+b).toNat
  have p : 0 < 3^r * (x+1) := by positivity
  have e : y+1 = 3^r*(x+1) := Nat.sub_add_cancel p
  have d : x ≤ y := by
    have := Nat.le_mul_of_pos_left (x+1) (show 0 < 3^r by positivity)
    omega
  have u : (y:ℤ)+1 = (3:ℤ)^r*((x:ℤ)+1) := by exact_mod_cast e
  have t : (z:ℤ) = y+b := by unfold z;rw [Int.toNat_of_nonneg];unfold x at d;omega
  have f := tri (v:=(0,x)) (w:=(r,z)) (u:=(r,y)) (Nat.zero_le r) rfl
  have h₁ : citrusSite (0,x) (r,z) = (r,b) := by
    simp only [citrusSite,Nat.sub_zero,t,← u];congr 1;ring
  have h₂ : citrusSite (0,x) (r,y) = (r,0) := by simp [citrusSite,u]
  have h₃ : citrusSite (r,z) (r,y) = (0,-b) := by
    simp only [citrusSite,Nat.sub_self,pow_zero,one_mul,t];congr 1;ring
  rwa [h₁,h₂,h₃] at f

lemma citrus_translate (r H : ℕ) (b : ℤ) :
    |citrus H (r,b) - citrus H (r,0)| ≤ citrus H (0,-b) :=
  citrus_shift (F:=citrus H) (fun g e => citrus_triangle g e H) r b

lemma citrus_translate_at (r N : ℕ) (b : ℤ) :
    |afterBits N pairLive (r,b) - afterBits N pairLive (r,0)| ≤
      afterBits N pairLive (0,-b) :=
  citrus_shift (F:=afterBits N pairLive) (fun g e => citrus_at g e N) r b

lemma citrus_cap (H : ℕ) (v : PairSite) : citrus H v ≤ H := by
  rcases Nat.eq_zero_or_pos H with rfl|p
  · simp [citrus]
  rw [citrus,div_le_iff₀ (by exact_mod_cast p : (0:ℝ) < H)]
  have t := sum_le_sum (s:=range (H^2)) (fun i _ => live_le i v)
  simpa [occupation,pow_two] using t

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

open PairChainDescent

noncomputable def lemonCost (k : ℕ) (v : PairSite) :=
  timer k v + 2*((gapVal k:ℝ)+2)*(clipped (k-1) v + clipped k v + clipped (k+1) v)

noncomputable def lemon (m : ℕ) (v : PairSite) :=
  ∑ i ∈ range m, lemonCost (i+1) v

lemma lemon_clip {v : PairSite} (p : 0 < v.1) (k : ℕ) :
    jumpAt k v = 2*(clipped k v - coinMean (clipped k) v) := by
  have t : jumpAt 0 v = 0 := by simp [jumpAt,bitMark,p.ne']
  rcases Nat.eq_zero_or_pos k with rfl|a
  · simp [t,clipped,coinMean]
  rw [clipped_drop a v,t];ring

lemma lemon_pay {v : PairSite} (p : 0 < v.1) (a : 0 < k) :
    levelAt k v ≤ lemonCost k v - coinMean (lemonCost k) v := by
  have t := timer_cost a v
  rw [jumpNear,lemon_clip p,lemon_clip p,lemon_clip p] at t
  simp only [coinMean,lemonCost] at t ⊢
  linarith only [t]

lemma lemon_term (v : PairSite) (k : ℕ) :
    0 ≤ lemonCost k v ∧
    lemonCost k v ≤ ((gapVal k:ℝ)+2)*(1+6*gapSize v) := by
  have t := timer_bounds k v
  have a (i : ℕ) : 0 ≤ clipped i v ∧ clipped i v ≤ gapSize v :=
    ⟨Nat.cast_nonneg _,by unfold clipped gapSize;exact_mod_cast min_le_left v.1 i⟩
  have u := add_le_add (add_le_add (a (k-1)).2 (a k).2) (a (k+1)).2
  rw [lemonCost]
  constructor
  · exact add_nonneg t.1 (mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (a _).1 (a _).1) (a _).1))
  linarith only [t.2,mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (gapVal k:ℝ)+2)]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma lemon_bounds (m : ℕ) (v : PairSite) :
    0 ≤ lemon m v ∧ lemon m v ≤ 5*m*(1+6*gapSize v) := by
  refine ⟨sum_nonneg fun i _ => (lemon_term v (i+1)).1,?_⟩
  have a : ∑ i ∈ range m, ((gapVal (i+1):ℝ)+2) ≤ 5*m := by
    have q : ∑ i ∈ range m, (gapVal (i+1)+2) ≤ 5*m := by
      have u := hold_budget m
      simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at u ⊢
      omega
    exact_mod_cast q
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by unfold gapSize;positivity))
  rw [sum_mul]
  exact sum_le_sum fun i _ => (lemon_term v (i+1)).2

lemma lemon_drift {v : PairSite} (p : 0 < v.1) (u : v.1 ≤ m) :
    1 ≤ lemon m v - coinMean (lemon m) v := by
  have t := sum_le_sum (s:=range m) fun i _ => lemon_pay p (Nat.succ_pos i)
  rw [show (∑ i ∈ range m, levelAt (i+1) v) = 1 from lower_mark p u,
    sum_sub_distrib] at t
  simp only [coinMean,← sum_div,sum_add_distrib] at t
  exact t

lemma lemon_root (v : PairSite) :
    coinMean rootWeight v ≤ rootWeight v + 2 := by
  linarith only [root_drift v,step_weight_le v,root_weight_pos v]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

noncomputable def lemonRoot (m : ℕ) (v : PairSite) :=
  rootWeight v / (2:ℝ)^(8*m)

lemma lemon_root_pos (m : ℕ) (v : PairSite) : 0 ≤ lemonRoot m v :=
  div_nonneg (root_weight_pos v) (by positivity)

lemma lemon_root_scale {v : PairSite} (a : v.1 ≤ m) :
    offsetRoot v.2 ≤ (2:ℝ)^(9*m)*lemonRoot m v := by
  rw [lemonRoot,show 9*m=m+8*m by omega,pow_add,mul_assoc,
    mul_div_cancel₀ _ (by positivity : (2:ℝ)^(8*m) ≠ 0),rootWeight,← mul_assoc]
  apply le_mul_of_one_le_left (offset_pos _)
  have f := one_le_pow₀ (n:=v.1) (show (1:ℝ) ≤ 2*(9/16) by norm_num)
  rw [mul_pow] at f
  exact f.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a) (by positivity))

lemma lemon_excess {v : PairSite} (a : v.1 ≤ m) :
    ∃ i : ℕ, v.2.natAbs ≤ 2^(18*m+i) ∧ (i:ℝ) ≤ (lemonRoot m v)^2+1 := by
  let i := ⌊(lemonRoot m v)^2⌋₊+1
  have p : (lemonRoot m v)^2 < (i:ℝ) := by
    simpa [i] using Nat.lt_floor_add_one ((lemonRoot m v)^2)
  have q : (i:ℝ) ≤ (lemonRoot m v)^2+1 := by
    unfold i;rw [Nat.cast_add,Nat.cast_one];exact add_le_add (Nat.floor_le (sq_nonneg _)) le_rfl
  refine ⟨i,?_,q⟩
  have t := pow_le_pow_left₀ (offset_pos v.2) (lemon_root_scale a) 2
  rw [offsetRoot,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,← pow_mul,
    show 9*m*2=18*m by omega] at t
  have e : (i:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast (Nat.lt_two_pow_self (n:=i)).le
  have f := t.trans (mul_le_mul_of_nonneg_left (p.le.trans e) (by positivity))
  rw [← pow_add] at f
  exact_mod_cast f

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma lemon_price {v : PairSite} (t : (i:ℝ) ≤ (lemonRoot m v)^2+1) :
    Real.sqrt ((18*m+i:ℕ):ℝ) ≤ 5*Real.sqrt m + lemonRoot m v + 1 := by
  have p := lemon_root_pos m v
  have r := Real.sqrt_nonneg (m:ℝ)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  push_cast
  linarith only [t,mul_nonneg r p,p,r,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m]

lemma lemon_edge {v : PairSite} (a : v.1 ≤ m) (h : 0 < H)
    (c : 1 ≤ C) (rate : CitrusRate C) :
    |citrus H v-citrus H (v.1,0)| ≤ 2*C*(2+5*Real.sqrt m+lemonRoot m v) := by
  obtain ⟨i,p,q⟩ := lemon_excess a
  have e := citrus_translate v.1 H v.2
  have r := citrus_upper (v₁:=(0,-v.2)) (d:=18*m+i) rate h (by simpa using p)
  refine e.trans (r.trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  simp only [durian_measure,gapSize,Nat.cast_zero]
  linarith only [lemon_price q]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

open PairChainDescent

noncomputable def yuzuBar (C : ℝ) (m H : ℕ) (v : PairSite) :=
  2*C*(2+5*Real.sqrt m+lemonRoot m v) +
  (1/(H:ℝ)+4*C/(2:ℝ)^(8*m))*lemon m v

noncomputable def yuzuSlope (m H : ℕ) := citrus H (m,0) / m

noncomputable def yuzuError (m H : ℕ) (v : PairSite) :=
  |citrus H v - yuzuSlope m H * gapSize v|

lemma yuzu_positive (c : 1 ≤ C) (m H : ℕ) (v : PairSite) : 0 ≤ yuzuBar C m H v := by
  have p := lemon_root_pos m v
  have q := (lemon_bounds m v).1
  unfold yuzuBar;positivity

lemma yuzu_boundary {v : PairSite} (a : v.1 = 0 ∨ v.1 = m)
    (h : 0 < H) (p : 0 < m) (c : 1 ≤ C) (rate : CitrusRate C) :
    yuzuError m H v ≤ yuzuBar C m H v := by
  have t := lemon_edge (v:=v) (m:=m) (by omega) h c rate
  have e : yuzuSlope m H * gapSize v = citrus H (v.1,0) := by
    rcases a with b|b
    · simp [gapSize,b,citrus_zero]
    rw [gapSize,b,yuzuSlope,div_mul_cancel₀ _ (by positivity)]
  rw [yuzuError,e]
  exact t.trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (lemon_bounds m v).1))

lemma yuzu_bar_step {v : PairSite} (p : 0 < v.1) (u : v.1 ≤ m) (c : 1 ≤ C) :
    1/(H:ℝ)+coinMean (yuzuBar C m H) v ≤ yuzuBar C m H v := by
  have t := mul_le_mul_of_nonneg_left (lemon_drift p u)
    (show (0:ℝ) ≤ 1/(H:ℝ)+4*C/(2:ℝ)^(8*m) by positivity)
  have f := mul_le_mul_of_nonneg_left (lemon_root v)
    (show (0:ℝ) ≤ 2*C/(2:ℝ)^(8*m) by positivity)
  simp only [coinMean,yuzuBar,lemonRoot] at t f ⊢
  linear_combination t + f

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

open PairChainDescent

lemma yuzu_error_step {v : PairSite} (p : 0 < v.1) (m H : ℕ) :
    yuzuError m H v ≤ 1/(H:ℝ) + coinMean (yuzuError m H) v := by
  have t := citrus_drift v H
  have d := gap_drift v
  rw [show jumpAt 0 v = 0 by simp [jumpAt,bitMark,p.ne'],sub_eq_zero] at d
  let f := fun u => citrus H u - yuzuSlope m H * gapSize u
  have e : f v = citrus H v - coinMean (citrus H) v + (f (step v false)+f (step v true))/2 := by
    have q := congrArg (fun x => yuzuSlope m H*x) d
    simp only [f,coinMean] at q ⊢
    linarith only [q]
  change |f v| ≤ _
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add t ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

lemma yuzu_error_cap {v : PairSite} (p : 0 < m) (u : v.1 ≤ m) (H : ℕ) :
    yuzuError m H v ≤ H := by
  have r : 0 ≤ yuzuSlope m H := div_nonneg (citrus_nonneg _ _) (Nat.cast_nonneg _)
  have f := mul_le_mul_of_nonneg_left (show gapSize v ≤ m from by
    unfold gapSize;exact_mod_cast u) r
  have e : yuzuSlope m H * m = citrus H (m,0) := div_mul_cancel₀ _ (by positivity)
  have q := mul_nonneg r (show 0 ≤ gapSize v from Nat.cast_nonneg _)
  rw [yuzuError,abs_le]
  constructor <;> linarith only [f,e,q,citrus_cap H v,citrus_cap H (m,0),citrus_nonneg H v]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

open PairChainDescent

lemma yuzu_bound {v : PairSite} (h : 0 < H) (p : 0 < m)
    (c : 1 ≤ C) (rate : CitrusRate C) (u : v.1 ≤ m) (t : ℕ) :
    yuzuError m H v ≤ yuzuBar C m H v + H*afterBits t pairLive v := by
  induction t generalizing v with
  | zero =>
    by_cases a : v = (0,0)
    · apply (yuzu_boundary (Or.inl (by rw [a])) h p c rate).trans
      exact le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (show 0 ≤ pairLive v from (bit_bounds _).1))
    rw [afterBits,pairLive,bitMark,ite_eq_left a,mul_one]
    exact (yuzu_error_cap p u H).trans (le_add_of_nonneg_left (yuzu_positive c _ _ _))
  | succ t ih =>
    by_cases a : v.1 = 0 ∨ v.1 = m
    · exact (yuzu_boundary a h p c rate).trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (pair_pos (fun _ => (bit_bounds _).1) _ _)))
    have z : 0 < v.1 := by omega
    have d (k : Bool) := ih (v:=step v k) ((gap_move v k).trans (by omega))
    have f := yuzu_error_step z m H
    have g := yuzu_bar_step (H:=H) z u c
    rw [afterBits,coinMean]
    rw [coinMean] at f g
    linarith only [f,g,d false,d true]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma yuzu_strip {v : PairSite} (h : 0 < H) (p : 0 < m)
    (c : 1 ≤ C) (rate : CitrusRate C) (u : v.1 ≤ m) :
    yuzuError m H v ≤ yuzuBar C m H v := by
  by_contra! e
  let d := v.2.natAbs
  let E := yuzuError m H v - yuzuBar C m H v
  have ep : 0 < E := sub_pos.mpr e
  obtain ⟨L,lt⟩ := exists_nat_gt ((H:ℝ)*(C*bitSize v d)/E)
  rw [div_lt_iff₀ ep] at lt
  have a : v.2.natAbs ≤ 3^v.1*2^d :=
    (Nat.lt_two_pow_self (n:=d)).le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have g : (L:ℝ) ≤ Real.sqrt (((L^2:ℕ):ℝ)+1) := by
    calc
      _ = Real.sqrt ((L:ℝ)^2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by push_cast;linarith)
  have f := yuzu_bound h p c rate u (L^2)
  have z : E ≤ (H:ℝ)*afterBits (L^2) pairLive v := by unfold E;linarith only [f]
  have w := mul_le_mul g z ep.le (Real.sqrt_nonneg _)
  exact lt.not_ge (w.trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rate v d (L^2) a) (Nat.cast_nonneg _)))

lemma yuzu_slope_price (p : 0 < m) (u : m ≤ H) (rate : CitrusRate C) :
    1/2 ≤ yuzuSlope m H ∧ yuzuSlope m H ≤ 4*C := by
  have t := citrus_lower (v:=(m,0)) (p.trans_le u) u
  have f := citrus_upper (v₁:=(m,0)) (d:=0) rate (p.trans_le u) (by simp)
  have t₀ : (0:ℝ) < m := by exact_mod_cast p
  simp only [gapSize,durian_measure,Nat.cast_zero,Real.sqrt_zero,add_zero] at t f
  rw [yuzuSlope,le_div_iff₀ t₀,div_le_iff₀ t₀]
  refine ⟨by linarith only [t],?_⟩
  have c : 0 ≤ C := by
    by_contra! e
    have := mul_neg_of_neg_of_pos e (by positivity : 0 < 1+(m:ℝ))
    linarith only [f,this,t,t₀]
  have a : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from p)
  linarith only [f,mul_le_mul_of_nonneg_left a c]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma yuzu_scale_cost {v : PairSite} (p : 0 < m) (u : v.1 ≤ m) :
    lemon m v ≤ 35 * (2:ℝ)^(8*m) := by
  have g : gapSize v ≤ m := by unfold gapSize;exact_mod_cast u
  have z : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from p)
  have f : (m:ℝ)^2 ≤ (2:ℝ)^(8*m) := by
    have e : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
    have t := pow_le_pow_left₀ (Nat.cast_nonneg _) e 2
    rw [← pow_mul] at t
    exact t.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have a : 1 + 6*gapSize v ≤ 7*m := by linarith only [g,z]
  refine (lemon_bounds m v).2.trans ?_
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg m),f]

lemma yuzu_price {v : PairSite} (p : 0 < m) (u : v.1 ≤ m)
    (b : v.2.natAbs ≤ 2^(8*m)) (c : 1 ≤ C) (H : ℕ) :
    yuzuBar C m H v ≤ 160*C*Real.sqrt m + (5*m*(1+6*gapSize v))/H := by
  have a := yuzu_scale_cost p u
  have f := weight_bits (s:=v) (d:=8*m) (b.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have g : lemonRoot m v ≤ 1 := (div_le_one (by positivity : 0 < (2:ℝ)^(8*m))).mpr f
  have t : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ m from p))
  have h := mul_le_mul_of_nonneg_left t (by linarith : 0 ≤ C)
  have w := mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ C)
  have d : 4*C/(2:ℝ)^(8*m)*lemon m v ≤ 140*C := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ C)]
  have l := div_le_div_of_nonneg_right (lemon_bounds m v).2 (Nat.cast_nonneg (α:=ℝ) H)
  rw [yuzuBar,add_mul (1/(H:ℝ)),one_div,inv_mul_eq_div]
  linarith only [w,d,l,h,c]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

/-- A common slope for the survival costs of all pairs of bounded grade.
One samples a uniform date below H² and fresh common bits up to that date.
The cost is H times the probability that the forms then differ. -/
theorem yuzu_law :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m H : ℕ, 0 < m → m ≤ H →
      1/2 ≤ yuzuSlope m H ∧ yuzuSlope m H ≤ C ∧
      ∀ v : PairSite, v.1 ≤ m → v.2.natAbs ≤ 2^(8*m) →
      |citrus H v - yuzuSlope m H * gapSize v| ≤
        C*Real.sqrt m + (5*m*(1+6*gapSize v))/H := by
  obtain ⟨C,c,h⟩ := uniform_pair_rate
  refine ⟨160*C,by linarith,fun m H p u => ?_⟩
  have t := yuzu_slope_price p u (show CitrusRate C from h)
  refine ⟨t.1,t.2.trans (by linarith),fun v a b => ?_⟩
  exact (yuzu_strip (p.trans_le u) p c h a).trans (yuzu_price p a b c H)

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

def melonArm (v : CitrusArm) (j : ℕ) : CitrusArm :=
  (v.1,v.2+3^v.1*j)

lemma melon_shift (v : CitrusArm) (i j n : ℕ) :
    citrusRead (melonArm v j) i n = citrusRead v (j+i) n := by
  simp [citrusRead,melonArm,mul_add,add_assoc]

lemma melon_site {v w : CitrusArm} (g : v.1 ≤ w.1) (j : ℕ) :
    citrusSite (melonArm v j) (melonArm w j) = citrusSite v w := by
  simp only [citrusSite,melonArm]
  push_cast
  have t : (3:ℤ)^w.1 = 3^(w.1-v.1)*3^v.1 := by rw [← pow_add,Nat.sub_add_cancel g]
  rw [t];congr 1;ring

theorem melon_block {v w : CitrusArm} (g : v.1 ≤ w.1) (h : n ≤ N) :
    ∑ i ∈ range (2^N), bitMark (citrusRead v i n ≠ citrusRead w i n) =
      (2:ℝ)^N*afterBits n pairLive (citrusSite v w) := by
  induction N, h using Nat.le_induction generalizing v w with
  | base => exact citrus_block g n
  | succ N _ ih =>
    have e := ih (v:=melonArm v (2^N)) (w:=melonArm w (2^N)) g
    simp only [melon_shift,melon_site g] at e
    rw [pow_succ,mul_two,sum_range_add,ih g,e,pow_succ]
    ring

lemma melon_persist {v w : CitrusArm} (h : n ≤ N)
    (e : citrusRead v i n = citrusRead w i n) :
    citrusRead v i N = citrusRead w i N := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [citrusRead,Prod.mk.injEq] at e
  have q (x : ℕ) : shortcutStep^[n+d] x = shortcutStep^[d] (shortcutStep^[n] x) := by
    rw [Nat.add_comm n d,Function.iterate_add_apply]
  simp only [citrusRead,shortcutOddCount_iterate_add,← add_assoc,e.1,e.2,
    q]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

noncomputable def melonD (v w u : CitrusArm) (i n : ℕ) :=
  bitMark (citrusRead v i n ≠ citrusRead w i n) +
  bitMark (citrusRead w i n ≠ citrusRead u i n) -
  bitMark (citrusRead v i n ≠ citrusRead u i n)

lemma melon_nonneg (v w u : CitrusArm) (i n : ℕ) : 0 ≤ melonD v w u i n :=
  sub_nonneg.mpr (citrus_mark _ _ _ (fun h g => h.trans g))

lemma melon_past (h : n ≤ N) (v w u : CitrusArm) (i : ℕ) :
    melonD v w u i N ≤ 2*melonD v w u i n := by
  by_cases a : citrusRead v i N = citrusRead w i N
  · have d : melonD v w u i N = 0 := by simp [melonD,a,bitMark];split_ifs <;> norm_num
    rw [d];exact mul_nonneg (by norm_num) (melon_nonneg ..)
  by_cases b : citrusRead w i N = citrusRead u i N
  · have d : melonD v w u i N = 0 := by simp [melonD,b,bitMark];split_ifs <;> norm_num
    rw [d];exact mul_nonneg (by norm_num) (melon_nonneg ..)
  have f : citrusRead v i n ≠ citrusRead w i n := fun e => a (melon_persist h e)
  have g : citrusRead w i n ≠ citrusRead u i n := fun e => b (melon_persist h e)
  simp only [melonD,bitMark,ite_eq_left a,ite_eq_left b,ite_eq_left f,ite_eq_left g]
  split_ifs <;> norm_num

noncomputable def melonDelta (v w u : CitrusArm) (n : ℕ) :=
  afterBits n pairLive (citrusSite v w) + afterBits n pairLive (citrusSite w u) -
    afterBits n pairLive (citrusSite v u)

lemma melon_sum {v w u : CitrusArm} (g : v.1 ≤ w.1) (p : w.1 ≤ u.1) (h : n ≤ N) :
    ∑ i ∈ range (2^N), melonD v w u i n = (2:ℝ)^N*melonDelta v w u n := by
  simp only [melonD,melonDelta,sum_sub_distrib,sum_add_distrib,melon_block g h,
    melon_block p h,melon_block (g.trans p) h,mul_add,mul_sub]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma melon_rate {v w u : CitrusArm} (g : v.1 ≤ w.1) (p : w.1 ≤ u.1) (h : n ≤ N) :
    0 ≤ melonDelta v w u N ∧ melonDelta v w u N ≤ 2*melonDelta v w u n := by
  have t := melon_sum g p (le_refl N)
  have f := melon_sum g p h
  have q := sum_le_sum (s:=range (2^N)) (fun i _ => melon_past h v w u i)
  rw [← mul_sum,t,f,mul_left_comm] at q
  have d : 0 ≤ ∑ i ∈ range (2^N), melonD v w u i N :=
    sum_nonneg fun _ _ => melon_nonneg ..
  rw [t] at d
  exact ⟨nonneg_of_mul_nonneg_right d (by positivity),le_of_mul_le_mul_left q (by positivity)⟩

lemma melon_integral {v w u : CitrusArm} (g : v.1 ≤ w.1) (p : w.1 ≤ u.1)
    (a : 0 < H) (h : H^2 ≤ N) :
    |(H:ℝ)*melonDelta v w u N| ≤
      2*(citrus H (citrusSite v w)+citrus H (citrusSite w u)-citrus H (citrusSite v u)) := by
  have t := sum_le_sum (s:=range (H^2)) (fun i hi =>
    (melon_rate g p ((mem_range.mp hi).le.trans h)).2)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,← mul_sum] at t
  unfold melonDelta at t
  rw [sum_sub_distrib,sum_add_distrib] at t
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (melon_rate g p h).1),
    citrus,citrus,citrus,← add_div,← sub_div,← mul_div_assoc,
    le_div_iff₀ (by exact_mod_cast a : (0:ℝ) < H)]
  unfold melonDelta occupation
  linarith only [t]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

def melonAxis (r : ℕ) : CitrusArm := (r,3^r-1)

lemma melon_axis {r s : ℕ} (a : r ≤ s) :
    citrusSite (melonAxis r) (melonAxis s) = (s-r,0) := by
  have t (k : ℕ) : ((3^k-1:ℕ):ℤ)+1 = (3:ℤ)^k := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ 3^k from (by positivity : 0 < 3^k)))
  simp only [citrusSite,melonAxis,t,← pow_add,Nat.sub_add_cancel a,sub_self]

noncomputable def melonLine (H N r : ℕ) :=
  (H:ℝ) * afterBits N pairLive (r,0)

lemma melon_add (a : 0 < H) (h : H^2 ≤ N) (r s : ℕ) :
    |melonLine H N r + melonLine H N s - melonLine H N (r+s)| ≤
      2*(citrus H (r,0) + citrus H (s,0) - citrus H (r+s,0)) := by
  have g : 0 ≤ r := Nat.zero_le _
  have p : r ≤ r+s := Nat.le_add_right _ _
  have t := melon_integral (v:=melonAxis 0) (w:=melonAxis r) (u:=melonAxis (r+s)) g p a h
  simp only [melonDelta,melon_axis g,melon_axis p,melon_axis (g.trans p),
    Nat.sub_zero,Nat.add_sub_cancel_left] at t
  rwa [melonLine,melonLine,melonLine,← mul_add,← mul_sub]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

def MelonBound (C : ℝ) (m H : ℕ) :=
  ∀ r : ℕ, r ≤ m → |citrus H (r,0) - yuzuSlope m H * (r:ℝ)| ≤ C

noncomputable def melonPrice (C : ℝ) (m H : ℕ) :=
  C*Real.sqrt m + (5*m*(1+6*(m:ℝ)))/H

lemma melon_price {c : ℝ}
    (b : ∀ v : PairSite, v.1 ≤ m → v.2.natAbs ≤ 2^(8*m) →
      |citrus H v - yuzuSlope m H * gapSize v| ≤
        c*Real.sqrt m + (5*m*(1+6*gapSize v))/H) :
    MelonBound (melonPrice c m H) m H := by
  intro r p
  have t := b (r,0) p (by simp)
  simp only [gapSize] at t
  exact t.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr p) (by norm_num))) (by positivity)) (Nat.cast_nonneg _)))

lemma melon_diff (a : 0 < H) (h : H^2 ≤ N) (b : MelonBound C m H)
    (u : r+s ≤ m) :
    |melonLine H N r + melonLine H N s - melonLine H N (r+s)| ≤ 6*C := by
  refine (melon_add a h r s).trans ?_
  have t := (abs_le.mp (b (r+s) u)).1
  rw [Nat.cast_add,mul_add] at t
  linarith only [t,(abs_le.mp (b r (by omega))).2,(abs_le.mp (b s (by omega))).2]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma melon_double {f : ℕ → ℝ} (z : f m = 0)
    (d : ∀ i j : ℕ, i+j ≤ m → |f i + f j - f (i+j)| ≤ C)
    (a : r ≤ m) : |f r| ≤ 3*C := by
  obtain ⟨j,u,h⟩ := Finset.exists_max_image (range (m+1)) (fun k => |f k|)
    ⟨0,mem_range.mpr (by omega)⟩
  have v := mem_range.mp u
  refine (h r (mem_range.mpr (by omega))).trans ?_
  have t {i : ℕ} (p : i+i ≤ m) : 2*|f i| ≤ C + |f j| := by
    have q := (abs_le.mp (d i i p))
    have w := abs_le.mp (h (i+i) (mem_range.mpr (by omega)))
    rcases le_total 0 (f i) with e|e
    · rw [abs_of_nonneg e];linarith only [q.2,w.2]
    rw [abs_of_nonpos e];linarith only [q.1,w.1]
  by_cases b : j+j ≤ m
  · linarith only [t b,abs_nonneg (f j)]
  have l := t (i:=m-j) (by omega)
  have f₁ := d j (m-j) (by omega)
  rw [Nat.add_sub_of_le (by omega : j ≤ m),z,sub_zero] at f₁
  have w := abs_le.mp f₁
  have g : |f j| ≤ C + |f (m-j)| := by
    rw [abs_le]
    constructor <;> linarith only [w.1,w.2,le_abs_self (f (m-j)),neg_le_abs (f (m-j))]
  linarith only [g,l]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

noncomputable def durianSlope (m H N : ℕ) := melonLine H N m / m

lemma durian_line (a : 0 < m) (b : m ≤ H) (p : H^2 ≤ N)
    (h : MelonBound C m H) (t : r ≤ m) :
    |melonLine H N r - durianSlope m H N * r| ≤ 18*C := by
  let f := fun j : ℕ => melonLine H N j - durianSlope m H N * j
  have z : f m = 0 := by
    rw [show f m = melonLine H N m - durianSlope m H N * m from rfl,
        durianSlope,div_mul_cancel₀ _ (by positivity),sub_self]
  have v (i j : ℕ) (u : i+j ≤ m) : |f i + f j - f (i+j)| ≤ 6*C := by
    rw [show f i + f j - f (i+j) =
      melonLine H N i + melonLine H N j - melonLine H N (i+j) by
        dsimp only [f];push_cast;ring]
    exact melon_diff (a.trans_le b) p h u
  exact (melon_double z v t).trans_eq (by ring)

lemma durian_translate {v : PairSite} (p : H^2 ≤ N) (d : ℕ)
    (h : v.2.natAbs ≤ 2^d) (rate : CitrusRate C) :
    |(H:ℝ)*afterBits N pairLive v - melonLine H N v.1| ≤ C*(1+Real.sqrt d) := by
  rw [melonLine,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
  have l : (H:ℝ) ≤ Real.sqrt ((N:ℝ)+1) := by
    have e : (H:ℝ)^2 ≤ N := by exact_mod_cast p
    calc
      _ = Real.sqrt ((H:ℝ)^2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have f := mul_le_mul l (citrus_translate_at v.1 N v.2) (abs_nonneg _) (Real.sqrt_nonneg _)
  have t := rate (0,-v.2) d N (by simpa using h)
  simp only [durian_measure,gapSize,Nat.cast_zero,add_zero] at t
  exact f.trans t

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

lemma durian_height (a : 0 < m) (b : m ≤ H) (p : H^2 ≤ N) (q : N ≤ (2*H)^2)
    (c : 1 ≤ C) (rate : CitrusRate C) :
    1/4 ≤ durianSlope m H N ∧ durianSlope m H N ≤ 2*C := by
  have v := lower_gap (s:=(m,0)) (by omega : 0 < 2*H) q (show m ≤ 2*H by omega)
  simp only [gapSize,Nat.cast_mul,Nat.cast_ofNat] at v
  have u := rate (m,0) 0 N (by simp)
  simp only [durian_measure,gapSize,Nat.cast_zero,Real.sqrt_zero,add_zero] at u
  have l : (H:ℝ) ≤ Real.sqrt ((N:ℝ)+1) := by
    have e : (H:ℝ)^2 ≤ N := by exact_mod_cast p
    calc
      _ = Real.sqrt ((H:ℝ)^2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have f := mul_le_mul_of_nonneg_right l
    (pair_pos (f:=pairLive) (fun _ => (bit_bounds _).1) N (m,0))
  have t : (0:ℝ) < m := by exact_mod_cast a
  have r : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from a)
  rw [durianSlope,melonLine,le_div_iff₀ t,div_le_iff₀ t]
  constructor
  · linarith only [v]
  linarith only [u,f,mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ C)]

end CollatzConjecture.Ceiling.PairGradeComparison

namespace CollatzConjecture.Ceiling.PairGradeComparison
open Finset Filter Topology PairMergeRate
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

/-- A common slope at ONE specified date, without a time average.
H can be the integer square root of N. The constant works for
all grades through m and all offsets of d bits. -/
theorem durian_law :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m H N : ℕ, 0 < m → m ≤ H → H^2 ≤ N → N ≤ (2*H)^2 →
      1/4 ≤ durianSlope m H N ∧ durianSlope m H N ≤ C ∧
      ∀ (v : PairSite) (d : ℕ), v.1 ≤ m → v.2.natAbs ≤ 2^d →
      |(H:ℝ)*afterBits N pairLive v - durianSlope m H N * gapSize v| ≤
        C*(1+Real.sqrt d+Real.sqrt m) + (90*m*(1+6*(m:ℝ)))/H := by
  obtain ⟨A,a,h⟩ := yuzu_law
  obtain ⟨B,b,r⟩ := uniform_pair_rate
  refine ⟨18*A+2*B,by linarith,fun m H N p q t u => ?_⟩
  have v := durian_height p q t u b r
  refine ⟨v.1,v.2.trans (by linarith),fun w d l j => ?_⟩
  have x := durian_translate t d j (show CitrusRate B from r)
  have y := durian_line p q t (melon_price (h m H p q).2.2) l
  have e : (90*(m:ℝ)*(1+6*(m:ℝ)))/H = 18*(5*(m:ℝ)*(1+6*(m:ℝ))/H) := by ring
  rw [gapSize,e]
  refine (abs_sub_le _ (melonLine H N w.1) _).trans ((add_le_add x y).trans ?_)
  rw [melonPrice]
  have z : 0 ≤ A := by linarith
  have w : 0 ≤ B := by linarith
  linarith only [z,w,mul_nonneg z (Real.sqrt_nonneg d),mul_nonneg w (Real.sqrt_nonneg d),
    mul_nonneg w (Real.sqrt_nonneg m)]

end CollatzConjecture.Ceiling.PairGradeComparison
