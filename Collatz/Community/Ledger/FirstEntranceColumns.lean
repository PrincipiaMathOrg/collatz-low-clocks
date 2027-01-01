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
How costly is removing the tilt in a record estimate?

For the arrival and visitor estimates of Anton Shakov, Matthew Hart
and Alfred Rossi. Uses TiltedRecordUpper and the community shortcut
arithmetic. All trajectories in the example are ordinary positive
integer trajectories of the shortcut. No density input.

* warp_many_entrances. Fix n,K positive. At EVERY sufficiently high
  threshold H there is one y in [0.55 H,0.60 H] which is the first
  entrance below H from n distinct starts in [H,4H]. All n are on
  the orbit of a SINGLE positive visitor a with K*a < H.
* warp_record_constant. All these visits are also records with
  multiplier C when 0 <= C <= 1 and C^n >= 1/2. A reciprocal
  estimate on this restricted set forces a constant at least 11 n/80.
* warp_no_uniform_column. The analogue at C=1 fails even with the
  common cheap visitor and the first-entrance restriction.

Read the last n steps backwards, keeping the inverse multiplier in
[2,6). Prescribe the affordable predecessor by a long run of odd steps.
The binary class and the trit condition fit by the Chinese remainder
theorem. Moving on the progression places the target in its interval.

This is a per-site obstruction only. It gives no counterexample to
an estimate summed over sites, or to any Collatz statement.
-/

namespace CollatzConjecture.Ceiling.FirstEntranceColumns
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper JointGridLaw SquareRootClock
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

/-- Every nonempty final word has inverse multiplier in [2,6). -/
def warpTight (n x : ℕ) :=
  ∀ i < n, 2 ≤ coutilR (n-i) (shortcutOddCount (n-i) (T^[i] x)) ∧
    coutilR (n-i) (shortcutOddCount (n-i) (T^[i] x)) < 6

lemma warp_tight_count (p : Nat.ModEq (2^n) x y) :
    shortcutOddCount n x = shortcutOddCount n y := by
  calc
    _ = shortcutOddCount n (x % 2^n) := (shortcutOddCount_mod_pow n x).symm
    _ = shortcutOddCount n (y % 2^n) := congrArg (shortcutOddCount n) p
    _ = _ := shortcutOddCount_mod_pow n y

lemma warpTight.modular (b : warpTight n x) (p : Nat.ModEq (2^n) x y) :
    warpTight n y := by
  intro i h
  have q := warp_tight_count (p.of_dvd (pow_dvd_pow 2 h.le))
  have g : shortcutOddCount (n-i) (T^[i] x) = shortcutOddCount (n-i) (T^[i] y) := by
    have j := warp_tight_count p
    conv at j => lhs; arg 1; rw [← Nat.add_sub_of_le h.le]
    conv at j => rhs; arg 1; rw [← Nat.add_sub_of_le h.le]
    rw [shortcutOddCount_add,shortcutOddCount_add,q] at j
    exact Nat.add_left_cancel j
  rw [← g]
  exact b i h

lemma warp_tight_prepend (b : warpTight n (T x))
    (p : 2 ≤ coutilR (n+1) (shortcutOddCount (n+1) x))
    (q : coutilR (n+1) (shortcutOddCount (n+1) x) < 6) :
    warpTight (n+1) x := by
  rintro (_|i) h
  · simpa only [Nat.sub_zero,Function.iterate_zero_apply] using And.intro p q
  rw [Nat.add_sub_add_right,Function.iterate_succ_apply]
  exact b i (Nat.lt_of_succ_lt_succ h)

lemma warp_tight_start (n : ℕ) : ∃ x, warpTight n x := by
  induction n with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨x,g⟩ := ih
    rcases lt_or_ge (coutilR n (shortcutOddCount n x)) 3 with h|h
    · have a : 1 ≤ coutilR n (shortcutOddCount n x) := by
        rcases Nat.eq_zero_or_pos n with rfl|e
        · norm_num [coutilR,shortcutOddCount]
        have := (g 0 e).1
        exact le_trans (by norm_num : (1:ℝ) ≤ 2) this
      refine ⟨2*x, warp_tight_prepend (by rw [T_even]; exact g) ?_ ?_⟩ <;>
        rw [shortcutOddCount_succ_mod,show shortcutStep (2*x)=x from T_even x,
          Nat.mul_mod_right, Nat.add_zero (shortcutOddCount n x),coutil_even] <;> linarith
    have e : 0 < n := by
      by_contra! r
      have := Nat.eq_zero_of_le_zero r
      subst n
      norm_num [coutilR,shortcutOddCount] at h
    obtain ⟨y,p,a⟩ := Nat.chineseRemainder
      ((by decide : Nat.Coprime 3 2).pow_right n) 2 x
    have j : y % 3 = 2 := p
    let u := 2*(y/3)+1
    have q : T u = y := by
      have r : Odd u := ⟨y/3,rfl⟩
      have := T_odd r
      unfold u at *
      omega
    have t : u % 2 = 1 := by unfold u; omega
    have d : coutilR n (shortcutOddCount n x) < 6 := (g 0 e).2
    refine ⟨u, warp_tight_prepend (by rw [q]; exact g.modular a.symm) ?_ ?_⟩ <;>
      rw [shortcutOddCount_succ_mod,show shortcutStep u=y from q,t,warp_tight_count a,coutil_odd] <;>
        linarith

end CollatzConjecture.Ceiling.FirstEntranceColumns

namespace CollatzConjecture.Ceiling.FirstEntranceColumns
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper JointGridLaw SquareRootClock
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

lemma warp_tight_lift (n k : ℕ) :
    ∃ x, warpTight n x ∧ 3^k ∣ x+1 := by
  obtain ⟨y,g⟩ := warp_tight_start n
  obtain ⟨x,p,b⟩ := Nat.chineseRemainder
    ((by decide : Nat.Coprime 3 2).pow k n) (3^k-1) y
  refine ⟨x,g.modular b.symm,Nat.modEq_zero_iff_dvd.mp ?_⟩
  have v := p.add_right 1
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < (3:ℕ)^k))] at v
  exact v.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

lemma warp_tight_translate (b : warpTight n x) (p : 3^k ∣ x+1) (u : ℕ) :
    ∃ z, warpTight n z ∧ 3^k ∣ z+1 ∧
      T^[n] z = T^[n] x + (shortcutSlope n x * 3^k)*u := by
  refine ⟨x+2^n*(3^k*u), b.modular ?_, ?_, ?_⟩
  · exact (Nat.add_mul_mod_self_left ..).symm
  · rw [add_right_comm]
    exact dvd_add p (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  rw [mul_assoc]
  exact shortcutIterate_add_pow ..

lemma warp_interval_ap (p : 0 < K) (h : 20*K ≤ H) (q : 20*x ≤ H) :
    ∃ u, 11*H ≤ 20*(x+K*u) ∧ 5*(x+K*u) ≤ 3*H := by
  let v := 11*H-20*x
  have b := Nat.mod_lt v (by omega : 0 < 20*K)
  have f := Nat.div_add_mod v (20*K)
  refine ⟨v/(20*K)+1,?_⟩
  rw [Nat.mul_succ K]
  rw [mul_assoc] at f
  unfold v at *
  omega

/-- For every sufficiently high threshold, fit the balanced inverse
word and an arbitrary number of earlier odd steps on a single path. -/
theorem warp_tight_place (n k : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∃ z, warpTight n z ∧ 3^k ∣ z+1 ∧
      11*H ≤ 20*T^[n] z ∧ 5*T^[n] z ≤ 3*H := by
  obtain ⟨x,b,p⟩ := warp_tight_lift n k
  let K := shortcutSlope n x * 3^k
  have g : 0 < K := Nat.mul_pos (shortcutSlope_pos ..) (by positivity)
  filter_upwards [eventually_ge_atTop (20*K),eventually_ge_atTop (20*T^[n] x)] with H h q
  obtain ⟨u,j⟩ := warp_interval_ap g h q
  obtain ⟨z,l,r,t⟩ := warp_tight_translate b p u
  exact ⟨z,l,r,by rw [t]; exact j⟩

end CollatzConjecture.Ceiling.FirstEntranceColumns

namespace CollatzConjecture.Ceiling.FirstEntranceColumns
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper JointGridLaw SquareRootClock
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

lemma warp_tight_range (b : 2 ≤ coutilR t (shortcutOddCount t x))
    (p : coutilR t (shortcutOddCount t x) < 6) (a : T^[t] x = y) :
    2*y ≤ x+2^t ∧ x ≤ 6*y := by
  obtain ⟨r,s⟩ := shortcut_affine_bounds x t
  rw [a,odds_count] at r s
  have v : coutilR t (shortcutOddCount t x)*(y:ℝ) ≤ x+2^t := by
    rw [coutilR,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((3:ℝ)^_)]
    exact_mod_cast s
  have u : (x:ℝ) ≤ coutilR t (shortcutOddCount t x)*y := by
    rw [coutilR,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast r
  constructor
  · exact_mod_cast (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg y)).trans v
  exact_mod_cast u.trans (mul_le_mul_of_nonneg_right p.le (Nat.cast_nonneg y))

lemma warpTight.span (v : warpTight n x) (q : 10*2^n ≤ H)
    (b : 11*H ≤ 20*T^[n] x) (p : 5*T^[n] x ≤ 3*H) (l : i < n) :
    T^[i] x ∈ Icc H (4*H) := by
  have t : T^[n-i] (T^[i] x) = T^[n] x := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le]
  obtain ⟨u,w⟩ := warp_tight_range (v i l).1 (v i l).2 t
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n i)
  apply mem_Icc.mpr
  omega

lemma warpTight.record (v : warpTight n x) (h : 0 ≤ C) (u : C ≤ 1) (w : 1/2 ≤ C^n) :
    CoutilPath C n x := by
  intro i l
  rcases l.eq_or_lt with rfl|b
  · rw [Nat.sub_self,pow_zero,one_mul]
  let j := n-i
  have a : 1 ≤ C^j*coutilR j (shortcutOddCount j (T^[i] x)) := by
    rw [show (1:ℝ) = 1/2*2 by norm_num]
    exact mul_le_mul (w.trans (pow_le_pow_of_le_one h u (Nat.sub_le ..)))
      (v i b).1 (by norm_num) (by positivity)
  have z : i+j=n := Nat.add_sub_of_le l
  have r : coutilR n (shortcutOddCount n x) =
      coutilR i (shortcutOddCount i x)*coutilR j (shortcutOddCount j (T^[i] x)) := by
    rw [← z,shortcutOddCount_add,coutil_add]
    rfl
  rw [r,mul_left_comm]
  exact le_mul_of_one_le_right (coutil_pos ..).le a

end CollatzConjecture.Ceiling.FirstEntranceColumns

namespace CollatzConjecture.Ceiling.FirstEntranceColumns
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper JointGridLaw SquareRootClock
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

/-- An initial run of k odd steps in the x+1 coordinate. -/
theorem warp_odd_lift (k : ℕ) (u : 0 < x) :
    T^[k] (2^k*x-1) = 3^k*x-1 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have p : 0 < 2^k*x := by positivity
    have r : T (2^(k+1)*x-1) = 2^k*(3*x)-1 := by
      rw [pow_succ', mul_assoc, mul_left_comm (2^k) 3]
      have h : Odd (2*(2^k*x)-1) := ⟨2^k*x-1,by omega⟩
      have := T_odd h
      omega
    rw [Function.iterate_succ_apply,r,ih (by positivity),pow_succ,mul_assoc]

lemma warp_odd_cheap (r : 3^k ∣ x+1) (p : 0 < k)
    (q : 4*K*2^k ≤ 3^k) (v : x ≤ 4*H) (s : 0 < K) :
    ∃ a : ℕ, 0 < a ∧ K*a < H ∧ T^[k] a = x := by
  obtain ⟨m,e⟩ := r
  have b : 0 < m := Nat.pos_of_ne_zero fun g => by rw [g, mul_zero] at e; omega
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) p
  have l : 1 < 2^k*m := lt_of_lt_of_le (by simpa using
    (lt_of_lt_of_le (by decide : 1 < 2^1) t)) (Nat.le_mul_of_pos_right _ b)
  refine ⟨2^k*m-1, by omega, ?_, by rw [warp_odd_lift k b, ← e, Nat.add_sub_cancel]⟩
  have j := Nat.mul_le_mul_right m q
  rw [mul_assoc, mul_assoc] at j
  have a : K*(2^k*m-1) < K*(2^k*m) := Nat.mul_lt_mul_of_pos_left (by omega) s
  omega

lemma warp_large_lift (K : ℕ) : ∃ k : ℕ, 0 < k ∧ 4*K*2^k ≤ 3^k := by
  obtain ⟨k,g⟩ := pow_unbounded_of_one_lt (4*(K:ℝ)) (by norm_num : (1:ℝ)<3/2)
  have f := g.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) (Nat.le_succ k))
  rw [div_pow, lt_div_iff₀ (by positivity)] at f
  exact ⟨k+1,by omega,by exact_mod_cast f.le⟩

end CollatzConjecture.Ceiling.FirstEntranceColumns

namespace CollatzConjecture.Ceiling.FirstEntranceColumns
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper JointGridLaw SquareRootClock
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

/-- First entrance below H from the interval [H,4H], with the
entire pre-entrance path in this same interval. -/
def warpEnters (H y x : ℕ) :=
  y < H ∧ ∃ t : ℕ, 0 < t ∧ T^[t] x = y ∧
    ∀ j < t, T^[j] x ∈ Icc H (4*H)

lemma warp_first_inj (v : ∀ i < n, T^[i] x ∈ Icc H (4*H)) (q : T^[n] x < H) :
    Set.InjOn (fun i => T^[i] x) (range n) := by
  have b (i j : ℕ) (g : i < j) (l : j < n) (p : T^[i] x = T^[j] x) : False := by
    have d : T^[n-j+i] x = T^[n] x := by
      rw [Function.iterate_add_apply,p,← Function.iterate_add_apply,Nat.sub_add_cancel l.le]
    have w := (mem_Icc.mp (v (n-j+i) (by omega))).1
    omega
  intro i e j r a
  exact le_antisymm (le_of_not_gt fun h => b _ _ h (mem_range.mp e) a.symm)
    (le_of_not_gt fun h => b _ _ h (mem_range.mp r) a)

lemma warp_price_column (v : ∀ i < n, T^[i] x ∈ Icc H (4*H)) (q : T^[n] x < H)
    (l : T^[k] a = x) (b : CoutilPath C n x) :
    ∃ S : Finset ℕ, S.card = n ∧ S ⊆ Icc H (4*H) ∧ ∀ z ∈ S,
      (∃ i < n, T^[i+k] a = z) ∧ warpEnters H (T^[n] x) z ∧ CoutilVisit C (T^[n] x) z := by
  refine ⟨(range n).image (fun i => T^[i] x), ?_, ?_, ?_⟩
  · rw [card_image_of_injOn (warp_first_inj v q),card_range]
  · intro z g
    obtain ⟨i,h,rfl⟩ := mem_image.mp g
    exact v i (mem_range.mp h)
  intro z g
  obtain ⟨i,h,rfl⟩ := mem_image.mp g
  have f := mem_range.mp h
  have t : T^[n-i] (T^[i] x) = T^[n] x := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel f.le]
  refine ⟨⟨i,f,by rw [Function.iterate_add_apply,l]⟩,⟨q,n-i, by omega,t,?_⟩,
    ⟨n-i,t, CoutilPath.skip (by rwa [Nat.add_sub_of_le f.le])⟩⟩
  intro j u
  rw [← Function.iterate_add_apply]
  exact v _ (by omega)

end CollatzConjecture.Ceiling.FirstEntranceColumns

namespace CollatzConjecture.Ceiling.FirstEntranceColumns
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper JointGridLaw SquareRootClock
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

/-- Arbitrarily many starts in a single bounded-ratio first entrance
column. At every large threshold they themselves lie on the orbit of
one common visitor cheaper than H/K. All their arrivals are records for
any tilt C with C^n at least 1/2. -/
theorem warp_many_entrances (r : 0 < n) (s : 0 < K)
    (h : 0 ≤ C) (u : C ≤ 1) (w : 1/2 ≤ C^n) :
    ∃ k : ℕ, ∀ᶠ H : ℕ in atTop, ∃ (y a : ℕ) (S : Finset ℕ),
      11*H ≤ 20*y ∧ 5*y ≤ 3*H ∧ 0 < a ∧ K*a < H ∧
      S.card = n ∧ S ⊆ Icc H (4*H) ∧ ∀ z ∈ S,
      (∃ i < n, T^[i+k] a = z) ∧ warpEnters H y z ∧ CoutilVisit C y z := by
  obtain ⟨k,g,d⟩ := warp_large_lift K
  refine ⟨k,?_⟩
  filter_upwards [warp_tight_place n k,eventually_ge_atTop (10*2^n),
    eventually_gt_atTop 0] with H m b p
  obtain ⟨x,v,j,l,q⟩ := m
  have E := fun i f => v.span b l q (i:=i) f
  have A : x ≤ 4*H := (mem_Icc.mp (E 0 r)).2
  obtain ⟨a,c,f,e⟩ := warp_odd_cheap j g d A s
  obtain ⟨S,P⟩ := warp_price_column E (by omega) e (v.record h u w)
  exact ⟨_,a,S,l,q,c,f,P⟩

/-- A necessary lower bound for *any* reciprocal record constant.
Even when restricted to the indicated first entrances, a 1/n-bit
tilt forces the constant to be at least 11 n / 80. -/
theorem warp_record_constant (r : 0 < n) (h : 0 ≤ C) (u : C ≤ 1) (w : 1/2 ≤ C^n)
    (v : ∀ H y : ℕ, 0 < y → ∀ S : Finset ℕ, S ⊆ Icc H (4*H) →
      (∀ z ∈ S, warpEnters H y z ∧ CoutilVisit C y z) →
        (S.card:ℝ)*y ≤ X*(4*H)) :
    11*(n:ℝ) ≤ 80*X := by
  obtain ⟨k,b⟩ := warp_many_entrances r (by decide : 0 < 1) h u w
  obtain ⟨H,y,a,S,p,_,_,s,g,l,q⟩ := b.exists
  have t := v H y (by omega) S l (fun z e => (q z e).2)
  rw [g] at t
  have D : 11*(H:ℝ) ≤ 20*y := by exact_mod_cast p
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < H by exact_mod_cast (by omega : 0 < H))
  linarith only [t,mul_le_mul_of_nonneg_left D (Nat.cast_nonneg n)]

end CollatzConjecture.Ceiling.FirstEntranceColumns

namespace CollatzConjecture.Ceiling.FirstEntranceColumns
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper JointGridLaw SquareRootClock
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

/-- The untilted analogue of coutil_visit fails, even with one
common cheap predecessor and the first-entrance restriction. -/
theorem warp_no_uniform_column (s : 0 < K) (X : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∃ (y a : ℕ) (S : Finset ℕ),
      0 < y ∧ 0 < a ∧ K*a < H ∧ S ⊆ Icc H (4*H) ∧
      (∀ z ∈ S, (∃ i : ℕ, T^[i] a = z) ∧ warpEnters H y z ∧ CoutilVisit 1 y z) ∧
      X*(4*H) < (S.card:ℝ)*y := by
  obtain ⟨m,l⟩ := exists_nat_gt (80*X)
  let n := m+1
  obtain ⟨k,b⟩ := warp_many_entrances (by omega : 0 < n) s
    (by norm_num : (0:ℝ) ≤ 1) le_rfl (by norm_num)
  filter_upwards [b] with H f
  obtain ⟨y,a,S,p,_,r,t,g,u,v⟩ := f
  refine ⟨y,a,S,by omega,r,t,u,?_,?_⟩
  · intro z d
    obtain ⟨⟨i,_,e⟩,w⟩ := v z d
    exact ⟨⟨_,e⟩,w⟩
  rw [g]
  have D : 11*(H:ℝ) ≤ 20*y := by exact_mod_cast p
  have E : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have U : 80*X < 11*n := by
    unfold n
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  linarith only [mul_lt_mul_of_pos_right U E, mul_le_mul_of_nonneg_left D (Nat.cast_nonneg n)]

end CollatzConjecture.Ceiling.FirstEntranceColumns
