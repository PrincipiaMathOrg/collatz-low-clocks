import Collatz.Community.Ledger.FirstExitRestartLoss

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
Two disjoint parity windows for one inverse fibre.

This is the finite observation in n-18850a5dd9, following the
community two-block question raised by DreamingOfClouds.
The proof is in natural numbers, without inverse mixing hypotheses.

Write J for the odd-input count on the positive shortcut.
Fix a common endpoint and total count at time m+r. Suppose
  2^u <= 3^J_u * 2^m * K for u < m+r
  2^u <= 3^J_u           for u < m.
At time zero and again at time m observe the low bits there.
The first m bits of the start determine all but (m+r)*K+1 choices.
After skipping those letters the next l bits still determine
all but (m+1)*(r*K+1) choices, for fixed J_m=j and 3^j <= 2^l.

If the two windows together have m+n+i positions, with a ones
through m+n and b more through i further steps, their two separate
residue counts have product at most choose(m+n,a)*choose(i,b).
No independence assertion is needed. Theorem warp_two_window_bound
gives the resulting square bound. Theorem warp_two_window_full
removes the observation at date m of the count j, given 3^m <= 2^(n+i).

The asymptotic two-block calculation and its inputs are separate.
This does not prove a global tree count or either Collatz step.
-/

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

/-- An upper bound for 2^i / 3^J at each departure, in integers. -/
def warpFence (n B x : ℕ) :=
  ∀ i < n, 2^i ≤ 3^shortcutOddCount i x * B

lemma warp_fence_short (g : warpFence n k x) (h : m ≤ n) : warpFence m k x :=
  fun i a => g i (a.trans_le h)

lemma warp_fence_rise (g : warpFence n k x) :
    2^n*T^[n] x ≤ 3^shortcutOddCount n x*(x+n*k) := by
  induction n with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
    have w := ih (warp_fence_short g (Nat.le_succ n))
    have v := g n (Nat.lt_succ_self n)
    rw [Function.iterate_succ_apply',shortcutOddCount_succ_last]
    change 2^(n+1)*T (T^[n] x) ≤ 3^(shortcutOddCount n x+T^[n] x%2)*(x+(n+1)*k)
    rw [pow_succ,pow_add,mul_assoc]
    rcases Nat.even_or_odd (T^[n] x) with h|h
    · rw [Nat.even_iff.mp h,pow_zero,mul_one]
      have e : 2*T (T^[n] x)=T^[n] x := by
        obtain ⟨i,u⟩ := h
        rw [u,← two_mul,T_even]
      rw [e]
      exact w.trans (by gcongr; omega)
    rw [Nat.odd_iff.mp h,pow_one,T_odd h]
    calc
      _ = 3*(2^n*T^[n] x)+2^n := by ring
      _ ≤ 3*(3^shortcutOddCount n x*(x+n*k))+3^shortcutOddCount n x*k :=
        Nat.add_le_add (Nat.mul_le_mul_left _ w) v
      _ ≤ _ := by nlinarith only [Nat.zero_le (3^shortcutOddCount n x*k)]

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

/-- An inverse segment ending at y with q odd letters. -/
def warpSite (n q y k x : ℕ) :=
  T^[n] x = y ∧ shortcutOddCount n x = q ∧ warpFence n k x

lemma warpSite.span (h : warpSite n q y k x) (g : warpSite n q y k z) :
    x ≤ z+n*k := by
  have v : 3^shortcutOddCount n x*x ≤ 2^n*T^[n] x := by
    rw [← shortcutSlope_eq_three_pow]
    exact shortcutSlope_mul_le_shortcutIterate _ _
  have u := warp_fence_rise g.2.2
  rw [h.1,h.2.1] at v
  rw [g.1,g.2.1] at u
  exact Nat.le_of_mul_le_mul_left (v.trans u) (by positivity)

lemma warp_small_diam (h : ∀ x ∈ S, ∀ z ∈ S, x ≤ z+M) :
    S.card ≤ M+1 := by
  by_cases p : S.Nonempty
  · have w : S ⊆ Icc (S.min' p) (S.min' p+M) :=
      fun x e => mem_Icc.mpr ⟨min'_le _ _ e,h x e _ (min'_mem _ _)⟩
    apply (card_le_card w).trans
    rw [Nat.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp p]

lemma warp_sites (p : ∀ x ∈ S, warpSite n q y k x) :
    S.card ≤ n*k+1 :=
  warp_small_diam (fun x u z v => (p x u).span (p z v))

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

lemma warp_diam_class (g : 0 < K) (h : ∀ x ∈ S, ∀ z ∈ S, x ≤ z+M*K)
    (w : ∀ x ∈ S, x%K=u) : S.card ≤ M+1 := by
  let f := fun x => x/K
  have a : Set.InjOn f (↑S : Set ℕ) := by
    intro x p z r e
    change x/K=z/K at e
    have i := Nat.mod_add_div x K
    rw [w x p,e,← w z r,Nat.mod_add_div] at i
    exact i.symm
  rw [← card_image_of_injOn a]
  apply warp_small_diam
  intro i p j r
  obtain ⟨x,b,rfl⟩ := mem_image.mp p
  obtain ⟨z,d,rfl⟩ := mem_image.mp r
  have y : x/K ≤ (z+M*K)/K := Nat.div_le_div_right (h x b z d)
  rw [Nat.add_mul_div_right _ _ g] at y
  exact y

lemma warp_site_fiber (h : ∀ x ∈ S, warpSite n q y (2^m*K) x) (u : ℕ) :
    (S.filter fun x => x%2^m=u).card ≤ n*K+1 := by
  refine warp_diam_class (u:=u) (by positivity : 0 < 2^m) ?_ ?_
  · intro x p z r
    rw [mul_assoc,mul_comm K]
    exact (h _ (mem_filter.mp p).1).span (h _ (mem_filter.mp r).1)
  · exact fun _ e => (mem_filter.mp e).2

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

/-- A window of m initial parity letters determines a binary
residue. K allows extension to a higher record after the first hit. -/
theorem warp_observe (h : ∀ x ∈ S, warpSite n q y (2^m*K) x) :
    S.card ≤ (n*K+1)*(S.image fun x => x%2^m).card := by
  apply card_le_mul_card_image_of_maps_to (f:=fun x => x%2^m)
  · exact fun _ u => mem_image_of_mem _ u
  · exact fun b _ => warp_site_fiber h b

lemma warp_observe_binomial (e : ∀ x ∈ S, shortcutOddCount m x = j) :
    (S.image fun x => x%2^m).card ≤ m.choose j := by
  have g := chino_card m j 1
  rw [mul_one,one_mul] at g
  rw [← g]
  apply card_le_card
  intro z a
  obtain ⟨x,b,rfl⟩ := mem_image.mp a
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    by rw [shortcutOddCount_mod_pow,e _ b]⟩

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

lemma warp_shift_count (x i m : ℕ) :
    shortcutOddCount (m+i) x =
      shortcutOddCount m x+shortcutOddCount i (T^[m] x) := shortcutOddCount_add ..

lemma warp_shift_fence (g : warpFence (m+r) (2^m*K) x)
    (b : 3^shortcutOddCount m x ≤ 2^l) :
    warpFence r (2^l*K) (T^[m] x) := by
  intro i p
  have q := g (m+i) (by omega)
  rw [warp_shift_count,pow_add,pow_add] at q
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  calc
    _ ≤ _ := q
    _ ≤ 2^l*3^shortcutOddCount i (T^[m] x)*(2^m*K) := by gcongr
    _ = _ := by ring

lemma warp_shift_site (p : warpSite (m+r) q y (2^m*K) x)
    (a : shortcutOddCount m x = j) (b : 3^j ≤ 2^l) :
    warpSite r (q-j) y (2^l*K) (T^[m] x) := by
  refine ⟨?_,?_,warp_shift_fence p.2.2 (by rwa [a])⟩
  · rw [← Function.iterate_add_apply,Nat.add_comm]
    exact p.1
  · have g := p.2.1
    rw [warp_shift_count,a] at g
    omega

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

lemma warp_to_mid (h : ∀ x ∈ S, warpFence m 1 x)
    (a : ∀ x ∈ S, shortcutOddCount m x = j) :
    S.card ≤ (m+1)*(S.image (T^[m])).card := by
  apply card_le_mul_card_image_of_maps_to (f:=T^[m])
  · exact fun _ u => mem_image_of_mem _ u
  intro b _
  simpa only [Nat.mul_one] using (warp_sites (S:=S.filter fun x => T^[m] x=b) (n:=m) (k:=1) (q:=j) (y:=b) (fun x z =>
    ⟨(mem_filter.mp z).2,a x (mem_filter.mp z).1,h x (mem_filter.mp z).1⟩))

/-- Either of two disjoint observations controls the same set. No
direct information about the first parity word is needed in the
second inequality beyond its odd count and the prefix bound. -/
theorem warp_two_observations
    (p : ∀ x ∈ S, warpSite (m+r) q y (2^m*K) x)
    (h : ∀ x ∈ S, warpFence m 1 x)
    (a : ∀ x ∈ S, shortcutOddCount m x = j) (b : 3^j ≤ 2^l) :
    S.card ≤ ((m+r)*K+1)*(S.image fun x => x%2^m).card ∧
    S.card ≤ (m+1)*(r*K+1)*(S.image fun x => T^[m] x%2^l).card := by
  refine ⟨warp_observe p,?_⟩
  have g : ∀ x ∈ S.image (T^[m]), warpSite r (q-j) y (2^l*K) x := by
    intro x e
    obtain ⟨z,u,rfl⟩ := mem_image.mp e
    exact warp_shift_site (p z u) (a z u) b
  have u := (warp_to_mid h a).trans (Nat.mul_le_mul_left _ (warp_observe g))
  rw [image_image,← mul_assoc] at u
  exact u

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

lemma warp_low_iterate (x m r : ℕ) :
    T^[m] (x%2^(m+r)) % 2^r = T^[m] x % 2^r := by
  let z := x%2^(m+r)
  have e : x = z+2^m*(2^r*(x/2^(m+r))) := by
    rw [← mul_assoc,← pow_add]
    exact (Nat.mod_add_div _ _).symm
  have b := congrArg (fun y => T^[m] y % 2^r) e
  change T^[m] x % 2^r = shortcutStep^[m] (z+2^m*(2^r*(x/2^(m+r))))%2^r at b
  rw [shortcutIterate_add_two_pow_mul,mul_left_comm,Nat.add_mul_mod_self_left] at b
  exact b.symm

lemma warp_split_unique (p : x < 2^(m+r)) (q : y < 2^(m+r))
    (h : x%2^m=y%2^m) (u : T^[m] x % 2^r=T^[m] y % 2^r) : x=y := by
  let z := x%2^m
  have a : x = z+2^m*(x/2^m) := (Nat.mod_add_div _ _).symm
  have b : y = z+2^m*(y/2^m) := by unfold z; rw [h,Nat.mod_add_div]
  have e : Nat.ModEq (2^r) (shortcutStep^[m] (z+2^m*(x/2^m)))
      (shortcutStep^[m] (z+2^m*(y/2^m))) := by rw [← a,← b]; exact u
  rw [shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul] at e
  have c := ((show Nat.Coprime 2 3 by decide).pow_left r).pow_right (shortcutOddCount m z)
  have d : x/2^m = y/2^m := ((Nat.ModEq.add_left_cancel' _ e).cancel_left_of_coprime c)
    |>.eq_of_lt_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [mul_comm,← pow_add]; exact p)) ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [mul_comm,← pow_add]; exact q))
  exact a.trans ((congrArg (fun v => z+2^m*v) d).trans b.symm)

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

lemma warp_split_image (S : Finset ℕ) (m r : ℕ) :
    (S.image fun x => x%2^(m+r)).card ≤
      (S.image fun x => x%2^m).card * (S.image fun x => T^[m] x%2^r).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x%2^m,T^[m] x%2^r))
  · intro x p
    obtain ⟨z,u,rfl⟩ := mem_image.mp p
    exact mem_product.mpr ⟨mem_image.mpr ⟨z,u,(Nat.mod_mod_of_dvd _
      (pow_dvd_pow _ (Nat.le_add_right m r))).symm⟩,
      mem_image.mpr ⟨z,u,(warp_low_iterate z m r).symm⟩⟩
  intro x p y q e
  obtain ⟨z,_,rfl⟩ := mem_image.mp p
  obtain ⟨w,_,rfl⟩ := mem_image.mp q
  exact warp_split_unique (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
    (congrArg Prod.fst e) (congrArg Prod.snd e)

lemma warp_combine_choices (m n a b : ℕ) :
    m.choose a * n.choose b ≤ (m+n).choose (a+b) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f:=fun ij : ℕ×ℕ => m.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (a,b) ∈ antidiagonal (a+b) from mem_antidiagonal.mpr rfl)

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

lemma warp_late_binomial (e : ∀ x ∈ S, shortcutOddCount l (T^[m] x) = b) :
    (S.image fun x => T^[m] x%2^l).card ≤ l.choose b := by
  have p := warp_observe_binomial (S:=S.image (T^[m])) (j:=b) (m:=l) (by
    intro x h
    obtain ⟨z,u,rfl⟩ := mem_image.mp h
    exact e _ u)
  rw [image_image] at p
  exact p

/-- Two disjoint windows fit in two prescribed blocks. The first
window ends inside the first block, the second crosses the join. -/
lemma warp_word_product
    (a₀ : ∀ x ∈ S, shortcutOddCount m x = j)
    (a₁ : ∀ x ∈ S, shortcutOddCount (m+n) x = a)
    (a₂ : ∀ x ∈ S, shortcutOddCount i (T^[m+n] x) = b) :
    (S.image fun x => x%2^m).card * (S.image fun x => T^[m] x%2^(n+i)).card ≤
      (m+n).choose a * i.choose b := by
  have d : ∀ x ∈ S, shortcutOddCount n (T^[m] x) = a-j := by
    intro x p
    have h := a₁ x p
    rw [warp_shift_count,a₀ x p] at h
    omega
  by_cases h : S.Nonempty
  · obtain ⟨z,p⟩ := h
    have u := a₁ z p
    rw [warp_shift_count,a₀ z p,d z p] at u
    have g := warp_split_image (S.image (T^[m])) n i
    rw [image_image,image_image,image_image] at g
    simp only [Function.comp_def,← Function.iterate_add_apply,Nat.add_comm n m] at g
    have k := g.trans (Nat.mul_le_mul (warp_late_binomial d) (warp_late_binomial a₂))
    refine (Nat.mul_le_mul (warp_observe_binomial a₀) k).trans ?_
    rw [← mul_assoc]
    have c := warp_combine_choices m n j (a-j)
    rw [u] at c
    exact Nat.mul_le_mul_right _ c
  · simp [not_nonempty_iff_eq_empty.mp h]

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

/-- Exact two-window bound. With K bounded this costs a polynomial
times the square root of the number of admissible initial words.
Typically n+i ≤ r. The bound also holds when the second word
is prescribed beyond the common endpoint. -/
theorem warp_two_window_bound
    (p : ∀ x ∈ S, warpSite (m+r) q y (2^m*K) x)
    (h : ∀ x ∈ S, warpFence m 1 x)
    (a₀ : ∀ x ∈ S, shortcutOddCount m x = j)
    (a₁ : ∀ x ∈ S, shortcutOddCount (m+n) x = a)
    (a₂ : ∀ x ∈ S, shortcutOddCount i (T^[m+n] x) = b)
    (w : 3^j ≤ 2^(n+i)) :
    S.card^2 ≤ (((m+r)*K+1)*((m+1)*(r*K+1)))*((m+n).choose a*i.choose b) := by
  obtain ⟨u,v⟩ := warp_two_observations p h a₀ w
  rw [sq]
  apply (Nat.mul_le_mul u v).trans
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (warp_word_product a₀ a₁ a₂)

end CollatzConjecture.Ceiling.TwoWindowSiteCount

namespace CollatzConjecture.Ceiling.TwoWindowSiteCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitRestartLoss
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

/-- No prescribed intermediate count. Valid for arbitrary sets and
all arrangements of the letters in both prescribed blocks. -/
theorem warp_two_window_full
    (p : ∀ x ∈ S, warpSite (m+r) q y (2^m*K) x)
    (h : ∀ x ∈ S, warpFence m 1 x)
    (a₁ : ∀ x ∈ S, shortcutOddCount (m+n) x = a)
    (a₂ : ∀ x ∈ S, shortcutOddCount i (T^[m+n] x) = b)
    (w : 3^m ≤ 2^(n+i)) :
    S.card^2 ≤ (m+1)^2 * ((((m+r)*K+1)*((m+1)*(r*K+1)))*((m+n).choose a*i.choose b)) := by
  let f := fun j => (S.filter fun x => shortcutOddCount m x = j).card
  obtain ⟨j,u,v⟩ := exists_max_image (range (m+1)) f (by simp)
  have g : S.card ≤ f j*(range (m+1)).card := by
    apply card_le_mul_card_image_of_maps_to (f:=shortcutOddCount m)
    · exact fun x _ => mem_range.mpr (Nat.lt_succ_iff.mpr (shortcutOddCount_le m x))
    exact v
  rw [card_range,mul_comm] at g
  apply (Nat.pow_le_pow_left g 2).trans
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  exact warp_two_window_bound (S:=S.filter fun x => shortcutOddCount m x = j) (j:=j)
    (fun x z => p x (mem_filter.mp z).1) (fun x z => h x (mem_filter.mp z).1)
    (fun _ z => (mem_filter.mp z).2)
    (fun x z => a₁ x (mem_filter.mp z).1) (fun x z => a₂ x (mem_filter.mp z).1)
    ((Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_lt_succ (mem_range.mp u))).trans w)

end CollatzConjecture.Ceiling.TwoWindowSiteCount
