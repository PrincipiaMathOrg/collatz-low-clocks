import Collatz.Community.Ledger.SeparatedVisitorDates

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
How a common trit address forces the real visitor mark into a small list.

For Matthew Hart, Alfred Rossi and Anton Shakov in the contraction
and induction discussion. This is the deterministic, small-loss part
of section 2 of n-39fb2c7939. It also checks the effect of adding a
fresh real tail, uniformly for an explicit range of tail values.

A caller of n shortcut steps and visitor of m steps have the same r
odd departures and meet the same trit target. All suffix gains of
the caller are at most one. A first landing guarantees this property.
Assume r >= 12000, m <= 1.38r and n - r log2(3) <= ceil(r/1000).
Set s=n-m. By warp_real_small_loss we have s >= 2400. Complete the
real visitor offset by any tail X from 0 to 2^floor(s/150).
The leading s fractional bits of
  (interceptAt m z + 2^m X) / 3^r
lie on a list depending only on s. By warp_real_list_card the fraction
of cells on this list is at most 2^(1-3 floor(s/150)).

The proof is finite. It uses Intercept and parity identities of the
project and the fair binary count rare_150. No distribution hypothesis,
and no assertion of the real small-set theorem, the deep-loss count
or the full caller price estimate.
-/

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

/-- The first s bits on the circle of the real offset P/3^f
of a forward word. The input merely specifies the word. -/
def warpRealCell (s m z : ℕ) :=
  (2^s*interceptAt m z / 3^shortcutOddCount m z) % 2^s

lemma warp_cell_add (c : 0 < b) (p : a+b*x = y+b*(s*z)) :
    y/b % s = (x+a/b) % s := by
  have g : a/b+x = y/b+s*z := by
    simpa only [Nat.add_mul_div_left _ _ c] using congrArg (· / b) p
  rw [add_comm, g, Nat.add_mul_mod_self_left]

/-- At the same odd depth the excess binary length s fixes the
visitor's leading fractional bits up to the caller's own small offset. -/
theorem warp_cell_match (h : shortcutStep^[s+m] x = shortcutStep^[m] z)
    (b : shortcutOddCount (s+m) x = shortcutOddCount m z) :
    warpRealCell s m z =
      (x + interceptAt (s+m) x / 3^shortcutOddCount (s+m) x) % 2^s := by
  have p := intercept_sum (s+m) x
  rw [h, b, pow_add, mul_assoc, ← intercept_sum m z, mul_add,
    mul_left_comm (2^s) (3^shortcutOddCount m z)] at p
  rw [warpRealCell, b]
  exact warp_cell_add (by positivity) p

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

/-- No suffix has gain above one. -/
def warpLevelWord (n x : ℕ) :=
  ∀ i j : ℕ, i+j=n → 3^shortcutOddCount j (shortcutStep^[i] x) ≤ 2^j

lemma warpLevelWord.tail (a : warpLevelWord (n+1) x) :
    warpLevelWord n (shortcutStep x) := by
  intro i j w
  exact a (i+1) j (by omega)

lemma warp_level_step (x : ℕ) : 2*shortcutStep x = 3^(x%2)*x+x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with b|b
  · rw [b, pow_zero,one_mul,shortcutStep_of_mod_two_eq_zero b]
    omega
  rw [b,pow_one,shortcutStep_of_mod_two_eq_one b]
  omega

lemma warp_real_rec (n x : ℕ) :
    interceptAt (n+1) x = 2*interceptAt n (shortcutStep x) +
      3^shortcutOddCount n (shortcutStep x)*(x%2) := by
  apply Nat.add_right_cancel (m:=3^shortcutOddCount (n+1) x*x)
  rw [intercept_sum,Function.iterate_succ_apply,pow_succ',mul_assoc,← intercept_sum,
    mul_add,shortcutOddCount_succ_mod,pow_add]
  have z := warp_level_step x
  rw [mul_left_comm 2 (3^shortcutOddCount n (shortcutStep x)),z]
  ring

lemma warpLevelWord.small (a : warpLevelWord n x) : interceptAt n x ≤ n*2^n := by
  induction n generalizing x with
  | zero => simp [interceptAt,shortcutOddCount]
  | succ n ih =>
    have u : 3^shortcutOddCount n (shortcutStep x)*(x%2) ≤ 2^n := by
      simpa only [mul_one, Function.iterate_one] using Nat.mul_le_mul (a 1 n (by omega)) (show x%2 ≤ 1 by omega)
    rw [warp_real_rec,pow_succ']
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (ih a.tail)) u).trans (by nlinarith [Nat.zero_le (2^n)])

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

lemma warp_level_landing (v : DropsBelow H n x y) : warpLevelWord n x := by
  intro i j w
  rcases Nat.eq_zero_or_pos j with rfl|e
  · simp [shortcutOddCount]
  have z : y < shortcutStep^[i] x :=
    v.2.1.trans_le (v.2.2 i (by omega))
  have g : shortcutStep^[j] (shortcutStep^[i] x) = y := by
    rw [← Function.iterate_add_apply, Nat.add_comm, w]
    exact v.1
  have p := intercept_sum j (shortcutStep^[i] x)
  rw [g] at p
  apply le_of_mul_le_mul_right _ (z.trans_le' (Nat.zero_le y))
  exact le_trans ((Nat.le_add_left _ _).trans_eq p) (Nat.mul_le_mul_left _ z.le)

lemma warpLevelWord.prefix (p : warpLevelWord n x)
    (w : 2^n ≤ 2^d * 3^shortcutOddCount n x) (q : i ≤ n) :
    2^i ≤ 2^d * 3^shortcutOddCount i x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [shortcutOddCount_add,pow_add (3:ℕ),← mul_assoc,pow_add] at w
  exact le_of_mul_le_mul_right (w.trans (Nat.mul_le_mul_left _ (p i j rfl))) (by positivity)

lemma warpLevelWord.carry (p : warpLevelWord n x)
    (w : 2^n ≤ 2^d * 3^shortcutOddCount n x) :
    interceptAt n x / 3^shortcutOddCount n x ≤ n*2^d := by
  apply Nat.div_le_of_le_mul
  rw [mul_comm,mul_assoc]
  exact p.small.trans (Nat.mul_le_mul_left _ w)

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

/-- The window depends only on the lengths and loss budget.
It does not see either actual word or the target. -/
noncomputable def warpRealBase (s k : ℕ) :=
  (range (2^s)).filter fun u => 93*k < shortcutOddCount (150*k) u

noncomputable def warpRealWindow (s k D : ℕ) :=
  ((warpRealBase s k) ×ˢ (range (D+1))).image fun p => (p.1+p.2)%2^s

lemma warpLevelWord.odds (p : warpLevelWord n x) (q : 0 < k)
    (w : 2^n ≤ 2^d * 3^shortcutOddCount n x) (a : d ≤ 2*k) (t : 150*k ≤ n) :
    93*k < shortcutOddCount (150*k) x := by
  by_contra! h
  have v := p.prefix w t
  have b := v.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a)
    (Nat.pow_le_pow_right (by decide) h))
  rw [pow_mul,pow_mul,pow_mul,← mul_pow] at b
  exact (not_le_of_gt (pow_lt_pow_left₀ (by norm_num : (2:ℕ)^2 * 3^93 < 2^150)
    (by positivity) (by omega : k ≠ 0))) b

lemma warp_real_base (h : 150*k ≤ s) (p : 93*k < shortcutOddCount (150*k) x) :
    x%2^s ∈ warpRealBase s k := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  have g : Nat.ModEq (2^s) (x%2^s) x := Nat.mod_mod _ _
  have f := g.of_dvd (pow_dvd_pow 2 h)
  rw [← shortcutOddCount_mod_pow,f,shortcutOddCount_mod_pow]
  exact p

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

lemma warp_base_count (h : 150*k ≤ s) :
    ((warpRealBase s k).card:ℝ)*2^(6*k) ≤ 2^s := by
  have g : warpRealBase s k ⊆ range (2^(150*k)*2^(s-150*k)) := by
    rw [← pow_add,Nat.add_sub_of_le h]
    exact filter_subset _ _
  have f := rare_150 g (fun _ q => (mem_filter.mp q).2)
  push_cast at f
  rwa [← pow_add,Nat.add_sub_of_le h] at f

/-- At scale s the leading fractional cells cost at most the high
binary tail times the length of the carry interval. -/
theorem warp_real_window_card (h : 150*k ≤ s) (D : ℕ) :
    ((warpRealWindow s k D).card:ℝ)*2^(6*k) ≤ 2^s*((D:ℝ)+1) := by
  have t : (warpRealWindow s k D).card ≤ (warpRealBase s k).card*(D+1) := by
    apply card_image_le.trans
    rw [card_product,card_range]
  have z : ((warpRealWindow s k D).card:ℝ) ≤
      ((warpRealBase s k).card:ℝ)*(D+1:ℝ) := by exact_mod_cast t
  refine (mul_le_mul_of_nonneg_right z (by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (warp_base_count h) (by positivity)

/-- Use a common trit depth, with the caller s bits longer and
every suffix of the caller of gain at most one. -/
theorem warp_real_match (p : warpLevelWord (s+m) x)
    (b : shortcutOddCount (s+m) x = shortcutOddCount m z)
    (e : shortcutStep^[s+m] x = shortcutStep^[m] z)
    (w : 2^(s+m) ≤ 2^d * 3^shortcutOddCount (s+m) x)
    (q : 0 < k) (t : 150*k ≤ s) (a : d ≤ 2*k) :
    warpRealCell s m z ∈ warpRealWindow s k ((s+m)*2^d) := by
  have v := warp_real_base t (p.odds q w a (by omega))
  refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨v,
      mem_range.mpr (Nat.lt_succ_iff.mpr (p.carry w))⟩,?_⟩
  rw [warp_cell_match e b]
  exact Nat.mod_add_mod _ _ _

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

lemma warp_align_trits (h : Nat.ModEq q x y) : ∃ a b : ℕ, x+q*a=y+q*b := by
  refine ⟨y/q,x/q,?_⟩
  have g : x%q = y%q := h
  have v := Nat.mod_add_div x q
  rw [g] at v
  have w := Nat.mod_add_div y q
  omega

lemma warp_real_advance (s m z b : ℕ) :
    warpRealCell s m (z+2^m*b) = warpRealCell s m z := by
  rw [warpRealCell,warpRealCell,intercept_shift,shortcutOddCount_add_pow]

theorem warp_cell_congr (b : shortcutOddCount (s+m) x = shortcutOddCount m z)
    (e : Nat.ModEq (3^shortcutOddCount m z) (shortcutStep^[s+m] x)
      (shortcutStep^[m] z)) :
    warpRealCell s m z =
      (x + interceptAt (s+m) x / 3^shortcutOddCount (s+m) x) % 2^s := by
  obtain ⟨u,v,w⟩ := warp_align_trits e
  have f : shortcutStep^[s+m] (x+2^(s+m)*u) = shortcutStep^[m] (z+2^m*v) := by
    rw [shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul,b]
    exact w
  have g : shortcutOddCount (s+m) (x+2^(s+m)*u) =
      shortcutOddCount m (z+2^m*v) := by
    rw [shortcutOddCount_add_pow,shortcutOddCount_add_pow,b]
  rw [← warp_real_advance s m z v,warp_cell_match f g,intercept_shift,
      shortcutOddCount_add_pow,add_right_comm,pow_add,mul_assoc,
      Nat.add_mul_mod_self_left]

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

lemma warp_address_self (m z : ℕ) : warpAddress m z (shortcutStep^[m] z) := by
  rw [warpAddress,← intercept_sum]
  exact Nat.add_mul_mod_self_left _ _ _

/-- A common trit address suffices. The two words need not be
given on the particular lifts that end at the same integer. -/
theorem warp_real_trits (p : warpLevelWord (s+m) x)
    (b : shortcutOddCount (s+m) x = shortcutOddCount m z)
    (u : warpAddress (s+m) x y) (v : warpAddress m z y)
    (w : 2^(s+m) ≤ 2^d * 3^shortcutOddCount (s+m) x)
    (q : 0 < k) (t : 150*k ≤ s) (a : d ≤ 2*k) (l : (s+m)*2^d ≤ D) :
    warpRealCell s m z ∈ warpRealWindow s k D := by
  have g := warp_address_const (warp_address_self (s+m) x) u
  rw [b] at g
  have e := g.trans (warp_address_const v (warp_address_self m z))
  have o := warp_real_base t (p.odds q w a (by omega))
  refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨o,
      mem_range.mpr (Nat.lt_succ_iff.mpr ((p.carry w).trans l))⟩,?_⟩
  rw [warp_cell_congr b e]
  exact Nat.mod_add_mod _ _ _

/-- One list for every target, word length and compatible word at
the indicated scale. -/
noncomputable def warpRealList (s : ℕ) :=
  warpRealWindow s (s/150) (2^(3*(s/150)))

theorem warp_real_list_card (s : ℕ) :
    ((warpRealList s).card:ℝ)*2^(3*(s/150)) ≤ 2*2^s := by
  let k := s/150
  have f := warp_real_window_card (s:=s) (k:=k) (by unfold k; omega) (2^(3*k))
  push_cast at f
  rw [show 6*k=3*k+3*k by omega,pow_add,← mul_assoc] at f
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(3*k))
  have j : (1:ℝ) ≤ 2^(3*k) := one_le_pow₀ (by norm_num)
  exact f.trans (by nlinarith [mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ (2:ℝ)^s)])

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

lemma warp_real_large (h : 16 ≤ k) : 1500*(k+1) ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => norm_num
  | succ k h ih => rw [pow_succ]; omega

theorem warp_real_list_mem (p : warpLevelWord (s+m) x)
    (b : shortcutOddCount (s+m) x = shortcutOddCount m z)
    (u : warpAddress (s+m) x y) (v : warpAddress m z y)
    (w : 2^(s+m) ≤ 2^d * 3^shortcutOddCount (s+m) x)
    (t : 2400 ≤ s) (a : d ≤ s/200+1) (l : s+m ≤ 10*s) :
    warpRealCell s m z ∈ warpRealList s := by
  let k := s/150
  have g : 16 ≤ k := by unfold k; omega
  have e : d ≤ 2*k := by unfold k; omega
  refine warp_real_trits p b u v w (k:=k) (by omega) (by unfold k; omega) e ?_
  have j := warp_real_large g
  have r : s+m ≤ 2^k := by unfold k at *; omega
  exact (Nat.mul_le_mul r (Nat.pow_le_pow_right (by decide : 0 < 2) e)).trans_eq
    (by rw [← pow_add]; congr 1; omega)

lemma warp_level_count (p : warpLevelWord n x) :
    79*shortcutOddCount n x ≤ 50*n := by
  have r : 3^shortcutOddCount n x ≤ 2^n := p 0 n (Nat.zero_add _)
  have q : (2:ℕ)^(79*shortcutOddCount n x) ≤ 2^(50*n) := by
    rw [pow_mul,mul_comm 50 n,pow_mul]
    refine le_trans (Nat.pow_le_pow_left (by norm_num : (2:ℕ)^79 ≤ 3^50) _) ?_
    rw [← pow_mul,mul_comm 50,pow_mul]
    exact Nat.pow_le_pow_left r _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp q

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

/-- Continue the real mark of this visitor with the indicated
nonnegative real tail. -/
noncomputable def warpRealTail (m z : ℕ) (X : ℝ) :=
  (interceptAt m z + (2:ℝ)^m * X)/3^shortcutOddCount m z

lemma warp_div_floor (p : 0 < b) (a : ℕ) :
    ⌊(a:ℝ)/b⌋₊ = a/b := by
  rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  exact_mod_cast (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (a/b))

lemma warp_floor_carry (u : 0 ≤ X) (v : 0 ≤ Y) (q : Y ≤ (D:ℝ)) :
    ∃ b ≤ D, ⌊X+Y⌋₊ = ⌊X⌋₊ + b := by
  have a : ⌊X⌋₊ ≤ ⌊X+Y⌋₊ := Nat.floor_mono (by linarith)
  have f : ⌊X+Y⌋₊ ≤ ⌊X⌋₊ + D := by
    refine (Nat.floor_mono (add_le_add_right q X)).trans_eq ?_
    exact Nat.floor_add_natCast u _
  exact ⟨_,Nat.sub_le_iff_le_add'.mpr f,(Nat.add_sub_of_le a).symm⟩

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

lemma warp_tail_round (p : 0 ≤ X) (c : X ≤ 2^k)
    (w : 2^(s+m) ≤ 2^d * 3^shortcutOddCount m z) :
    ∃ b ≤ 2^(d+k), ⌊(2:ℝ)^s * warpRealTail m z X⌋₊ % 2^s =
      (warpRealCell s m z + b) % 2^s := by
  let r := shortcutOddCount m z
  have q : (2:ℝ)^(s+m)*X / 3^r ≤ ↑((2:ℕ)^(d+k)) := by
    have e : (2:ℝ)^(s+m) ≤ 2^d * 3^r := by exact_mod_cast w
    rw [div_le_iff₀ (by positivity)]
    push_cast
    refine (mul_le_mul e c p (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  obtain ⟨b,h,g⟩ := warp_floor_carry
    (by positivity : 0 ≤ (↑((2:ℕ)^s * interceptAt m z) : ℝ) / ↑((3:ℕ)^r))
    (by positivity) q
  rw [warp_div_floor (by positivity)] at g
  push_cast at g
  refine ⟨b,h,?_⟩
  rw [warpRealCell,Nat.mod_add_mod, warpRealTail, ← mul_div_assoc, mul_add,
    add_div,← mul_assoc,← pow_add]
  exact congrArg (· % 2^s) g

lemma warp_window_extend (f : a ∈ warpRealWindow s k U)
    (l : b ≤ V) (q : U+V ≤ D) :
    (a+b)%2^s ∈ warpRealWindow s k D := by
  obtain ⟨⟨u,i⟩,p,rfl⟩ := mem_image.mp f
  obtain ⟨x,h⟩ := mem_product.mp p
  have i₀ : i < U+1 := mem_range.mp h
  refine mem_image.mpr ⟨(u,i+b),mem_product.mpr ⟨x,mem_range.mpr (by dsimp; omega)⟩,?_⟩
  change (u+(i+b))%2^s=((u+i)%2^s+b)%2^s
  rw [Nat.mod_add_mod,add_assoc]

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

/-- Even after an arbitrary continuation in the given real range,
the same explicit s-bit list works for all compatible addresses. -/
theorem warp_real_tail_mem (p : warpLevelWord (s+m) x)
    (b : shortcutOddCount (s+m) x = shortcutOddCount m z)
    (u : warpAddress (s+m) x y) (v : warpAddress m z y)
    (w : 2^(s+m) ≤ 2^d * 3^shortcutOddCount (s+m) x)
    (t : 2400 ≤ s) (a : d ≤ s/200+1) (l : s+m ≤ 10*s)
    (h : 0 ≤ X) (c : X ≤ 2^(s/150)) :
    ⌊(2:ℝ)^s * warpRealTail m z X⌋₊ % 2^s ∈ warpRealList s := by
  let k := s/150
  have g : 16 ≤ k := by unfold k; omega
  have e : d ≤ k := by unfold k; omega
  have j := warp_real_large g
  have r : s+m ≤ 2^k := by unfold k at *; omega
  have f : (s+m)*2^d ≤ 2^(2*k) :=
    (Nat.mul_le_mul r (Nat.pow_le_pow_right (by decide : 0 < 2) e)).trans_eq
      (by rw [← pow_add]; congr 1; omega)
  have o := warp_real_trits p b u v w (k:=k) (by omega) (by unfold k; omega) (by omega) f
  rw [b] at w
  obtain ⟨i,q,z⟩ := warp_tail_round h c w
  rw [z]
  have r' := q.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by change d+k ≤ 2*k; omega : d+s/150 ≤ 2*k))
  refine warp_window_extend o r' ?_
  rw [← two_mul,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  change 2*k+1 ≤ 3*k
  omega

end CollatzConjecture.Ceiling.RealAddressWindow

namespace CollatzConjecture.Ceiling.RealAddressWindow
open Finset Filter Topology InvariantDensity TaoDensity SeparatedVisitorDates JointGridLaw PassageCount SquareRootClock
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

/-- The small-loss alternative at a common odd depth r. The
visitor has length at most 1.38r. The caller loses at most ceil(r / 1000)
bits and has no suffix of positive log gain. A single trit address,
of the actual integer or any lift, puts the continued real visitor
mark on a list costing at most 2^(1-3 floor(s/150)) of the s-bit cells. -/
theorem warp_real_small_loss (p : warpLevelWord n x)
    (b : shortcutOddCount n x = r) (g : shortcutOddCount m z = r)
    (u : warpAddress n x y) (v : warpAddress m z y)
    (w : 2^n ≤ 2^((r+999)/1000) * 3^r)
    (a : 12000 ≤ r) (l : 50*m ≤ 69*r)
    (h : 0 ≤ X) (c : X ≤ 2^((n-m)/150)) :
    2400 ≤ n-m ∧
    ⌊(2:ℝ)^(n-m) * warpRealTail m z X⌋₊ % 2^(n-m) ∈ warpRealList (n-m) := by
  have t := warp_level_count p
  have s : m ≤ n := by omega
  have f : n-m+m = n := Nat.sub_add_cancel s
  refine ⟨by omega,warp_real_tail_mem (x:=x) (y:=y) (d:=(r+999)/1000)
    (by rwa [f]) (by rw [f,b,g]) (by rwa [f]) v
    (by rwa [f,b]) (by omega) (by omega) (by omega) h c⟩

/-- In particular, an actual landing and a visitor word passing
the finite trit test suffice. -/
theorem warp_real_landing (p : DropsBelow H n x y)
    (b : shortcutOddCount n x = r) (g : shortcutOddCount m z = r)
    (v : warpAddress m z y) (w : 2^n ≤ 2^((r+999)/1000) * 3^r)
    (a : 12000 ≤ r) (l : 50*m ≤ 69*r)
    (h : 0 ≤ X) (c : X ≤ 2^((n-m)/150)) :
    ⌊(2:ℝ)^(n-m) * warpRealTail m z X⌋₊ % 2^(n-m) ∈ warpRealList (n-m) := by
  have t : warpAddress n x y := by
    have e : shortcutStep^[n] x = y := p.1
    rw [← e]
    exact warp_address_self n x
  exact (warp_real_small_loss (warp_level_landing p) b g t v w a l h c).2

end CollatzConjecture.Ceiling.RealAddressWindow
