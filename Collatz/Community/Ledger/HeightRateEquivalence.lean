import Collatz.Community.Ledger.LeastFailurePeak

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
# A power saving at all ceilings is equivalent to a polynomial height bound

The unlimited-depth rate equivalence in n-dcd4518e54. Use
GauzeRate f for f(N)^k N <= C with some positive integer k
and a uniform constant for N >= 64. Use GauzeHeight for
the existence of positive integers a,b bounding every ordinary
iterate from every positive start x by b*x^a.

For either choice, departures only (false) or all labels
except 4 (true), the following are equivalent.

* A power saving for the largest share P/N.
* A power saving for the square sum divided by N^2.
* GauzeHeight, plus NoNontrivialCycle for the full version.

See gauze_equivalence and gauze_mirror. The proof of
gauze_rate_of_height uses the least bad start at the ceiling.
The reverse implication bounds the ceiling at which any
given start can fail. The constants do not depend on the
start. No polynomial height bound is assumed to be known.
-/

namespace CollatzConjecture.Ceiling.HeightRateEquivalence
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance EntrancePeakBounds LeastFailurePeak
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

variable {full : Bool}

def GauzeLeast (full : Bool) (N r : ℕ) :=
  0 < r ∧ r ≤ N ∧ ¬SilesiaGood full N r ∧
  ∀ y, 0 < y → y < r → SilesiaGood full N y

lemma gauze_first (a : 4 ≤ N) (full : Bool) : ∃ r, GauzeLeast full N r := by
  obtain ⟨x,u,q⟩ := silesia_exit a
  have g : ∃ z, 0 < z ∧ ¬SilesiaGood full N z :=
    ⟨x,(mem_Icc.mp u).1,fun v => q v.1⟩
  have b := Nat.find_spec g
  refine ⟨Nat.find g,b.1,(Nat.find_min' g (m:=x) ⟨(mem_Icc.mp u).1,
    fun v => q v.1⟩).trans (mem_Icc.mp u).2,b.2,fun y p d => ?_⟩
  exact Classical.byContradiction fun c => Nat.find_min g d ⟨p,c⟩

noncomputable def gauzePeak (full : Bool) (N : ℕ) := silesiaPeak full N / N

noncomputable def gauzeSquare (full : Bool) (N : ℕ) := ginghamSum N N (silesiaSites full N) / N^2

lemma gauze_nonneg (full : Bool) (N : ℕ) : 0 ≤ gauzePeak full N :=
  div_nonneg (silesia_nonneg ..) (Nat.cast_nonneg _)

lemma gauze_square (full : Bool) (N : ℕ) :
    gauzePeak full N ^ 2 ≤ gauzeSquare full N ∧ gauzeSquare full N ≤ gauzePeak full N := by
  obtain ⟨p,q⟩ := silesia_square N full
  rw [gauzePeak,gauzeSquare,div_pow]
  refine ⟨div_le_div_of_nonneg_right p (by positivity),?_⟩
  by_cases a : N = 0
  · simp [a]
  rw [sq]
  exact (div_le_div_of_nonneg_right q (by positivity : 0 ≤ (N:ℝ)*N)).trans_eq
    (mul_div_mul_right _ _ (by positivity))

end CollatzConjecture.Ceiling.HeightRateEquivalence

namespace CollatzConjecture.Ceiling.HeightRateEquivalence
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance EntrancePeakBounds LeastFailurePeak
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

variable {full : Bool}

lemma gauze_high :
    ∃ B : ℝ, 0 < B ∧ ∀ N r : ℕ, 64 ≤ N → ∀ full : Bool, GauzeLeast full N r →
      gauzePeak full N ^ 70 * r ≤ B := by
  obtain ⟨B,p,b⟩ := saxony_upper
  refine ⟨B,p,fun N r a full g => ?_⟩
  have v : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  rw [gauzePeak,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact b r N g.2.1 full g.2.2.2

lemma gauze_low :
    ∃ B : ℝ, 0 < B ∧ ∀ N x : ℕ, 64 ≤ N → 0 < x → ∀ full : Bool, ¬SilesiaGood full N x →
      1 ≤ B*(x:ℝ)^101*gauzePeak full N := by
  obtain ⟨B,p,b⟩ := jersey_lower
  refine ⟨B,p,fun N x a h full g => ?_⟩
  have v : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  rw [gauzePeak,← mul_div_assoc,le_div_iff₀ v,one_mul]
  exact b x N h a full g

/-- Some fixed power saving, with an integer reciprocal exponent. -/
def GauzeRate (F : ℕ → ℝ) :=
  ∃ k : ℕ, 0 < k ∧ ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 64 ≤ N → F N ^ k * N ≤ B

def GauzeHeight :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ x : ℕ, 0 < x → Stays (b*x^a) x

lemma gauze_rate_of_square (p : GauzeRate (gauzeSquare full)) :
    GauzeRate (gauzePeak full) := by
  obtain ⟨k,d,B,h,g⟩ := p
  refine ⟨2*k,by omega,B,h,fun N a => ?_⟩
  rw [pow_mul]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) (gauze_square full N).1 k) (Nat.cast_nonneg _)).trans (g N a)

lemma gauze_square_of_rate (p : GauzeRate (gauzePeak full)) :
    GauzeRate (gauzeSquare full) := by
  obtain ⟨k,d,B,h,g⟩ := p
  refine ⟨k,d,B,h,fun N a => ?_⟩
  obtain ⟨u,v⟩ := gauze_square full N
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((sq_nonneg _).trans u) v k) (Nat.cast_nonneg _)).trans (g N a)

end CollatzConjecture.Ceiling.HeightRateEquivalence

namespace CollatzConjecture.Ceiling.HeightRateEquivalence
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance EntrancePeakBounds LeastFailurePeak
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

variable {full : Bool}

lemma gauze_good_height (p : 0 < x) (g : Stays H x) (t : H ≤ N)
    (u : full = true → NoNontrivialCycle) : SilesiaGood full N x :=
  ⟨fun i => (g i).trans t,fun d => by
    obtain ⟨i,m,e,o⟩ := exists_periodic_of_bounded g
    have f := u d _ _ (iterate_collatzStep_pos p i) e o
    rcases f with w|w|w
    · exact ⟨i,w⟩
    · exact ⟨1+i,by rw [Function.iterate_add_apply,w];decide⟩
    exact ⟨2+i,by rw [Function.iterate_add_apply,w];decide⟩⟩

theorem gauze_rate_of_height (p : GauzeHeight) (c : full = true → NoNontrivialCycle) :
    GauzeRate (gauzePeak full) := by
  obtain ⟨a,b,t,v,g⟩ := p
  obtain ⟨B,h,d⟩ := gauze_high
  refine ⟨70*a,by omega,B^a*b,by positivity,fun N u => ?_⟩
  obtain ⟨r,z⟩ := gauze_first (by omega : 4 ≤ N) full
  have l : N < b*r^a := lt_of_not_ge fun j =>
    z.2.2.1 (gauze_good_height z.1 (g r z.1) j c)
  have f := gauze_nonneg full N
  have e := pow_le_pow_left₀ (by positivity) (d N r u full z) a
  rw [mul_pow,← pow_mul] at e
  calc
    _ ≤ gauzePeak full N ^ (70*a) * ((b:ℝ)*r^a) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast l.le) (by positivity)
    _ = gauzePeak full N ^ (70*a) * r^a * b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity)

end CollatzConjecture.Ceiling.HeightRateEquivalence

namespace CollatzConjecture.Ceiling.HeightRateEquivalence
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance EntrancePeakBounds LeastFailurePeak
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

variable {full : Bool}

lemma gauze_failures (p : GauzeRate (gauzePeak full)) :
    ∃ a : ℕ, 0 < a ∧ ∃ C : ℝ, 0 < C ∧ ∀ x N : ℕ, 0 < x → 64 ≤ N →
      ¬SilesiaGood full N x → (N:ℝ) ≤ C*x^a := by
  obtain ⟨k,d,B,h,g⟩ := p
  obtain ⟨A,t,l⟩ := gauze_low
  refine ⟨101*k,by omega,A^k*B,by positivity,fun x N u a q => ?_⟩
  have v := pow_le_pow_left₀ (by norm_num) (l N x a u full q) k
  rw [one_pow,mul_pow,mul_pow,← pow_mul] at v
  calc
    _ ≤ A^k*x^(101*k)*gauzePeak full N ^ k*N :=
      le_mul_of_one_le_left (by positivity) v
    _ = A^k*x^(101*k)*(gauzePeak full N ^ k*N) := by ring
    _ ≤ A^k*x^(101*k)*B := mul_le_mul_of_nonneg_left (g N a) (by positivity)
    _ = _ := by ring

theorem gauze_height_of_rate (p : GauzeRate (gauzePeak full)) :
    GauzeHeight ∧ (full = true → NoNontrivialCycle) := by
  obtain ⟨a,d,C,t,g⟩ := gauze_failures p
  obtain ⟨b,h⟩ := exists_nat_gt C
  have v : ∀ x : ℕ, 0 < x → SilesiaGood full ((64+b)*x^a) x := by
    intro x u
    by_contra q
    have e : 64 ≤ (64+b)*x^a :=
      (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have l := g x _ u e q
    push_cast at l
    exact (mul_lt_mul_of_pos_right (show C < 64+b by linarith only [h])
      (by positivity : 0 < (x:ℝ)^a)).not_ge l
  exact ⟨⟨a,64+b,d,by omega,fun x u => (v x u).1⟩,fun e =>
    (open_steps_of_collatz (fun x u => (v x u).2 e)).1⟩

theorem gauze_equivalence (full : Bool) :
    GauzeRate (gauzePeak full) ↔ GauzeHeight ∧ (full = true → NoNontrivialCycle) :=
  ⟨gauze_height_of_rate,fun g => gauze_rate_of_height g.1 g.2⟩

theorem gauze_mirror (full : Bool) :
    GauzeRate (gauzeSquare full) ↔ GauzeHeight ∧ (full = true → NoNontrivialCycle) :=
  (show GauzeRate (gauzeSquare full) ↔ GauzeRate (gauzePeak full) from
    ⟨gauze_rate_of_square,gauze_square_of_rate⟩).trans (gauze_equivalence full)

end CollatzConjecture.Ceiling.HeightRateEquivalence
