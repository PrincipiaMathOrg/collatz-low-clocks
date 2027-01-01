import Collatz.Community.Ledger.RareOctaveFlux
import Collatz.Community.Ledger.OddTableSquare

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
# A uniform bound on the boundary term of two consecutive odd histograms

Lean proof of (1) in n-152fead524. For A_X on odd x<X of weight 1/x,
let P be pushforward by oddAdvance. skeinJump f r X tests the signed
measure P^r (P A_X - A_{floor(3X/4)}) against f.

* skein_rule and skein_smooth. On an octave of all integers a fair
  even branch costs no odd time and the odd branch costs one. Use k
  steps for one octave, k+1 for the doubled octave and compare two
  consecutive binomial laws on common leaves.
* skein_uniform. When 8*32^k <= H,X <= 16^r, 2k+1 <= r and k is
  sufficiently large, the two signed measures differ by O(1/sqrt k)
  uniformly for every test of absolute value <= 1.
* skein_fixed. Up to any prescribed error, all positive differences
  of the same-prefix histograms can be bounded above using a single
  fixed initial segment for all large dates, with X <= 16^r.

Uses progression erasure including Eric Hou's method and RareOctaveFlux,
and the fair-coin estimate in CentralParityBit. The prefix comparison
and global upper are separate from this boundary estimate.
-/

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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

noncomputable def skeinRead (f : ℕ → ℝ) (r x : ℕ) := f (oddPath x r)

noncomputable def skeinBand (f : ℕ → ℝ) (r L N : ℕ) := shoalBand (skeinRead f r) L N

lemma skein_even (f : ℕ → ℝ) (r x : ℕ) : skeinRead f r (2*x) = skeinRead f r x := by
  rw [skeinRead,skeinRead,oddPath,oddPath,← stem_even (even_two_mul _),T_even]

lemma skein_odd (f : ℕ → ℝ) (r x : ℕ) :
    skeinRead f (r+1) (2*x+1) = skeinRead f r (T (2*x+1)) := by
  rw [skeinRead,skeinRead,oddPath,oddPath,stem_odd (odd_two_mul_add_one x),
    Function.iterate_succ_apply,oddAdvance]

lemma skein_path (u : t ≤ r) (x : ℕ) :
    oddPath x r = oddPath (shortcutStep^[t] x) (r-shortcutOddCount t x) := by
  induction t generalizing r x with
  | zero => rfl
  | succ t ih =>
    rw [shortcutOddCount,Function.iterate_succ_apply]
    rcases Nat.even_or_odd x with e|o
    · rw [ite_eq_left e,add_zero,← ih (by omega : t ≤ r)]
      change oddPath x r = oddPath (T x) r
      rw [oddPath,oddPath,stem_even e]
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr o),
      show r-(shortcutOddCount t (shortcutStep x)+1) =
        r-1-shortcutOddCount t (shortcutStep x) by omega,← ih (by omega : t ≤ r-1)]
    change oddPath x r = oddPath (T x) (r-1)
    rw [oddPath,stem_odd o,show r=r-1+1 by omega,Function.iterate_succ_apply,
      Nat.add_sub_cancel,oddAdvance,oddPath]

lemma skein_tail (u : t ≤ r) (b : ∀ i, |f i| ≤ 1) :
    ∃ G : ℕ → ℕ → ℝ, (∀ j y, |G j y| ≤ 1) ∧ skeinRead f r = elmRead t G := by
  refine ⟨fun i y => skeinRead f (r-i) y,fun _ _ => b _,?_⟩
  funext x
  exact congrArg f (skein_path u x)

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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

lemma skein_split (f : ℕ → ℝ) (r : ℕ) (w : L ≤ N) :
    skeinBand f (r+1) (2*L) (2*N) - skeinBand f (r+1) L N / 2 =
    shoalBand (skeinRead f r ∘ T) (2*L) (2*N) - skeinBand f r L N / 2 := by
  have a (k : ℕ) : ∑ x ∈ range (2*k), skeinRead f (r+1) x/(x:ℝ) =
      (∑ i ∈ range k, skeinRead f (r+1) i/(i:ℝ))/2 +
        ∑ i ∈ range k, shoalHigh (skeinRead f r) i := by
    rw [sum_two_mul,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h : T (2*i+1) = 3*i+2 := by have := T_odd (odd_two_mul_add_one i);omega
    rw [skein_even,skein_odd,h,shoalHigh]
    push_cast
    ring
  rw [shoal_split _ w]
  unfold skeinBand shoalBand
  rw [sum_Ico_eq_sub _ (Nat.mul_le_mul_left 2 w),a,a,sum_Ico_eq_sub _ w,
    sum_Ico_eq_sub _ w,sum_Ico_eq_sub _ w]
  ring

def SkeinRule (D : ℕ) (C : ℝ) :=
  ∀ (k r L N : ℕ), D ≤ k → k ≤ r → 16^k ≤ L → L ≤ N → N ≤ 3*L →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) →
    |skeinBand f (r+1) (2*L) (2*N) - (skeinBand f (r+1) L N + skeinBand f r (3*L) (3*N))/2|
      ≤ C/(k:ℝ)^2

theorem skein_rule : ∃ D C, 2 ≤ D ∧ 0 < C ∧ SkeinRule D C := by
  obtain ⟨D,C,d,h,a⟩ := headland_rule 2
  obtain ⟨B,h₀,w⟩ := headland_pay h 2
  refine ⟨D,B,d,h₀,?_⟩
  intro k r L N t u v l z f b
  have p : 0 < k := by omega
  have q := headland_even h a p t v l z (f:=skeinRead f r) (fun _ => b _) (skein_tail u b)
  have e := skein_split f r l
  unfold skeinBand at e ⊢
  rw [abs_le] at q ⊢
  obtain ⟨q₁,q₂⟩ := q
  exact ⟨by linarith only [e,q₁,q₂,w k L p v],by linarith only [e,q₁,q₂,w k L p v]⟩

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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

noncomputable def skeinOct (f : ℕ → ℝ) (r N : ℕ) := skeinBand f r N (2*N)
noncomputable def skeinLeaf (f : ℕ → ℝ) (r N j : ℕ) :=
  skeinOct f (r-j) (3^j*N)

lemma skein_leaf (b : ∀ i, |f i| ≤ 1) (r j : ℕ) (u : 0 < N) : |skeinLeaf f r N j| ≤ 2 :=
  shoal_cap (f:=skeinRead f (r-j)) (fun _ => b _) (by positivity)
    (by omega : 3^j*N ≤ 2*(3^j*N)) (by omega)

lemma skein_walk (h : SkeinRule D C) (t : D ≤ k) (v : k+i ≤ r) (w : 16^k ≤ N)
    (b : ∀ j, |f j| ≤ 1) :
    |skeinOct f r (2^i*N) - shoreMean i (skeinLeaf f r N)| ≤
      i * (C/(k:ℝ)^2) := by
  induction i generalizing r N with
  | zero => simp [shoreMean,shoreProb,skeinLeaf]
  | succ i ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have u := h k r (2^i*N) (2*(2^i*N)) t (by omega)
      (w.trans (Nat.le_mul_of_pos_left _ (by positivity))) (by omega) (by omega) f b
    have z := ih (r:=r) (N:=3*N) (by omega) (by omega)
    have l := ih (r:=r+1) (by omega) w
    have a : skeinLeaf f r (3*N) = fun j => skeinLeaf f (r+1) N (j+1) := by
      funext j
      simp only [skeinLeaf,pow_succ,mul_assoc,Nat.add_sub_add_right]
    rw [a,show 2^i*(3*N)=3*(2^i*N) by ring] at z
    rw [shore_mean_step,pow_succ',mul_assoc, Nat.cast_succ]
    rw [show 3*(2*(2^i*N))=2*(3*(2^i*N)) by ring] at u
    unfold skeinOct at l z ⊢
    obtain ⟨u₁,u₂⟩ := abs_le.mp u
    obtain ⟨v₁,v₂⟩ := abs_le.mp l
    obtain ⟨w₁,w₂⟩ := abs_le.mp z
    exact abs_le.mpr ⟨by linarith only [u₁,v₁,w₁],by linarith only [u₂,v₂,w₂]⟩

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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

lemma skein_gap (h : SkeinRule D C) (t : D ≤ k) (v : 2*k+1 ≤ r)
    (w : 16^k ≤ N) (b : ∀ j, |f j| ≤ 1) (p : 0 < k) :
    |skeinOct f r (2*(2^k*N)) - skeinOct f r (2^k*N)| ≤
      ((k:ℝ)+1)*(C/k^2) + (k:ℝ)*(C/k^2) + 2/√(k:ℝ) := by
  have a := skein_walk h t (i:=k+1) (by omega : k+(k+1) ≤ r) w b
  have z := skein_walk h t (i:=k) (by omega : k+k ≤ r) w b
  have d := shore_stein (k:=k) (f:=skeinLeaf f r N) (Real.sqrt_nonneg (k:ℝ))
    (by rw [Real.sq_sqrt (by positivity)];linarith) (by norm_num : (0:ℝ) ≤ 2)
    (fun j _ => skein_leaf b r j (lt_of_lt_of_le (by positivity) w))
  rw [shore_mean_sub,mul_comm] at d
  have j := (le_div_iff₀ (by positivity : 0 < √(k:ℝ))).mpr d
  rw [shore_mean_step,pow_succ',mul_assoc,Nat.cast_succ] at a
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨z₁,z₂⟩ := abs_le.mp z
  obtain ⟨j₁,j₂⟩ := abs_le.mp j
  rw [mul_div_assoc] at j₁ j₂
  exact abs_le.mpr ⟨by linarith only [a₁,z₂,j₁],by linarith only [a₂,z₁,j₂]⟩

lemma skein_pay (c : 0 ≤ C) (p : 0 < k) :
    ((k:ℝ)+1)*(C/k^2) + (k:ℝ)*(C/k^2) + 2/√(k:ℝ) ≤ (3*C+2)/√(k:ℝ) := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast p
  have s : √(k:ℝ) ≤ k := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [a]⟩
  rw [add_div]
  refine add_le_add_left ?_ _
  refine le_trans (b:=3*C/k) ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) s)
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) c]

theorem skein_smooth (h : SkeinRule D C) (c : 0 ≤ C) (t : D ≤ k) (v : 2*k+1 ≤ r)
    (w : 16^k ≤ N) (b : ∀ j, |f j| ≤ 1) (p : 0 < k) :
    |skeinOct f r (2*(2^k*N)) - skeinOct f r (2^k*N)| ≤ (3*C+2)/√(k:ℝ) :=
  (skein_gap h t v w b p).trans (skein_pay c p)

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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

noncomputable def skeinOdd (f : ℕ → ℝ) (r N : ℕ) :=
  ∑ x ∈ range N, if Odd x then skeinRead f r x/(x:ℝ) else 0

lemma skein_half (f : ℕ → ℝ) (r N : ℕ) : skeinOdd f r (2*N) =
    skeinBand f r 0 (2*N) - skeinBand f r 0 N/2 := by
  simp only [skeinOdd,skeinBand,shoalBand,Nat.Ico_zero_eq_range]
  rw [sum_two_mul,sum_two_mul,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul i)),
    ite_eq_left (odd_two_mul_add_one i),skein_even]
  push_cast
  ring

lemma skein_between (f : ℕ → ℝ) (r : ℕ) (u : L ≤ N) :
    skeinBand f r L N = skeinBand f r 0 N - skeinBand f r 0 L := by
  simp only [skeinBand,shoalBand,Nat.Ico_zero_eq_range,sum_Ico_eq_sub _ u]

lemma skein_odd_between (f : ℕ → ℝ) (r : ℕ) (u : L ≤ N) :
    skeinOdd f r (2*N) - skeinOdd f r (2*L) =
    skeinBand f r (2*L) (2*N) - skeinBand f r L N/2 := by
  rw [skein_half,skein_half,skein_between f r (Nat.mul_le_mul_left 2 u),skein_between f r u]
  ring

noncomputable def skeinResidue (f : ℕ → ℝ) (r N : ℕ) :=
  skeinOdd f (r+1) (8*N) - skeinBand f r 0 (12*N)/2

noncomputable def skeinDiff (f : ℕ → ℝ) (r N : ℕ) :=
  skeinOdd f (r+1) (8*N) - skeinOdd f r (6*N)

lemma skein_correction (f : ℕ → ℝ) (r N : ℕ) :
    skeinDiff f r N = skeinResidue f r N +
      (skeinOct f r (2*(3*N)) - skeinOct f r (3*N))/2 := by
  have a : 3*N ≤ 2*(3*N) := by omega
  have b : 2*(3*N) ≤ 2*(2*(3*N)) := by omega
  rw [skeinDiff,skeinResidue,skeinOct,skeinOct,skein_between f r b,skein_between f r a,
    show 6*N=2*(3*N) by omega,show 12*N=2*(2*(3*N)) by omega,skein_half]
  ring

lemma skein_error (h : SkeinRule D C) (d : D ≤ k) (v : k ≤ r)
    (w : 16^k ≤ L) (u : L ≤ N) (z : N ≤ 3*L) (b : ∀ j, |f j| ≤ 1) :
    |skeinResidue f r N - skeinResidue f r L| ≤ C/(k:ℝ)^2 := by
  have t := h k r (4*L) (4*N) d v (by omega) (by omega) (by omega) f b
  rw [skeinResidue,skeinResidue,sub_sub_sub_comm,show 8*N=2*(4*N) by omega,
    show 8*L=2*(4*L) by omega,skein_odd_between f (r+1) (by omega : 4*L ≤ 4*N),
    ← sub_div,← skein_between f r (by omega : 12*L ≤ 12*N)]
  rw [show 3*(4*L)=12*L by omega,show 3*(4*N)=12*N by omega,add_div,← sub_sub] at t
  exact t

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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

lemma skein_block (h : SkeinRule D C) (d : D ≤ k) (v : k ≤ r)
    (w : 16^k ≤ L) (u : L ≤ N) (z : N ≤ 16*L) (b : ∀ j, |f j| ≤ 1) :
    |skeinResidue f r N - skeinResidue f r L| ≤ 4 * (C/(k:ℝ)^2) := by
  let a := min N (2*L)
  let m := min N (4*L)
  let l := min N (8*L)
  have s (p q : ℕ) (g : L ≤ p) (e : p ≤ q) (y : q ≤ 3*p) :=
    abs_le.mp (skein_error h d v (w.trans g) e y b)
  have s₁ := s L a le_rfl (by unfold a;omega) (by unfold a;omega)
  have s₂ := s a m (by unfold a;omega) (by unfold a m;omega) (by unfold a m;omega)
  have s₃ := s m l (by unfold m;omega) (by unfold m l;omega) (by unfold m l;omega)
  have s₄ := s l N (by unfold l;omega) (by unfold l;omega) (by unfold l;omega)
  rw [abs_le]
  constructor <;> linarith only [s₁,s₂,s₃,s₄]

lemma skein_chain (h : SkeinRule D C) (c : 0 < C) (d : D ≤ k) (p : 0 < k)
    (w : 16^k ≤ L) (u : L ≤ N) (v : k+i ≤ r) (z : N ≤ 16^(k+i))
    (b : ∀ j, |f j| ≤ 1) :
    |skeinResidue f r N - skeinResidue f r L| ≤ 8*C/(k:ℝ) := by
  induction i generalizing k L with
  | zero =>
    have e : N=L := le_antisymm (z.trans w) u
    rw [e,sub_self,abs_zero]
    positivity
  | succ i ih =>
    have a := headland_drop p (by decide : 0 < 1) c
    rw [pow_one,pow_one] at a
    have e : 4*(C/(k:ℝ)^2) ≤ 8*C/k - 8*C/((k:ℝ)+1) := by
      simp only [div_eq_mul_inv] at a ⊢
      linarith only [a]
    rcases le_total N (16*L) with q|q
    · exact (skein_block h d (by omega : k ≤ r) w u q b).trans
        (e.trans (sub_le_self _ (by positivity)))
    have j : 16^(k+1) ≤ 16*L := by rw [pow_succ'];omega
    have t := ih (k:=k+1) (L:=16*L) (by omega) (by omega) j q (by omega)
      (by rw [show k+1+i=k+(i+1) by omega];exact z)
    rw [Nat.cast_succ] at t
    refine (abs_sub_le _ (skeinResidue f r (16*L)) _).trans ?_
    have l := skein_block h d (by omega : k ≤ r) w (by omega : L ≤ 16*L) le_rfl b
    linarith only [l,e,t]

theorem skein_range (h : SkeinRule D C) (c : 0 < C) (d : D ≤ k) (p : 0 < k)
    (w : 16^k ≤ L) (u : L ≤ N) (v : k ≤ r) (z : N ≤ 16^r)
    (b : ∀ j, |f j| ≤ 1) :
    |skeinResidue f r N - skeinResidue f r L| ≤ 8*C/(k:ℝ) :=
  skein_chain h c d p w u (i:=r-k) (by omega) (by rwa [Nat.add_sub_of_le v]) b

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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
lemma skein_scaled (h : SkeinRule D C) (c : 0 ≤ C) (d : D ≤ k) (p : 0 < k)
    (v : 2*k+1 ≤ r) (w : 16^k ≤ N) (b : ∀ j, |f j| ≤ 1) :
    |skeinDiff f r (2^k*N) - skeinResidue f r (2^k*N)| ≤ (3*C+2)/√(k:ℝ)/2 := by
  rw [skein_correction,add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    show 3*(2^k*N) = 2^k*(3*N) by ring]
  exact div_le_div_of_nonneg_right (skein_smooth h c d v (by omega : 16^k ≤ 3*N) b p)
    (by norm_num)

theorem skein_grid (h : SkeinRule D C) (c : 0 < C) (d : D ≤ k) (p : 0 < k)
    (v : 2*k+1 ≤ r) (w : 16^k ≤ L) (u : L ≤ N) (z : 2^k*N ≤ 16^r)
    (b : ∀ j, |f j| ≤ 1) :
    |skeinDiff f r (2^k*N) - skeinDiff f r (2^k*L)| ≤ (11*C+2)/√(k:ℝ) := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast p
  have s : √(k:ℝ) ≤ k := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [a]⟩
  have t := abs_le.mp (skein_range h c d p (w.trans (Nat.le_mul_of_pos_left L
    (by positivity : 0 < 2^k))) (Nat.mul_le_mul_left (2^k) u) (by omega : k ≤ r) z b)
  have e := abs_le.mp (skein_scaled h c.le d p v w b)
  have g := abs_le.mp (skein_scaled h c.le d p v (w.trans u) b)
  have j := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8*C) (by positivity) s
  rw [abs_le]
  simp only [div_eq_mul_inv] at t e g j ⊢
  constructor <;> linarith only [t,e,g,j]

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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
lemma skein_odd_bound (b : ∀ i, |f i| ≤ 1) (r : ℕ) (u : 0 < L) (v : L ≤ N) :
    |skeinOdd f r N - skeinOdd f r L| ≤ ↑(N-L)/(L:ℝ) := by
  let g x := if Odd x then skeinRead f r x else (0:ℝ)
  have w : ∀ i, |g i| ≤ 1 := by
    intro i
    unfold g
    split
    · exact b _
    · simp
  have e (M : ℕ) : skeinOdd f r M = shoalBand g 0 M := by
    simp only [skeinOdd,shoalBand,g,Nat.Ico_zero_eq_range,ite_div,zero_div]
  rw [e,e,shoalBand,shoalBand,Nat.Ico_zero_eq_range,Nat.Ico_zero_eq_range,
    ← sum_Ico_eq_sub _ v]
  exact shoal_size w u v

lemma skein_odd_mono (a : ∀ i, 0 ≤ f i) (r : ℕ) (v : L ≤ N) :
    skeinOdd f r L ≤ skeinOdd f r N := by
  refine sum_le_sum_of_subset_of_nonneg (range_mono v) fun x _ _ => ?_
  split
  · exact div_nonneg (a _) (by positivity)
  · exact le_rfl

lemma skein_round (b : ∀ i, |f i| ≤ 1) (r : ℕ) (p : 0 < L)
    (w : 0 < N) (u : L*N ≤ R) (v : R < L*(N+1)) :
    |skeinOdd f r R - skeinOdd f r (L*N)| ≤ 1/(N:ℝ) := by
  refine (skein_odd_bound b r (by positivity : 0 < L*N) u).trans ?_
  rw [Nat.cast_mul]
  have z : ((R-L*N:ℕ):ℝ) ≤ L := by
    exact_mod_cast (show R-L*N ≤ L by rw [mul_add,mul_one] at v;omega)
  calc
    _ ≤ (L:ℝ)/(L*N) := div_le_div_of_nonneg_right z (by positivity)
    _ = _ := by field_simp

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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
noncomputable def skeinJump (f : ℕ → ℝ) (r X : ℕ) :=
  skeinOdd f (r+1) X - skeinOdd f r (3*X/4)

lemma skein_corner (k : ℕ) (u : 8*(2^k)*N ≤ R) (v : R < 8*(2^k)*(N+1)) :
    6*(2^k)*N ≤ 3*R/4 ∧ 3*R/4 < 6*(2^k)*(N+1) := by
  rw [mul_assoc] at u v
  rw [mul_assoc,mul_assoc 6 (2^k) (N+1)]
  omega

lemma skein_near (b : ∀ i, |f i| ≤ 1) (r k : ℕ)
    (w : 16^k ≤ N) (u : 8*(2^k)*N ≤ R) (v : R < 8*(2^k)*(N+1)) :
    |skeinJump f r R - skeinDiff f r (2^k*N)| ≤ 2/(16:ℝ)^k := by
  have n : 0 < N := lt_of_lt_of_le (by positivity) w
  have a := skein_round b (r+1) (by positivity) n u v
  have ⟨l,j⟩ := skein_corner k u v
  have g := skein_round b r (by positivity) n l j
  rw [skeinJump,skeinDiff,sub_sub_sub_comm,← mul_assoc,← mul_assoc 6]
  refine (abs_sub _ _).trans ((add_le_add a g).trans ?_)
  rw [← add_div,one_add_one_eq_two]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast w)

lemma skein_div (k : ℕ) (w : 8*2^k*16^k ≤ R) :
    ∃ N, 16^k ≤ N ∧ 8*2^k*N ≤ R ∧ R < 8*2^k*(N+1) := by
  have e : 0 < 8*2^k := by positivity
  refine ⟨R/(8*2^k), (Nat.le_div_iff_mul_le e).mpr ?_, Nat.mul_div_le _ _, ?_⟩
  · rwa [mul_comm]
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul e).mp (Nat.lt_succ_self _)

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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
def skeinBase (k : ℕ) := 8*2^k*16^k

lemma skein_small (p : 0 < k) : 2/(16:ℝ)^k ≤ 2/√(k:ℝ) := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast p
  have s : √(k:ℝ) ≤ k := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [a]⟩
  have d : k ≤ 16^k := (Nat.lt_two_pow_self (n:=k)).le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 16) k)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (s.trans (by exact_mod_cast d))

theorem skein_transfer (h : SkeinRule D C) (c : 0 < C) (d : D ≤ k) (p : 0 < k)
    (v : 2*k+1 ≤ r) (w : skeinBase k ≤ R) (z : R ≤ 16^r)
    (b : ∀ j, |f j| ≤ 1) :
    |skeinJump f r R - skeinJump f r (skeinBase k)| ≤ (11*C+4)/√(k:ℝ) := by
  obtain ⟨N,l,u,j⟩ := skein_div k w
  have e : 2^k*N ≤ 16^r := by rw [mul_assoc] at u;omega
  have a := skein_grid h c d p v le_rfl l e b
  have t := (skein_near b r k l u j).trans (skein_small p)
  have g : skeinJump f r (skeinBase k) = skeinDiff f r (2^k*16^k) := by
    unfold skeinJump skeinBase skeinDiff
    rw [mul_assoc 8]
    congr 2
    omega
  rw [g]
  refine (abs_sub_le _ (skeinDiff f r (2^k*N)) _).trans ((add_le_add t a).trans_eq ?_)
  rw [← add_div]
  ring

theorem skein_uniform (h : SkeinRule D C) (c : 0 < C) (d : D ≤ k) (p : 0 < k)
    (v : 2*k+1 ≤ r) (w : skeinBase k ≤ R) (z : R ≤ 16^r)
    (u : skeinBase k ≤ H) (l : H ≤ 16^r) (b : ∀ j, |f j| ≤ 1) :
    |skeinJump f r R - skeinJump f r H| ≤ (22*C+8)/√(k:ℝ) := by
  have a := skein_transfer h c d p v w z b
  have e := skein_transfer h c d p v u l b
  rw [abs_sub_comm] at e
  refine (abs_sub_le _ (skeinJump f r (skeinBase k)) _).trans ((add_le_add a e).trans_eq ?_)
  rw [← add_div]
  ring

end CollatzConjecture.Ceiling.OddBoundaryTransfer

namespace CollatzConjecture.Ceiling.OddBoundaryTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RareOctaveFlux HarmonicResidues EndpointVariation OddTableSquare IntegerTritTrace HarmonicLevels CentralParityBit ProgressionErasure
open RayAccounting (oddStem)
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
lemma skein_net_le (a : ∀ j, 0 ≤ f j) (r R : ℕ) :
    skeinOdd f (r+1) R - skeinOdd f r R ≤ skeinJump f r R := by
  exact sub_le_sub_left (skein_odd_mono a r (by omega : 3*R/4 ≤ R)) _

theorem skein_upper (h : SkeinRule D C) (c : 0 < C) (d : D ≤ k) (p : 0 < k)
    (v : 2*k+1 ≤ r) (w : skeinBase k ≤ R) (z : R ≤ 16^r)
    (a : ∀ j, 0 ≤ f j) (b : ∀ j, f j ≤ 1) :
    skeinOdd f (r+1) R - skeinOdd f r R ≤ skeinJump f r (skeinBase k) + (11*C+4)/√(k:ℝ) := by
  have t := (abs_le.mp (skein_transfer h c d p v w z (f:=f)
    (fun j => (abs_of_nonneg (a j)).trans_le (b j)))).2
  exact (skein_net_le a r R).trans (by linarith only [t])

theorem skein_fixed (e : 0 < ε) :
    ∃ H k : ℕ, ∀ r R : ℕ, k ≤ r → H ≤ R → R ≤ 16^r →
    ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → (∀ j, f j ≤ 1) →
    skeinOdd f (r+1) R - skeinOdd f r R ≤ skeinJump f r H + ε := by
  obtain ⟨D,C,d,c,h⟩ := skein_rule
  obtain ⟨n,y⟩ := exists_nat_gt (((11*C+4)/ε)^2)
  let k := D+n
  have a : D ≤ k := by unfold k;omega
  have p : 0 < k := by omega
  have t : (11*C+4)/√(k:ℝ) ≤ ε := by
    have l : ((11*C+4)/ε)^2 ≤ k :=
      y.le.trans (by exact_mod_cast (show n ≤ k by unfold k;omega))
    have s := Real.le_sqrt_of_sq_le l
    rw [div_le_iff₀ e] at s
    rw [div_le_iff₀ (by positivity)]
    rwa [mul_comm ε]
  refine ⟨skeinBase k,2*k+1,fun r R v w z f l u => ?_⟩
  exact (skein_upper h c a p v w z l u).trans (add_le_add_right t _)

end CollatzConjecture.Ceiling.OddBoundaryTransfer
