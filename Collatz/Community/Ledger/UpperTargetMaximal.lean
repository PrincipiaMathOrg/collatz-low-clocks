import Collatz.Community.Ledger.TritLayerBounds
import Collatz.Community.Ledger.DiagonalVisibility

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
# Excursions of a small sample at a larger ceiling

This is the small-sample estimate in n-dcd4518e54. It combines
the multiplier maximal inequality in PeakContrast with the affine
error in TritLayerBounds, then uses the quantitative delayed
descent of DiagonalVisibility.

* fustian_high. For N >= 64 at most 16 H^2/N starts in [1,H]
  ever reach [N/3,infinity) at a shortcut date with q odd
  departures and 3^q <= N. Arbitrarily many even dates are
  allowed. The start counts as a visit.
* fustian_loss. Count all x in [1,H] failing to reach [1,2^h]
  inside the ordinary N-box. With h >= 1 and 3^k <= N there
  are at most 16 H^2/N + (480 (39/40)^k + B/2^(5 floor(h/350))) H
  of them, with B independent of h,k,H,N. This uses all times.

The second assertion allows the sample scale to vary freely
below the ceiling. At H=N the first error is vacuous.
-/

namespace CollatzConjecture.Ceiling.UpperTargetMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors JointGridLaw PeakContrast TritLayerBounds DiagonalVisibility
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


def FustianHigh (N x : ℕ) :=
  ∃ t, 3^shortcutOddCount t x ≤ N ∧ N ≤ 3*shortcutStep^[t] x

lemma fustian_slope (h : 64 ≤ N) (a : x ≤ H) (p : FustianHigh N x) :
    BigSlope N (4*H) (Nat.log 2 (4*H)) x := by
  obtain ⟨t,u,v⟩ := p
  have g : N*2^t ≤ 4*H*3^shortcutOddCount t x := by
    linarith only [loden_affine h u,intercept_sum t x,
      Nat.mul_le_mul_left (3^shortcutOddCount t x) a,Nat.mul_le_mul_left (2^t) v]
  have e : 2^t ≤ 4*H := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<N by omega)
    exact g.trans ((Nat.mul_le_mul_left _ u).trans_eq (Nat.mul_comm ..))
  exact ⟨t,Nat.le_log_of_pow_le (by decide) e,g⟩

/-- All starts in the small sample hitting the upper third
within the odd-count cutoff. Intermediate heights are free. -/
theorem fustian_high (h : 64 ≤ N) (s : S ⊆ Icc 1 H) (p : ∀ x ∈ S, FustianHigh N x) :
    S.card*N ≤ 16*H^2 := by
  by_cases a : H=0
  · have u : S=∅ := by simpa [a] using s
    simp [u]
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*H)
  rw [pow_succ] at b
  have v : S ⊆ Ico 1 (1+1*2^Nat.log 2 (4*H)) := by
    intro x g
    obtain ⟨e,f⟩ := mem_Icc.mp (s g)
    exact mem_Ico.mpr ⟨e,by omega⟩
  have w := maximal_slope v fun x m => fustian_slope h (mem_Icc.mp (s m)).2 (p _ m)
  have l : 2^Nat.log 2 (4*H) ≤ 4*H := Nat.pow_log_le_self _ (by omega)
  exact w.trans ((Nat.mul_le_mul_right _ (show 1*2^Nat.log 2 (4*H) ≤ 4*H by omega)).trans_eq (by ring))

end CollatzConjecture.Ceiling.UpperTargetMaximal

namespace CollatzConjecture.Ceiling.UpperTargetMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors JointGridLaw PeakContrast TritLayerBounds DiagonalVisibility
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

variable {h : ℕ}

lemma fustian_crest (g : 3^k ≤ N) (a : ¬FustianHigh N x) : UnderCrest k N x := by
  intro i e
  have v := Nat.pow_le_pow_right (by decide : 0<3) ((shortcutOddCount_le i x).trans e)
  have f : 3*T^[i] x < N := lt_of_not_ge fun w => a ⟨i,v.trans g,w⟩
  unfold crestFactor
  split <;> omega

/-- Those in the small sample who pass the crest check and
miss the ordinary floor suffer a separate large-deviation bound. -/
theorem fustian_avoid :
    ∃ B : ℝ, 0 < B ∧ ∀ h k H N : ℕ, 1 ≤ h →
      ∀ S : Finset ℕ, S ⊆ Icc 1 H → (∀ x ∈ S, UnderCrest k N x ∧ ¬Low N (2^h) x) →
        (S.card:ℝ) ≤ (480*crestRatio^k+B/2^(5*(h/350)))*H := by
  obtain ⟨B,p,b⟩ := timed_fall_power
  refine ⟨B,p,fun h k H N u S s q => ?_⟩
  have w := b h (Nat.log 2 H + 1) k H u (Nat.lt_pow_succ_log_self (by decide) _)
  apply le_trans _ w
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x m
  exact crest_pop.mpr ⟨s m,fun r => (q _ m).2 (UnderCrest.low (q _ m).1 r)⟩

end CollatzConjecture.Ceiling.UpperTargetMaximal

namespace CollatzConjecture.Ceiling.UpperTargetMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors JointGridLaw PeakContrast TritLayerBounds DiagonalVisibility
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

/-- For starts bounded by H and a possibly much higher ceiling N,
an ordinary trajectory either reaches the small floor within the
box, or it is charged once to one of two explicit error terms. -/
theorem fustian_loss :
    ∃ B : ℝ, 0 < B ∧ ∀ h k H N : ℕ, 1 ≤ h → 64 ≤ N → 3^k ≤ N →
      ∀ S : Finset ℕ, S ⊆ Icc 1 H → (∀ x ∈ S, ¬Low N (2^h) x) →
        (S.card:ℝ) ≤ 16*H^2/N+(480*crestRatio^k+B/2^(5*(h/350)))*H := by
  obtain ⟨B,p,b⟩ := fustian_avoid
  refine ⟨B,p,fun h k H N u a g S s q => ?_⟩
  let A := S.filter (FustianHigh N)
  have f := fustian_high a (S:=A) ((filter_subset _ S).trans s) fun _ m => (mem_filter.mp m).2
  have v : (A.card:ℝ) ≤ 16*H^2/N :=
    (le_div_iff₀ (show (0:ℝ)<N by exact_mod_cast (show 0<N by omega))).mpr (by exact_mod_cast f)
  have t := b h k H N u (S \ A) (sdiff_subset.trans s) fun x m => by
    obtain ⟨e,w⟩ := mem_sdiff.mp m
    exact ⟨fustian_crest g (fun y => w (mem_filter.mpr ⟨e,y⟩)),q x e⟩
  have z : (S.card:ℝ) = A.card+((S \ A).card:ℝ) := by
    rw [add_comm]
    exact_mod_cast (card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset ..)).symm
  exact z.trans_le (add_le_add v t)

end CollatzConjecture.Ceiling.UpperTargetMaximal
