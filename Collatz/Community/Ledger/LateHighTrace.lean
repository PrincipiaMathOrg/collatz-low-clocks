import Collatz.Community.Ledger.FiniteRecordMajorant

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
Every high visit after two binary lengths. With sample and ceiling K, all ordinary sites above K/2 at dates at least 100*n are precisely those above K/2 after a common low cut, except on O(2^(-n)) of the starts. The comparison preserves time order and repetitions, even on infinite paths. Uses n-b543488460 and the occupation estimate of BinaryGainOccupation.
-/

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma seraphine_pos : 0 < boltonR := by norm_num [boltonR]
lemma seraphine_short : boltonR < 1 := by norm_num [boltonR]

lemma seraphine_sqrt (a : 0 ≤ X) :
    Real.sqrt (X/2) + Real.sqrt (3*X/2) ≤ 2*boltonR*Real.sqrt X := by
  rw [show X/2 = X*(1/2) by ring, show 3*X/2 = X*(3/2) by ring,
    Real.sqrt_mul a,Real.sqrt_mul a,← mul_add,mul_comm (2*boltonR)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have f : Real.sqrt (1/2) ≤ 707107/1000000 := Real.sqrt_le_iff.mpr (by norm_num)
  have g : Real.sqrt (3/2) ≤ 1224745/1000000 := Real.sqrt_le_iff.mpr (by norm_num)
  unfold boltonR
  linarith only [f,g]

lemma seraphine_root (t : ℕ) : verelMean t Real.sqrt ≤ boltonR^t := by
  induction t with
  | zero => rw [verel_zero,Real.sqrt_one,pow_zero]
  | succ t ih =>
    rw [verel_next,pow_succ' boltonR]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih seraphine_pos.le)
    refine le_trans (div_le_div_of_nonneg_right (sum_le_sum
      (fun x _ => seraphine_sqrt (verel_pos t x).le)) (by positivity)) ?_
    rw [verelMean,← mul_sum,pow_succ]
    exact le_of_eq (by ring)

lemma seraphine_high (X : ℝ) (t : ℕ) :
    (verelHigh X t).card / (2:ℝ)^t * Real.sqrt X ≤ boltonR^t := by
  have v := seraphine_root t
  rw [div_mul_eq_mul_div]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) v
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun u hu => Real.sqrt_le_sqrt (mem_filter.mp hu).2) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Real.sqrt_nonneg _

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


noncomputable def seraphineWords (X : ℝ) (d L : ℕ) :=
  (verelWords X L).filter fun s => d ≤ s.1

lemma seraphine_time (X : ℝ) (d L : ℕ) :
    (∑ s ∈ seraphineWords X d L, verelMass s) * Real.sqrt X ≤
      boltonR^d * (1/(1-boltonR)) := by
  let S := seraphineWords X d L
  have n (s) (hs : s ∈ S) : ∃ t ∈ range L, s.1 = d+t := by
    obtain ⟨a,b⟩ := mem_filter.mp hs
    have := (verel_mem.mp a).1
    exact ⟨s.1-d,mem_range.mpr (by omega),by omega⟩
  have one (t : ℕ) :
      (∑ s ∈ S.filter (fun s => s.1 = d+t), verelMass s) * Real.sqrt X ≤
        boltonR^d * boltonR^t := by
    rw [← pow_add]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg X)) (seraphine_high X (d+t))
    rw [show (verelHigh X (d+t)).card / (2:ℝ)^(d+t) =
        ∑ _ ∈ verelHigh X (d+t), 1/(2:ℝ)^(d+t) by simp [div_eq_mul_inv]]
    refine verel_inject (f:=Prod.snd) (fun _ => by positivity) ?_ ?_ ?_
    · intro s hs
      obtain ⟨a,e⟩ := mem_filter.mp hs
      obtain ⟨_,b,c⟩ := verel_mem.mp (mem_filter.mp a).1
      rw [← e]
      exact mem_filter.mpr ⟨mem_range.mpr b,c⟩
    · intro s hs z hz e
      exact Prod.ext ((mem_filter.mp hs).2.trans (mem_filter.mp hz).2.symm) e
    · intro s hs
      rw [verelMass,(mem_filter.mp hs).2]
  have v := verel_union (R:=fun t (s : ℕ × ℕ) => s.1 = d+t) (a:=verelMass)
    (fun s => (verel_mass_pos s).le) n
  refine le_trans (mul_le_mul_of_nonneg_right v (Real.sqrt_nonneg X)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum (fun t _ => one t)) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (verel_geom seraphine_pos seraphine_short _)
    (pow_nonneg seraphine_pos.le _)

lemma seraphine_bound (a : 0 < X) (d L : ℕ) :
    ∑ s ∈ seraphineWords X d L, verelMass s ≤ 32/X :=
  le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun s _ _ => (verel_mass_pos s).le)) (verel_words a L)

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma seraphine_residue (a : ∀ x ∈ S, x ≤ N)
    (b : ∀ x ∈ S, x%2^t = u) (p : 2^t ≤ N) :
    (S.card:ℝ) ≤ 2*N*(1/(2:ℝ)^t) := by
  have v : S.card ≤ N / 2^t + 1 := by
    refine le_trans ?_ (card_range _).le
    refine card_le_card_of_injOn (fun x => x/2^t) ?_ ?_
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (a x hx)))
    intro x hx y hy d
    have e := Nat.mod_add_div x (2^t)
    change x/2^t = y/2^t at d
    rw [d,b x hx,← b y hy,Nat.mod_add_div] at e
    exact e.symm
  have m := Nat.mul_le_mul_right (2^t) v
  rw [add_mul,one_mul] at m
  have q := Nat.div_mul_le_self N (2^t)
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  exact_mod_cast (show S.card*2^t ≤ 2*N by omega)

lemma seraphine_period (a : ∀ x ∈ S, x ≤ N) (p : 2^t ≤ N)
    (h : ∀ x ∈ S, X ≤ verelGain t x) :
    (S.card:ℝ) * Real.sqrt X ≤ 2*N * boltonR^t := by
  have v (x) (hx : x ∈ S) : ∃ u ∈ verelHigh X t, x%2^t = u := by
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
      (h x hx).trans_eq (verel_mod t x).symm⟩,rfl⟩
  have f := verel_union (R:=fun u x => x%2^t = u)
    (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) v
  simp only [sum_const,nsmul_eq_mul,mul_one] at f
  have d (u : ℕ) : ((S.filter fun x => x%2^t = u).card:ℝ) ≤ 2*N*(1/(2:ℝ)^t) :=
    seraphine_residue (fun x hx => a x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2) p
  have q := f.trans (sum_le_sum (fun u _ => d u))
  rw [sum_const,nsmul_eq_mul,mul_left_comm,mul_one_div] at q
  exact (mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg X)).trans
    (by rw [mul_assoc (2*(N:ℝ))];exact mul_le_mul_of_nonneg_left (seraphine_high X t) (by positivity))

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma seraphine_drift (n : ℕ) :
    boltonR^(20*n) ≤ 1/(2:ℝ)^n := by
  rw [pow_mul]
  have z : 0 ≤ boltonR^20 := pow_nonneg seraphine_pos.le _
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ z bolton_twenty n

lemma seraphine_price (p : 0 ≤ Y) (a : X * Real.sqrt (1/(2*2^n)) ≤ 2*Y*boltonR^(30*n))
    (q : 0 ≤ X) : X ≤ 3*Y/2^n := by
  have v := pow_le_pow_left₀ (mul_nonneg q (Real.sqrt_nonneg _)) a 2
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,← pow_mul,
    show 30*n*2=20*n*3 by omega,pow_mul boltonR (20*n) 3] at v
  have m := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg seraphine_pos.le _) (seraphine_drift n) 3)
    (sq_nonneg (2*Y))
  have g := v.trans m
  have f : X^2 ≤ (3*Y/2^n)^2 := by
    field_simp at g ⊢
    linarith only [g,sq_nonneg Y]
  exact le_of_sq_le_sq f (by positivity)

lemma seraphine_launch (u : x ≤ K) (l : 2^t ≤ K)
    (p : K < shortcutStep^[t] x * 2^n) :
    1/(2*2^n) ≤ verelGain t x := by
  have h := (shortcut_affine_bounds x t).2
  rw [odds_count] at h
  have q : 2^t*K ≤ 2^t*shortcutStep^[t] x*2^n := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ p.le
  have z := q.trans (Nat.mul_le_mul_right _ (h.trans
    (Nat.mul_le_mul_left _ (show x+2^t ≤ 2*K by omega))))
  have g : 2^t*K ≤ 3^shortcutOddCount t x*(2*2^n)*K :=
    z.trans_eq (by ring)
  have f := Nat.le_of_mul_le_mul_right g (by have := Nat.two_pow_pos t;omega)
  rw [verelGain,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast f

/-- After thirty blocks the starting octave has fallen by one block, in probability. -/
theorem seraphine_first (h : 2^(30*n) ≤ K)
    (u : ∀ x ∈ S, x ≤ K) (v : ∀ x ∈ S, K < shortcutStep^[30*n] x * 2^n) :
    (S.card:ℝ) ≤ 3*K/2^n :=
  seraphine_price (by positivity) (seraphine_period u h
    (fun x hx => seraphine_launch (u x hx) h (v x hx))) (by positivity)

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


def ValoisWord (K M d w : ℕ) :=
  M < 2*w ∧ w ≤ M ∧ ∃ t, d ≤ t ∧ t < Nat.log 2 w ∧ K < 12*shortcutStep^[t] w

noncomputable def valoisWords (K M d : ℕ) :=
  seraphineWords ((K:ℝ)/(24*M)) d (M+1)

lemma valois_gain {w : ℕ} (h : 0 < w) (a : w ≤ M)
    (b : t < Nat.log 2 w) (e : K < 12*shortcutStep^[t] w) :
    (K:ℝ)/(24*M) ≤ verelGain t (w%2^t) := by
  have p := (carbasine_span b rfl).2
  have u : (K:ℝ) ≤ 12*(shortcutStep^[t] w:ℝ) := by exact_mod_cast e.le
  have q := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr a) (verel_pos t w).le
  have v := Nat.lt_of_lt_of_le h a
  rw [verel_mod,div_le_iff₀ (by positivity)]
  linarith only [p,u,q]

lemma valois_code {w : ℕ} (p : ValoisWord K M d w) :
    ∃ s ∈ valoisWords K M d, w%2^s.1 = s.2 ∧ 2^s.1 ≤ M := by
  obtain ⟨r,a,t,f,b,e⟩ := p
  have v : 0 < w := by omega
  have q := ((Nat.le_log_iff_pow_le (by decide : 1 < 2) v.ne').mp b.le).trans a
  have u : t < 2^t := Nat.lt_two_pow_self
  exact ⟨(t,w%2^t),mem_filter.mpr ⟨verel_mem.mpr ⟨by dsimp;omega,
    Nat.mod_lt _ (by positivity),valois_gain v a b e⟩,f⟩,rfl,q⟩

lemma valois_size (w : ∀ x ∈ S, ValoisWord K M d x) :
    (S.card:ℝ) ≤ 2*M*∑ s ∈ valoisWords K M d, verelMass s := by
  let R (s : ℕ × ℕ) (x : ℕ) := x%2^s.1 = s.2 ∧ 2^s.1 ≤ M
  have n (x) (hx : x ∈ S) : ∃ s ∈ valoisWords K M d, R s x := valois_code (w x hx)
  have f := verel_union (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) n
  simp only [sum_const,nsmul_eq_mul,mul_one] at f
  refine le_trans f ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases a : (S.filter (R s)).Nonempty
  · obtain ⟨x,hx⟩ := a
    exact seraphine_residue (u:=s.2) (fun x hx => (w x (mem_filter.mp hx).1).2.1)
      (fun _ hx => (mem_filter.mp hx).2.1) (mem_filter.mp hx).2.2
  rw [not_nonempty_iff_eq_empty.mp a,card_empty,Nat.cast_zero]
  exact mul_nonneg (by positivity) (verel_mass_pos s).le

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


noncomputable def valoisRate (d : ℕ) := boltonR^d * (1/(1-boltonR))
noncomputable def valoisFee (K d M : ℕ) :=
  min (32 * (24*M/(K:ℝ))) (valoisRate d * Real.sqrt (24*M/(K:ℝ)))

lemma valois_rate (d : ℕ) : 0 < valoisRate d :=
  mul_pos (pow_pos seraphine_pos _) (div_pos zero_lt_one (sub_pos.mpr seraphine_short))

lemma valois_nn (K d M : ℕ) : 0 ≤ valoisFee K d M := by
  have := valois_rate d
  exact le_min (by positivity) (by positivity)

lemma valois_fee (a : 0 < K) (b : 0 < M) (d : ℕ) :
    ∑ s ∈ valoisWords K M d, verelMass s ≤ valoisFee K d M := by
  have p : 0 < (K:ℝ)/(24*M) := by positivity
  apply le_min
  · exact (seraphine_bound p d (M+1)).trans_eq (by field_simp)
  have f := (le_div_iff₀ (Real.sqrt_pos.mpr p)).mpr (seraphine_time _ d (M+1))
  refine f.trans_eq ?_
  rw [valoisRate,div_eq_mul_inv,← Real.sqrt_inv,inv_div]

lemma valois_shrink (p : 0 ≤ X) (r : 0 ≤ Y) (q : 2*X ≤ Y) :
    Real.sqrt X ≤ 3/4 * Real.sqrt Y := by
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt r]
  exact ⟨by positivity,by linarith only [q,p]⟩

lemma valois_half (K d M : ℕ) :
    valoisFee K d (M/2) ≤ 3/4 * valoisFee K d M := by
  have v : (2:ℝ)*((M/2:ℕ):ℝ) ≤ M := by exact_mod_cast (show 2*(M/2) ≤ M by omega)
  have h : 2*(24*((M/2:ℕ):ℝ)/(K:ℝ)) ≤ 24*M/(K:ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [v]) (by positivity)
  have w : (0:ℝ) ≤ 24*((M/2:ℕ):ℝ)/(K:ℝ) := by positivity
  rw [valoisFee,valoisFee,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4)]
  refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
  · linarith only [w,h]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (valois_shrink w (by positivity) h) (valois_rate d).le

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


def ValoisSlope (B : ℝ) :=
  ∀ (N y : ℕ), 0 < y → ∀ S : Finset ℕ,
    S ⊆ Icc 1 N → (∀ x ∈ S, CoutilVisit boltonC y x) → (S.card:ℝ)*y ≤ B*N

def ValoisHead (K d M x : ℕ) :=
  ∃ v, ValoisWord K M d v ∧ CoutilVisit boltonC v x

lemma valois_unit (v : ValoisSlope B) (h : M < 2*y) (q : S ⊆ Icc 1 N)
    (w : ∀ x ∈ S, CoutilVisit boltonC y x) : (S.card:ℝ)*M ≤ 2*B*N := by
  have p := v N y (by omega) S q w
  have m : (M:ℝ) ≤ 2*y := by exact_mod_cast h.le
  exact (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg S.card)).trans (by linarith only [p])

lemma valois_octave (a : 0 < K) (m : 0 < M) (b : 0 < B) (v : ValoisSlope B)
    (q : S ⊆ Icc 1 N) (g : ∀ x ∈ S, ValoisHead K d M x) :
    (S.card:ℝ) ≤ 4*B*N*valoisFee K d M := by
  let V := (range (M+1)).filter (ValoisWord K M d)
  have f (x) (hx : x ∈ S) : ∃ y ∈ V, CoutilVisit boltonC y x := by
    obtain ⟨y,h,r⟩ := g x hx
    exact ⟨y,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩,r⟩
  have u := verel_union (a:=fun _ => (M:ℝ)) (fun _ => by positivity) f
  simp only [sum_const,nsmul_eq_mul] at u
  have h (y) (hy : y ∈ V) :
      ((S.filter (CoutilVisit boltonC y)).card:ℝ)*M ≤ 2*B*N :=
    valois_unit v (mem_filter.mp hy).2.1 (fun _ z => q (mem_filter.mp z).1)
      (fun _ z => (mem_filter.mp z).2)
  have p := u.trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul] at p
  have r := (valois_size (S:=V) (K:=K) (M:=M) (d:=d)
    (fun _ hy => (mem_filter.mp hy).2)).trans
    (mul_le_mul_of_nonneg_left (valois_fee a m d) (by positivity))
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<M by positivity)
  exact (p.trans (mul_le_mul_of_nonneg_right r (by positivity))).trans_eq (by ring)

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


def ValoisCall (K d M x : ℕ) :=
  ∃ v, 0 < v ∧ v ≤ M ∧ CoutilVisit boltonC v x ∧
    ∃ t, d ≤ t ∧ t < Nat.log 2 v ∧ K < 12*shortcutStep^[t] v

lemma valois_split (h : ValoisCall K d M x) :
    ValoisHead K d M x ∨ ValoisCall K d (M/2) x := by
  obtain ⟨v,p,q,g,r⟩ := h
  by_cases a : M < 2*v
  · exact Or.inl ⟨v,⟨a,q,r⟩,g⟩
  exact Or.inr ⟨v,p,by omega,g,r⟩

lemma valois_all (a : 0 < K) (b : 0 < B) (v : ValoisSlope B)
    (q : S ⊆ Icc 1 N) (g : ∀ x ∈ S, ValoisCall K d M x) :
    (S.card:ℝ) ≤ 16*B*N*valoisFee K d M := by
  induction M using Nat.strong_induction_on generalizing S with
  | ind M ih =>
    by_cases m : 0 < M
    case neg =>
      have f : S = ∅ := by
        ext x
        simp only [notMem_empty,iff_false]
        intro hx
        obtain ⟨u,p,r,_⟩ := g x hx
        omega
      rw [f,card_empty,Nat.cast_zero]
      exact mul_nonneg (by positivity) (valois_nn ..)
    let P := ValoisHead K d M
    let V := S.filter fun x => ¬P x
    have e (x) (hx : x ∈ V) : ValoisCall K d (M/2) x :=
      (valois_split (g x (mem_filter.mp hx).1)).resolve_left (mem_filter.mp hx).2
    have u := ih (M/2) (by omega) (S:=V) (fun _ hx => q (mem_filter.mp hx).1) e
    have t := u.trans (mul_le_mul_of_nonneg_left (valois_half K d M) (by positivity))
    have r := valois_octave (M:=M) (d:=d) a m b v (S:=S.filter P)
      (fun _ hx => q (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
    have f : (S.card:ℝ) = (S.filter P).card + (V.card:ℝ) := by
      exact_mod_cast (card_filter_add_card_filter_not (s:=S) P).symm
    rw [f]
    exact (add_le_add r t).trans_eq (by ring)

/-- Either charge a small head, or charge a long suffix. The target set can be infinite. -/
theorem valois_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {N K M d : ℕ} {S : Finset ℕ}, 0 < K →
      S ⊆ Icc 1 N → (∀ x ∈ S, ValoisCall K d M x) →
      (S.card:ℝ) ≤ B*N*valoisFee K d M := by
  obtain ⟨B,b,v⟩ := coutil_visit carbasine_slope
  exact ⟨16*B,by positivity,fun a q g => valois_all a b v q g⟩

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma valois_small (a : 0 < K) (n d : ℕ) :
    valoisFee K d (2*(K/2^n)) ≤ 1536/2^n := by
  refine le_trans (min_le_left ..) ?_
  have h : ((K/2^n:ℕ):ℝ)*2^n ≤ K := by exact_mod_cast Nat.div_mul_le_self K (2^n)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [h]

lemma valois_long (a : 0 < K) (n : ℕ) :
    valoisFee K (20*n) (2*K) ≤ 1536/2^n := by
  refine le_trans (min_le_right ..) ?_
  have v : Real.sqrt (24*((2*K:ℕ):ℝ)/(K:ℝ)) ≤ 7 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,show 24*(2*(K:ℝ))/K=48 by field_simp;norm_num]
    exact Real.sqrt_le_iff.mpr (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left v (valois_rate _).le) ?_
  have t : 1/(1-boltonR) ≤ (30:ℝ) := by norm_num [boltonR]
  have h := mul_le_mul (seraphine_drift n) t (div_nonneg zero_le_one (sub_nonneg.mpr seraphine_short.le))
    (by positivity)
  unfold valoisRate
  exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 7)).trans
    (by field_simp;norm_num)

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma valois_span (h : CoutilPath boltonC i x) :
    (shortcutStep^[i] x:ℝ) ≤ boltonC^i*x + 1000000 := by
  have p := h.large
  have d := carbasine_slope
  have v := (h.span d.pos d.short).2
  rw [show 1/(1-boltonC) = (1000000:ℝ) by norm_num [boltonC]] at v
  apply le_of_mul_le_mul_left _ (coutil_pos i (shortcutOddCount i x))
  have g := mul_le_mul_of_nonneg_right p (Nat.cast_nonneg x (α:=ℝ))
  exact v.trans (by linarith only [g])

lemma valois_cap (h : CoutilPath boltonC i x) (p : 2000000 ≤ shortcutStep^[i] x) :
    shortcutStep^[i] x ≤ 2*x := by
  have u := pow_le_one₀ carbasine_slope.pos.le carbasine_slope.short.le (n:=i)
  have f : (2000000:ℝ) ≤ shortcutStep^[i] x := by exact_mod_cast p
  have r := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg x (α:=ℝ))
  have g : (shortcutStep^[i] x:ℝ) ≤ 2*x := by linarith only [r,f,valois_span h]
  exact_mod_cast g

lemma valois_later (h : CoutilPath boltonC i x) (p : 2000000 ≤ shortcutStep^[i] x)
    (u : r ≤ i) : shortcutStep^[i] x ≤ 2*shortcutStep^[r] x := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [Nat.add_comm r,Function.iterate_add_apply] at p ⊢
  exact valois_cap (CoutilPath.skip (i:=r) h) p

def ValoisClean (K H n x : ℕ) :=
  x ∈ Icc 1 K ∧ ¬ CarbasineBad H x ∧ shortcutStep^[30*n] x * 2^n ≤ K ∧
  ¬ ValoisCall K 0 (2*(K/2^n)) x ∧ ¬ ValoisCall K (20*n) (2*K) x

lemma valois_clean (p : ValoisClean K H n x) (a : 2000000 ≤ H)
    (r : 50*n ≤ j) (h : ∀ t ≤ j, H < shortcutStep^[t] x) :
    12*shortcutStep^[j] x ≤ K := by
  obtain ⟨u,b,w,c,d⟩ := p
  obtain ⟨i,l,f,g⟩ := carbasine_cut x j
  let v := shortcutStep^[i] x
  have z : H < v := h i l
  have m : 0 < v := (Nat.zero_le H).trans_lt z
  have t : 2000000 ≤ v := a.trans z.le
  have y : CoutilVisit boltonC v x := ⟨i,rfl,f⟩
  have q : j-i < Nat.log 2 v := lt_of_not_ge fun k => b ⟨v,z,carbasine_long g k,y⟩
  have e : shortcutStep^[j-i] v = shortcutStep^[j] x := by
    unfold v
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]
  by_contra! s
  rw [← e] at s
  by_cases k : 30*n ≤ i
  · have x₀ := (Nat.le_div_iff_mul_le (by positivity)).mpr w
    exact c ⟨v,m,(valois_later f t k).trans (Nat.mul_le_mul_left 2 x₀),y,
      j-i,Nat.zero_le _,q,s⟩
  exact d ⟨v,m,(valois_cap f t).trans (Nat.mul_le_mul_left 2 (mem_Icc.mp u).2),y,
    j-i,by omega,q,s⟩

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma valois_date (h : CoutilPath boltonC i x) (p : 2000000 ≤ shortcutStep^[i] x) :
    i ≤ x := by
  have g : (2000000:ℝ) ≤ shortcutStep^[i] x := by exact_mod_cast p
  have f : (1000000:ℝ) ≤ boltonC^i*x := by linarith only [g,valois_span h]
  have r := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1000000) i
  have u : (1+(1:ℝ)/1000000)^i * boltonC^i ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num [boltonC]) (by norm_num [boltonC])
  have v := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg x (α:=ℝ))
  have w := mul_le_mul_of_nonneg_left f
    (by positivity : 0 ≤ (1+(1:ℝ)/1000000)^i)
  have e : (i:ℝ) ≤ x := by linarith only [v,w,r]
  exact_mod_cast e

lemma valois_entry (b : ¬CarbasineBad H x) (a : 2000000 ≤ H) :
    ∃ j ≤ 3*x, shortcutStep^[j] x ≤ H := by
  by_contra! h
  obtain ⟨i,l,f,g⟩ := carbasine_cut x (3*x)
  let v := shortcutStep^[i] x
  have z : H < v := h i l
  have p := a.trans z.le
  have k := valois_date f p
  have e : v ≤ 2*x := valois_cap f p
  have q : 3*x-i < Nat.log 2 v :=
    lt_of_not_ge fun r => b ⟨v,z,carbasine_long g r,i,rfl,f⟩
  have := Nat.log_le_self 2 v
  omega

lemma valois_cost (l : 2^(30*n) ≤ K)
    (s : S ⊆ Icc 1 K) (f : ∀ x ∈ S, K < shortcutStep^[30*n] x * 2^n) :
    (S.card:ℝ) ≤ 3*K/2^n :=
  seraphine_first l (fun _ hx => (mem_Icc.mp (s hx)).2) f

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


noncomputable def valoisMiss (K n : ℕ) :=
  (Icc 1 K).filter fun x => K < shortcutStep^[30*n] x * 2^n

noncomputable def valoisOrigins (K d M : ℕ) :=
  (Icc 1 K).filter (ValoisCall K d M)

noncomputable def valoisLoss (K H n : ℕ) :=
  carbasineBad H K ∪ valoisMiss K n ∪ valoisOrigins K 0 (2*(K/2^n)) ∪
    valoisOrigins K (20*n) (2*K)

lemma valois_good (p : x ∈ Icc 1 K) (h : x ∉ valoisLoss K H n) : ValoisClean K H n x := by
  simp only [valoisLoss,mem_union,carbasineBad,valoisMiss,valoisOrigins,mem_filter,p,
    true_and,not_or,not_lt] at h
  exact ⟨p,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

lemma valois_four (A B C D : Finset ℕ) :
    ((A ∪ B ∪ C ∪ D).card:ℝ) ≤ A.card + (B.card:ℝ) + C.card + D.card := by
  exact_mod_cast ((card_union_le (A ∪ B ∪ C) D).trans
    (Nat.add_le_add_right ((card_union_le _ C).trans
      (Nat.add_le_add_right (card_union_le A B) _)) _))

theorem valois_loss :
    ∃ B : ℝ, 0 < B ∧ ∀ {K H n m : ℕ}, 2^(30*n) ≤ K → m ≤ n → 2^(20*m) ≤ H →
      ((valoisLoss K H n).card:ℝ) ≤ B*K/2^m := by
  obtain ⟨D,a,h⟩ := carbasine_bad
  obtain ⟨F,b,v⟩ := valois_bound
  refine ⟨D+3+3072*F,by positivity,?_⟩
  intro K H n m l p q
  have k : 0 < K := lt_of_lt_of_le (by positivity) l
  have g : ((valoisMiss K n).card:ℝ) ≤ 3*K/2^n :=
    valois_cost l (filter_subset ..) fun _ hx => (mem_filter.mp hx).2
  have r (d M : ℕ) (u : valoisFee K d M ≤ 1536/2^n) :
      ((valoisOrigins K d M).card:ℝ) ≤ F*K*(1536/2^n) :=
    (v (M:=M) (d:=d) k (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)).trans
      (mul_le_mul_of_nonneg_left u (by positivity))
  have w := valois_four (carbasineBad H K) (valoisMiss K n)
    (valoisOrigins K 0 (2*(K/2^n))) (valoisOrigins K (20*n) (2*K))
  refine le_trans w ?_
  have j := add_le_add (add_le_add (add_le_add (h (N:=K) q) g)
    (r _ _ (valois_small k n 0))) (r _ _ (valois_long k n))
  refine j.trans ?_
  have f : (3+3072*F)*K/2^n ≤ (3+3072*F)*K/2^m :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) p)
  calc
    _ = D*K/2^m + (3+3072*F)*K/2^n := by ring
    _ ≤ D*K/2^m + (3+3072*F)*K/2^m := add_le_add_right f _
    _ = _ := by ring

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma baracan_step (x : ℕ) :
    ∃ l, (l = 1 ∨ l = 2) ∧ shortcutStep x = collatzStep^[l] x := by
  rcases Nat.even_or_odd x with ⟨v,rfl⟩|o
  · exact ⟨1,Or.inl rfl,by rw [← two_mul];simp [shortcutStep,collatzStep]⟩
  have j : collatzStep x = 3*x+1 := by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
  refine ⟨2,Or.inr rfl,?_⟩
  change T x = collatzStep (collatzStep x)
  rw [j,← T_odd o]
  simp [collatzStep]

lemma baracan_reach (x j : ℕ) :
    ∃ i ≤ 2*j, collatzStep^[i] x = shortcutStep^[j] x := by
  induction j generalizing x with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ j ih =>
    obtain ⟨l,p,e⟩ := baracan_step x
    obtain ⟨i,d,k⟩ := ih (shortcutStep x)
    refine ⟨i+l,by omega,?_⟩
    rw [Function.iterate_add_apply,← e,k,Function.iterate_succ_apply]

lemma baracan_up (x : ℕ) : collatzStep x ≤ 3*x+1 := by
  unfold collatzStep
  split <;> omega

lemma baracan_bridge (p : ∀ i ≤ t, H < collatzStep^[i] x) :
    ∃ j, t ≤ 2*j+1 ∧ collatzStep^[t] x ≤ 3*shortcutStep^[j] x+1 ∧
      ∀ i ≤ j, H < shortcutStep^[i] x := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    have u : H < x := p 0 (Nat.zero_le _)
    by_cases q : t ≤ 1
    · refine ⟨0,q,?_,fun i hi => by rw [show i=0 by omega];exact u⟩
      rcases Nat.eq_zero_or_pos t with a|a
      · rw [a,Function.iterate_zero_apply,Function.iterate_zero_apply];omega
      rw [show t = 1 by omega,Function.iterate_one,Function.iterate_zero_apply]
      exact baracan_up x
    obtain ⟨l,v,f⟩ := baracan_step x
    have d (i) (h : i ≤ t-l) : H < collatzStep^[i] (shortcutStep x) := by
      rw [f,← Function.iterate_add_apply]
      exact p _ (by omega)
    obtain ⟨j,a,b,c⟩ := ih (t-l) (by omega) d
    refine ⟨j+1,by omega,?_,?_⟩
    · rw [f,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : l ≤ t)] at b
      rw [Function.iterate_succ_apply]
      rwa [f]
    · intro i hi
      cases i with
      | zero => exact u
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact c i (by omega)

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma baracan_pair (x : ℕ) :
    2*(collatzStep (collatzStep x)+2) ≤ 3*(x+2) := by
  rcases Nat.even_or_odd x with h|h
  · have g := baracan_up (collatzStep x)
    rw [show collatzStep x = x/2 by rw [collatzStep,ite_eq_left h]] at g ⊢
    omega
  · have d : Even (3*x+1) := by
      rw [Nat.even_iff]
      have := Nat.odd_iff.mp h
      omega
    rw [show collatzStep x = 3*x+1 from ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    rw [collatzStep,ite_eq_left d]
    omega

lemma baracan_even (x t : ℕ) :
    (collatzStep^[2*t] x:ℝ)+2 ≤ (3/2)^t * ((x:ℝ)+2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 3/2))
    have v := baracan_pair (collatzStep^[2*t] x)
    change 2*(collatzStep^[2] (collatzStep^[2*t] x)+2) ≤ _ at v
    have q : 2*((collatzStep^[2] (collatzStep^[2*t] x):ℝ)+2) ≤
        3*((collatzStep^[2*t] x:ℝ)+2) := by exact_mod_cast v
    linarith only [q]

lemma baracan_double (d : t ≤ 2*m) (x : ℕ) :
    (collatzStep^[t] x:ℝ) ≤ 3*((3/2)^m*((x:ℝ)+2)) := by
  let i := t/2
  have v : i ≤ m := by unfold i;omega
  have q : (collatzStep^[t] x:ℝ) ≤ 3*((collatzStep^[2*i] x:ℝ)+2) := by
    have h : collatzStep^[t] x ≤ 3*(collatzStep^[2*i] x+2) := by
      rcases (show t = 2*i ∨ t = 2*i+1 by unfold i;omega) with a|a
      · rw [a];omega
      rw [a,Function.iterate_succ_apply']
      have := baracan_up (collatzStep^[2*i] x)
      omega
    exact_mod_cast h
  refine q.trans (mul_le_mul_of_nonneg_left ((baracan_even x i).trans ?_) (by norm_num))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) v) (by positivity)

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma baracan_degree (p : 6 ≤ n) :
    18*(3/2:ℝ)^(50*n)*2^(20*n) ≤ 2^(50*n) := by
  have a : ((3/2:ℝ)^50*2^20) ≤ 3/5 * 2^50 := by norm_num
  have b : 18*(3/5:ℝ)^n ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) p) (by norm_num : (0:ℝ) ≤ 18)) ?_
    norm_num
  rw [mul_assoc,pow_mul,pow_mul,pow_mul,← mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) a n) (by norm_num : (0:ℝ) ≤ 18)) ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) b

lemma baracan_low (p : 6 ≤ n) (h : x ≤ 2^(20*n)) (d : t ≤ 100*n) :
    2*collatzStep^[t] x ≤ 2^(50*n) := by
  have u := baracan_double (m:=50*n) (by omega : t ≤ 2*(50*n)) x
  have e : (x:ℝ)+2 ≤ 3*(2:ℝ)^(20*n) := by
    have q : (x:ℝ) ≤ 2^(20*n) := by exact_mod_cast h
    linarith only [q,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=20*n)]
  have w := mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ (3/2:ℝ)^(50*n))
  have g : (2:ℝ)*collatzStep^[t] x ≤ 2^(50*n) := by
    linarith only [u,w,baracan_degree p]
  exact_mod_cast g

lemma baracan_early (p : ValoisClean K H n x) (a : 2000000 ≤ H)
    (r : 100*n ≤ t) (h : ∀ i ≤ t, H < collatzStep^[i] x)
    (g : 4 ≤ K) : 2*collatzStep^[t] x ≤ K := by
  obtain ⟨j,v,b,w⟩ := baracan_bridge h
  have u := valois_clean p a (by omega : 50*n ≤ j) w
  omega

end CollatzConjecture.Ceiling.LateHighTrace

namespace CollatzConjecture.Ceiling.LateHighTrace
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


/-- The two date cutoffs select exactly the same high observations, on the same path. -/
def BaracanTrace (K n R x i : ℕ) :=
  collatzStep^[i] x ≤ R ∧ (∀ j < i, R < collatzStep^[j] x) ∧
  ∀ t, K < 2*collatzStep^[t] x → (100*n ≤ t ↔ i ≤ t)

lemma baracan_first (b : ¬CarbasineBad H x) (a : 2000000 ≤ H) (p : H ≤ R) :
    ∃ i ≤ 6*x, collatzStep^[i] x ≤ R ∧ ∀ j < i, R < collatzStep^[j] x := by
  obtain ⟨j,q,v⟩ := valois_entry b a
  obtain ⟨i,u,e⟩ := baracan_reach x j
  have t : ∃ t, collatzStep^[t] x ≤ R := ⟨i,e ▸ (v.trans p)⟩
  have w : Nat.find t ≤ i := Nat.find_min' t (e ▸ (v.trans p))
  exact ⟨Nat.find t,by omega,Nat.find_spec t,
    fun j hj => lt_of_not_ge (Nat.find_min t hj)⟩

lemma baracan_trace (u : 6 ≤ n) (k : 2^(50*n) ≤ K) (a : 2000000 ≤ H)
    (p : ValoisClean K H n x) (f : H ≤ R) (r : R ≤ 2^(20*n)) :
    ∃ i ≤ 6*x, BaracanTrace K n R x i := by
  obtain ⟨i,w,d,q⟩ := baracan_first p.2.1 a f
  refine ⟨i,w,d,q,?_⟩
  intro t h
  constructor
  · intro l
    by_contra! e
    have g : 4 ≤ K := le_trans (show 4 ≤ 2^(50*n) by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 50*n)) k
    exact h.not_ge (baracan_early p a l (fun j hj => f.trans_lt
      (q j (hj.trans_lt e))) g)
  · intro l
    by_contra! e
    have m := baracan_low u (d.trans r) (by omega : t-i ≤ 100*n)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel l] at m
    exact h.not_ge (m.trans k)

lemma BaracanTrace.shift (p : BaracanTrace K n R x i) (t : ℕ) :
    (K < 2*collatzStep^[t] x ∧ 100*n ≤ t) ↔
      ∃ j, t = j+i ∧ K < 2*collatzStep^[j] (collatzStep^[i] x) := by
  constructor
  · rintro ⟨h,g⟩
    have l := (p.2.2 t h).mp g
    refine ⟨t-i,(Nat.sub_add_cancel l).symm,?_⟩
    rwa [← Function.iterate_add_apply,Nat.sub_add_cancel l]
  · rintro ⟨j,rfl,h⟩
    rw [← Function.iterate_add_apply] at h
    exact ⟨h,(p.2.2 _ h).mpr (Nat.le_add_left ..)⟩

/-- Uniform in every floor from H through 2^(20*n), and in all future dates. -/
theorem baracan_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ {K H n m : ℕ}, 6 ≤ n → 2^(50*n) ≤ K →
      m ≤ n → 2^(20*m) ≤ H → 2000000 ≤ H →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ B*K/2^m ∧ ∀ x ∈ Icc 1 K, x ∉ E →
        ∀ R, H ≤ R → R ≤ 2^(20*n) → ∃ i ≤ 6*x, BaracanTrace K n R x i := by
  obtain ⟨B,b,v⟩ := valois_loss
  refine ⟨B,b,?_⟩
  intro K H n m u k w h a
  have l := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 30*n ≤ 50*n)).trans k
  exact ⟨valoisLoss K H n,v l w h,
    fun _ f e _ p r => baracan_trace u k a (valois_good f e) p r⟩

end CollatzConjecture.Ceiling.LateHighTrace
