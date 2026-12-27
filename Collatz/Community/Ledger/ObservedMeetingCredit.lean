import Collatz.Community.Ledger.CertifiedPrefixBalance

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
# High meetings of unresolved starts can pay for the target inequality

Use the positive probability law of PositiveFluxSampler at length L,
depth t. Take two independent draws. Let u be the probability of no
visit to 8 by ordinary date n on one arm. Let H be the probability of
a joint visit above K by that date on both arms such that the two
strictly earlier prefixes share no vertex at or below K. Dates can
differ. The paths need not have reached 8. They may lie on cycles.

* coral_finite, coral_stronger. For L>=2 and K>=4, T_K(p)<=2u^2-H
  for the full visit probabilities, improving the upper bound in
  CertifiedPrefixBalance. The new upper bound decreases in n.
* coral_magnet. For the natural densities the same bound holds with
  additive error O_a(t^(-a)) for every fixed positive integer a, all
  sufficiently large t, L>=2^(401t), and all K,n as above.
* coral_histogram. If K<=3R+3 and K<4L, H is at least the sum of
  squares of the masses in the histogram of first odd entries at
  or below R by date n. Use the original weights, even when the
  path is unresolved. The histogram needs just one pass over starts.
* coral_iff. That histogram paying for 2u^2 at cofinally large t,K
  is equivalent to all positive starts reaching 1. Its sign is open.

The key is Community CommonOrbitPower. A positive charge at a low
vertex would have to occur strictly before both dates of the high
meeting, since every later occurrence has a shared parent. The
odd-parent argument from CertifiedTargetMargin gives the histogram.
-/

namespace CollatzConjecture.Ceiling.ObservedMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance
open CertifiedTargetMargin (at_eight odd_parent)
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

/-- Meet above K by ordinary date n on both arms, with no low
    vertex already common to the two strictly earlier prefixes. -/
def CoralMeet (K n x y : ℕ) :=
  ∃ i ∈ range (n+1), ∃ j ∈ range (n+1),
    collatzStep^[i] x = collatzStep^[j] y ∧ K < collatzStep^[i] x ∧
    ∀ a ∈ range i, ∀ b ∈ range j,
      collatzStep^[a] x = collatzStep^[b] y → K < collatzStep^[a] x

lemma coral_mono (h : n ≤ m) (p : CoralMeet K n x y) : CoralMeet K m x y := by
  obtain ⟨i,u,j,v,w⟩ := p
  have a := range_mono (Nat.succ_le_succ h)
  exact ⟨i,a u,j,a v,w⟩

lemma coral_common (p : CoralMeet K n x y) : (Common x y).Nonempty := by
  obtain ⟨i,_,j,_,e,_⟩ := p
  exact ⟨_,⟨i,rfl⟩,j,e.symm⟩

lemma coral_before (p : 0 < delta (Common x y) z) {w : ℕ} (a : w ∈ Common x y)
    (b : w ≠ z) (u : collatzStep^[i] r = w) (v : collatzStep^[j] r = z) :
    j < i := by
  by_contra h
  have l : i < j := lt_of_le_of_ne (by omega) (by rintro rfl; exact b (u.symm.trans v))
  have g : collatzStep^[j-i-1+1] w = z := by
    rw [← u,← Function.iterate_add_apply,show j-i-1+1+i=j by omega,v]
  rw [Function.iterate_succ_apply'] at g
  exact p.not_ge (delta_nonpos_of_feeder
    ⟨_,feeder_iff.mpr ⟨common_forward a ⟨_,rfl⟩,g⟩⟩)

lemma coral_excludes (p : CoralMeet K n x y) (l : z ≤ K) :
    delta (Common x y) z ≤ 0 := by
  by_contra! h
  have v : z ∈ Common x y := by
    by_contra b
    exact h.ne' (delta_absent b)
  obtain ⟨⟨a,u⟩,⟨b,w⟩⟩ := v
  obtain ⟨i,_,j,_,e,s,t⟩ := p
  have d : collatzStep^[i] x ∈ Common x y := ⟨⟨i,rfl⟩,j,e.symm⟩
  have c := (l.trans_lt s).ne'
  exact (show collatzStep^[a] x ≤ K by rwa [u]).not_gt (t a (mem_range.mpr (coral_before h d c rfl u))
    b (mem_range.mpr (coral_before h d c e.symm w)) (u.trans w.symm))

lemma coral_single (p : CoralMeet K n x y) :
    headSum K (Common x y) ≤ 1 := by
  have v : gain K (Common x y) = 0 := by
    refine sum_eq_zero fun z r => ?_
    obtain ⟨a,b⟩ := mem_filter.mp r
    exact (b.not_ge (coral_excludes p (Nat.le_of_lt_succ (mem_range.mp a)))).elim
  rw [headSum_eq,v,zero_add]
  exact (loss_bounds K x y).2

end CollatzConjecture.Ceiling.ObservedMeetingCredit

namespace CollatzConjecture.Ceiling.ObservedMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance
open CertifiedTargetMargin (at_eight odd_parent)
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

lemma coral_home (p : CoralMeet K n x y) (u : 4 < x) (v : 4 < y) (h : One x ∨ One y) :
    pearlScore K (Common x y) ≤ -1 := by
  have b := same_one (common_nonempty.mp (coral_common p))
  have a : One x := h.elim id b.mpr
  have d : 8 ∈ Common x y := ⟨at_eight u a,at_eight v (b.mp a)⟩
  rw [pearlScore,flag_yes d]
  linarith only [coral_single p]

lemma coral_upper (u : 4 < x) (v : 4 < y) (K n : ℕ) :
    pearlScore K (Common x y) ≤
      2*((1-flag (PearlHit n x))*(1-flag (PearlHit n y))) - flag (CoralMeet K n x y) := by
  by_cases b : PearlHit n x ∨ PearlHit n y
  · have a := b.imp (pearl_known n x) (pearl_known n y)
    have z : (1-flag (PearlHit n x))*(1-flag (PearlHit n y)) = 0 := by
      rcases b with b|b <;> simp only [flag_yes b,sub_self,zero_mul,mul_zero]
    rw [z,mul_zero,zero_sub]
    by_cases q : CoralMeet K n x y
    · rw [flag_yes q]
      exact coral_home q u v a
    rw [flag_no q,neg_zero]
    exact pearl_home K u v a
  obtain ⟨a,b⟩ := not_or.mp b
  rw [flag_no a,flag_no b,sub_zero,mul_one,mul_one]
  by_cases q : CoralMeet K n x y
  · rw [flag_yes q,pearlScore]
    linarith only [coral_single q,(flag_bounds (8 ∈ Common x y)).1]
  rw [flag_no q,sub_zero]
  exact pearl_ceiling ..

noncomputable def coralCredit (L t n K : ℕ) :=
  pearlPair L t (fun x y => flag (CoralMeet K n x y))

noncomputable def coralBill (L t n K : ℕ) :=
  2*(1-foamRead L t (PearlHit n))^2-coralCredit L t n K

theorem coral_finite (k : 4 ≤ K) (l : 2 ≤ L) (t n : ℕ) :
    targetExcess K (foamVisits L t) ≤ coralBill L t n K := by
  have g : 1-foamRead L t (PearlHit n) = sprayMean L t (fun x => 1-flag (PearlHit n x)) := by
    rw [spray_minus,spray_one (by omega : 0 < L),foamRead]
  rw [← pearl_full,← pearl_score k,pearlTest,coralBill,g,sq,← pearl_product,
    ← pearl_scale,coralCredit,← pearl_sub]
  simp only [flag_yes True.intro,one_mul]
  exact pearl_order L t fun x y hx hy => coral_upper (by omega) (by omega) K n

end CollatzConjecture.Ceiling.ObservedMeetingCredit

namespace CollatzConjecture.Ceiling.ObservedMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance
open CertifiedTargetMargin (at_eight odd_parent)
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

lemma coral_witness (p : 0 < delta (Common x y) z) (h : K < z)
    (a : PearlHit n x) (b : PearlHit n y) : CoralMeet K n x y := by
  obtain ⟨i,u,v⟩ := a
  obtain ⟨j,f,g⟩ := b
  have t : 8 ∈ Common x y := ⟨⟨i,v⟩,j,g⟩
  have r : z ∈ Common x y := by
    by_contra e
    exact p.ne' (delta_absent e)
  have w : (∃ i ∈ range (n+1), collatzStep^[i] x=z) ∧
      (∃ j ∈ range (n+1), collatzStep^[j] y=z) := by
    by_cases c : 8 = z
    · exact ⟨⟨i,u,v.trans c⟩,j,f,g.trans c⟩
    obtain ⟨⟨m,s⟩,⟨l,d⟩⟩ := r
    exact ⟨⟨m,mem_range.mpr ((coral_before p t c v s).trans (mem_range.mp u)),s⟩,
      l,mem_range.mpr ((coral_before p t c g d).trans (mem_range.mp f)),d⟩
  obtain ⟨⟨m,d,s⟩,⟨l,e,q⟩⟩ := w
  refine ⟨m,d,l,e,s.trans q.symm,h.trans_eq s.symm,?_⟩
  intro i hi j _ t
  by_contra a
  have o : collatzStep^[i] x ∈ Common x y := ⟨⟨i,rfl⟩,j,t.symm⟩
  have c := (le_of_not_gt a).trans_lt h
  exact (mem_range.mp hi).asymm (coral_before p o c.ne rfl s)

lemma coral_exact (k : 4 ≤ K) (a : PearlHit n x) (b : PearlHit n y) :
    pearlScore K (Common x y) = -flag (CoralMeet K n x y) := by
  have v : 8 ∈ Common x y := by
    obtain ⟨i,_,u⟩ := a
    obtain ⟨j,_,w⟩ := b
    exact ⟨⟨i,u⟩,j,w⟩
  have l := pearl_floor k x y
  by_cases h : CoralMeet K n x y
  · rw [flag_yes h]
    refine le_antisymm ?_ l
    rw [pearlScore,flag_yes v]
    linarith only [coral_single h]
  rw [flag_no h,neg_zero]
  obtain ⟨z,e⟩ := head_exists (Or.inr (eight_forces_fork v))
  have g : z ≤ K := le_of_not_gt fun t => h (coral_witness (by rw [e];norm_num) t a b)
  have d : 1 ≤ gain K (Common x y) := by
    exact e.ge.trans (single_le_sum (f:=delta (Common x y))
      (fun _ q => (mem_filter.mp q).2.le) (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le g),by rw [e];norm_num⟩))
  have f : 1 ≤ loss K (Common x y) := by
    have r := delta_four x y
    rw [flag_yes v] at r
    rw [loss,← sum_neg_distrib]
    refine le_trans (by rw [r,neg_neg] : 1 ≤ -delta (Common x y) 4)
      (single_le_sum (f:=fun i => -delta (Common x y) i)
      (fun _ q => neg_nonneg.mpr (mem_filter.mp q).2.le)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [r];norm_num⟩))
  rw [pearlScore,flag_yes v,headSum_eq]
  linarith only [d,f,(gain_bounds K x y).2,(loss_bounds K x y).2]

end CollatzConjecture.Ceiling.ObservedMeetingCredit

namespace CollatzConjecture.Ceiling.ObservedMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance
open CertifiedTargetMargin (at_eight odd_parent)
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

/-- The probability of a high meeting includes the entire credit
    from completed paths and possibly some more. -/
theorem coral_credit (k : 4 ≤ K) (L t n : ℕ) :
    -targetExcess K (pearlPrefix L t n) ≤ coralCredit L t n K := by
  rw [pearl_prefix,← pearl_score k,← pearl_neg,pearlTest,coralCredit]
  refine pearl_order L t fun x y _ _ => ?_
  by_cases a : PearlHit n x
  · by_cases b : PearlHit n y
    · rw [flag_yes a,flag_yes b,one_mul,one_mul,coral_exact k a b,neg_neg]
    rw [flag_no b,mul_zero,zero_mul]
    exact (flag_bounds _).1
  rw [flag_no a,zero_mul,zero_mul]
  exact (flag_bounds _).1

lemma coral_stronger (k : 4 ≤ K) (L t n : ℕ) :
    coralBill L t n K ≤ pearlHi L t n K := by
  unfold coralBill pearlHi
  linarith only [coral_credit k L t n]

theorem coral_nested (l : 0 < L) (K t : ℕ) (h : n ≤ m) :
    coralBill L t m K ≤ coralBill L t n K := by
  refine sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sub_nonneg.mpr (pearl_prob l t m))
    (sub_le_sub_left (pearl_mass_mono L t h) 1) 2) (by norm_num)) ?_
  refine pearl_order L t fun x y _ _ => ?_
  by_cases p : CoralMeet K n x y
  · rw [flag_yes p,flag_yes (coral_mono h p)]
  rw [flag_no p]
  exact (flag_bounds _).1

/-- Guaranteed upper bound using just the frequency of reaching 8
    and the probability of one witnessed meeting. -/
theorem coral_magnet (p : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ K ≥ 4, ∀ n : ℕ,
      targetExcess K f ≤ coralBill L t n K + B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := foam_magnet p a u
  refine ⟨B,h,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with t w q L l K k n
  have g : 2 ≤ L := le_trans (Nat.le_self_pow (by omega : 401*t ≠ 0) 2) l
  linarith only [coral_finite k g t n,(abs_le.mp (w L l K)).1]

end CollatzConjecture.Ceiling.ObservedMeetingCredit

namespace CollatzConjecture.Ceiling.ObservedMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance
open CertifiedTargetMargin (at_eight odd_parent)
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

/-- The first small odd entry must be visible by the chosen date. -/
def CoralLand (R n a x : ℕ) :=
  a ≤ R ∧ Odd a ∧ ∃ i ∈ range (n+1), collatzStep^[i] x = a ∧
    ∀ j ∈ range i, ¬(collatzStep^[j] x ≤ R ∧ Odd (collatzStep^[j] x))

lemma coral_unique {b : ℕ} (p : CoralLand R n a x) (q : CoralLand R n b x) : a = b := by
  obtain ⟨s,t,i,_,u,v⟩ := p
  obtain ⟨c,d,j,_,e,f⟩ := q
  rcases lt_trichotomy i j with l|l|l
  · exact (f _ (mem_range.mpr l) (by rw [u]; exact ⟨s,t⟩)).elim
  · subst j
    exact u.symm.trans e
  exact (v _ (mem_range.mpr l) (by rw [e]; exact ⟨c,d⟩)).elim

lemma coral_branch (k : K ≤ 3*R+3) (hx : K < x) (hy : K < y)
    (u : ∀ a ∈ range i, ¬(collatzStep^[a] x ≤ R ∧ Odd (collatzStep^[a] x)))
    (v : ∀ b ∈ range j, ¬(collatzStep^[b] y ≤ R ∧ Odd (collatzStep^[b] y)))
    (m : i ≤ n) (l : j ≤ n) (e : collatzStep^[i] x = collatzStep^[j] y) :
    CoralMeet K n x y := by
  let Q (a : ℕ) := ∃ b ≤ j, collatzStep^[a] x = collatzStep^[b] y
  have q : ∃ a, Q a := ⟨i,j,le_rfl,e⟩
  let a := Nat.find q
  have g : a ≤ i := Nat.find_min' q ⟨j,le_rfl,e⟩
  obtain ⟨b,h,t⟩ := show Q a from Nat.find_spec q
  have f (r : ℕ) (s : r < a) (d : ℕ) (w : d ≤ j) :
      collatzStep^[r] x ≠ collatzStep^[d] y :=
    fun z => Nat.find_min q s ⟨d,w,z⟩
  refine ⟨a,mem_range.mpr (by omega),b,mem_range.mpr (by omega),t,?_,?_⟩
  · by_contra! p
    have d : 0 < a := Nat.pos_of_ne_zero (by intro r;rw [r,Function.iterate_zero_apply] at p;omega)
    have w : 0 < b := Nat.pos_of_ne_zero (by
      intro r
      rw [t,r,Function.iterate_zero_apply] at p
      omega)
    have z := f (a-1) (by omega) (b-1) (by omega)
    have s := odd_parent (p.trans k) z
      (by rw [← Function.iterate_succ_apply' collatzStep, Nat.succ_eq_add_one,Nat.sub_add_cancel d])
      (by rw [← Function.iterate_succ_apply' collatzStep, Nat.succ_eq_add_one,Nat.sub_add_cancel w,t])
    exact s.elim (u _ (mem_range.mpr (by omega))) (v _ (mem_range.mpr (by omega)))
  exact fun r s d w z => (f r (mem_range.mp s) d ((mem_range.mp w).le.trans h) z).elim

lemma coral_links (k : K ≤ 3*R+3) (hx : K < x) (hy : K < y)
    (p : CoralLand R n a x) (q : CoralLand R n a y) :
    CoralMeet K n x y := by
  obtain ⟨_,_,i,u,s,d⟩ := p
  obtain ⟨_,_,j,v,t,f⟩ := q
  exact coral_branch k hx hy d f (Nat.le_of_lt_succ (mem_range.mp u))
    (Nat.le_of_lt_succ (mem_range.mp v)) (s.trans t.symm)

end CollatzConjecture.Ceiling.ObservedMeetingCredit

namespace CollatzConjecture.Ceiling.ObservedMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance
open CertifiedTargetMargin (at_eight odd_parent)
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

noncomputable def coralBins (L t n R a : ℕ) :=
  foamRead L t (CoralLand R n a)

lemma coral_diagonal (k : K ≤ 3*R+3) (u : K < x) (v : K < y) (n : ℕ) (S : Finset ℕ) :
    (∑ a ∈ S, flag (CoralLand R n a x)*flag (CoralLand R n a y)) ≤
      flag (CoralMeet K n x y) := by
  by_cases b : ∃ a ∈ S, CoralLand R n a x ∧ CoralLand R n a y
  · obtain ⟨a,p,h,d⟩ := b
    rw [sum_eq_single_of_mem a p,flag_yes h,flag_yes d,flag_yes (coral_links k u v h d),one_mul]
    intro z _ e
    rw [flag_no (show ¬CoralLand R n z x from fun i => e (coral_unique i h)),zero_mul]
  have z (a : ℕ) (p : a ∈ S) :
      flag (CoralLand R n a x)*flag (CoralLand R n a y) = 0 := by
    by_cases h : CoralLand R n a x
    · rw [flag_no (show ¬CoralLand R n a y from fun g => b ⟨a,p,h,g⟩),mul_zero]
    rw [flag_no h,zero_mul]
  rw [sum_eq_zero z]
  exact (flag_bounds _).1

lemma coral_squares (L t n R : ℕ) (S : Finset ℕ) :
    (∑ a ∈ S, coralBins L t n R a ^ 2) =
      pearlPair L t (fun x y => ∑ a ∈ S,
        flag (CoralLand R n a x)*flag (CoralLand R n a y)) := by
  rw [pearl_sum L t S (fun a x y => flag (CoralLand R n a x)*flag (CoralLand R n a y))]
  refine sum_congr rfl fun a _ => ?_
  rw [pearl_product,sq]
  rfl

/-- Count a single histogram instead of testing all pairs. The
    starts in a bin need not have reached 8 by the deadline. -/
theorem coral_histogram (k : K ≤ 3*R+3) (l : K < 4*L) (t n : ℕ) (S : Finset ℕ) :
    (∑ a ∈ S, coralBins L t n R a ^ 2) ≤ coralCredit L t n K := by
  rw [coral_squares]
  exact pearl_order L t fun x y u v => coral_diagonal k (l.trans_le u) (l.trans_le v) n S

theorem coral_price (k : K ≤ 3*R+3) (l : K < 4*L) (t n : ℕ) (S : Finset ℕ) :
    (∑ a ∈ S, coralBins L t n R a)^2 ≤ S.card*coralCredit L t n K := by
  have v := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (coralBins L t n R)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at v
  exact v.trans (mul_le_mul_of_nonneg_left (coral_histogram k l t n S) (by positivity))

end CollatzConjecture.Ceiling.ObservedMeetingCredit

namespace CollatzConjecture.Ceiling.ObservedMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance
open CertifiedTargetMargin (at_eight odd_parent)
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

/-- A cofinal upper sign for observed meetings suffices. -/
theorem coral_criterion (h : ∀ A : ℕ, ∃ t ≥ A, ∃ L ≥ 2^(401*t), ∃ K ≥ A, ∃ n : ℕ,
    2*(1-foamRead L t (PearlHit n))^2 ≤ coralCredit L t n K) :
    ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨b,p⟩ := density_list
  rw [← target_test p]
  intro J
  apply sub_nonpos.mp
  change targetExcess J b ≤ 0
  by_contra! hJ
  obtain ⟨B,_,w⟩ := coral_magnet p 1 (by decide)
  have e : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,r⟩ := eventually_atTop.1 (w.and (e.eventually (gt_mem_nhds hJ)))
  obtain ⟨t,a,L,l,K,k,n,g⟩ := h (max 4 (max J N))
  obtain ⟨i,u⟩ := r t (by omega)
  have v := i L l K (by omega) n
  rw [pow_one,coralBill] at v
  have b₀ : targetExcess J b ≤ targetExcess K b := excess_mono_list b (by omega : J ≤ K)
  change B/(t:ℝ) < targetExcess J b at u
  linarith only [v,g,b₀,u]

/-- Every ingredient of this test can be obtained from a single
    histogram and a single count of hits of 8. -/
theorem coral_iff :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ↔
    ∀ A : ℕ, ∃ t ≥ A, ∃ L ≥ 2^(401*t), ∃ K ≥ A, K < 4*L ∧ ∃ R : ℕ, K ≤ 3*R+3 ∧ ∃ n : ℕ,
      2*(1-foamRead L t (PearlHit n))^2 ≤ ∑ a ∈ range (R+1), coralBins L t n R a ^ 2 := by
  constructor
  · intro h A
    let L : ℕ := max 2 (max (2^(401*A)) (A+1))
    have l : 2 ≤ L := by unfold L;omega
    obtain ⟨n,v⟩ := (pearl_settled l A h).exists
    refine ⟨A,le_rfl,L,by unfold L;omega,A,le_rfl,by unfold L;omega,A,by omega,n,?_⟩
    rw [v,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  intro h
  refine coral_criterion fun A => ?_
  obtain ⟨t,p,L,l,K,k,u,R,r,n,b⟩ := h A
  exact ⟨t,p,L,l,K,k,n,b.trans (coral_histogram r u t n _)⟩

end CollatzConjecture.Ceiling.ObservedMeetingCredit
