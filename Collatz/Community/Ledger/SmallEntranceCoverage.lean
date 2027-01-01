import Collatz.Community.Ledger.SparseEntranceCriterion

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
# Intersecting small starts with the shortcut image

In response to Matthew Hart's small-seed proposal in #general
(82b259ccf2b34044be0311fbfd7ee3c6), following n-16ba4bef50.

Compute the ordinary linear excess on the same box [1,H], changing
only the sample to [1,R]. Keep every target except 4 where this
excess is positive. This is muslinList R H, of size at most R.

* muslin_pad and muslin_budget. A unit u has an odd inverse unit
  within four steps and any odd inverse within two. With 4t <= s+d
  find w > 0 with T^s w = u and 3^t w <= 2^(s+d) u.
* muslin_seed. If 3R+1 <= 2*3^t and 4t <= k, every odd unit hit
  from [1,R] inside [1,2^k] lies in T^k([1,2^k]).
* muslin_select. Every positive row of the small sample has an odd
  source in the image or a multiple of three no greater than R.
* muslin_outer. At k=2r intersecting this list with the image list
  from SparseEntranceCriterion removes no exterior charge.
* muslin_extra. On any sublist the additional lost sum of full
  sample squares is at most (k+1)2^k. Only doubling ancestors can
  reach a positive multiple of three.

These bounds address the intersection. They give no decay assertion
for the maximum on the retained rows.
-/

namespace CollatzConjecture.Ceiling.SmallEntranceCoverage
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance ShortcutImageBound SparseEntranceCriterion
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

/-- A shortcut predecessor block ending in an odd inverse. -/
lemma muslin_lift (a : 1 ≤ i) (h : 2^i*y % 3 = 1) (p : 0 < y) :
    let x := (2^i*y-1)/3
    0 < x ∧ T^[i] x = y ∧ 3*x+1 = 2^i*y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [pow_succ',mul_assoc] at h ⊢
  have b : 0 < 2^j*y := by positivity
  have o : Odd ((2*(2^j*y)-1)/3) := Nat.odd_iff.mpr (by omega)
  refine ⟨by omega,?_,by omega⟩
  rw [Function.iterate_succ_apply]
  have t : T ((2*(2^j*y)-1)/3) = 2^j*y := by
    rw [T,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
    omega
  rw [t]
  exact shortcutIterate_two_pow_mul _ _

lemma muslin_short (p : 0 < y) (q : y%3 ≠ 0) :
    ∃ i ≤ 2, ∃ x, 0 < x ∧ T^[i] x = y ∧ 3*x ≤ 2^i*y := by
  have a : ∃ i ≤ 2, 1 ≤ i ∧ 2^i*y%3 = 1 := by
    by_cases h : y % 3 = 1
    · exact ⟨2,le_rfl,by decide,by norm_num;omega⟩
    exact ⟨1,by decide,le_rfl,by norm_num;omega⟩
  obtain ⟨i,h,b,t⟩ := a
  obtain ⟨u,v,z⟩ := muslin_lift b t p
  exact ⟨i,h,_,u,v,Nat.le_of_succ_le z.le⟩

lemma muslin_unit (p : 0 < y) (q : y % 3 ≠ 0) :
    ∃ i ≤ 4, ∃ x, 0 < x ∧ x%3 ≠ 0 ∧ T^[i] x = y ∧ 3*x ≤ 2^i*y := by
  have a : ∃ i ≤ 4, 1 ≤ i ∧ (2^i*y%9 = 4 ∨ 2^i*y%9 = 7) := by
    by_cases h : y%9 = 1 ∨ y%9 = 4
    · exact ⟨2,by decide,by decide,by norm_num;omega⟩
    by_cases b : y%9 = 2 ∨ y%9 = 8
    · exact ⟨1,by decide,le_rfl,by norm_num;omega⟩
    by_cases c : y%9 = 5
    · exact ⟨3,by decide,by decide,by norm_num;omega⟩
    have l : y%9 = 7 := by
      have e : y%9%3 = y%3 := Nat.mod_mod_of_dvd _ (by decide)
      omega
    exact ⟨4,le_rfl,by decide,by norm_num;omega⟩
  obtain ⟨i,h,b,t⟩ := a
  obtain ⟨u,v,z⟩ := muslin_lift (y:=y) b (by omega) p
  exact ⟨i,h,_,u,by omega,v,Nat.le_of_succ_le z.le⟩

end CollatzConjecture.Ceiling.SmallEntranceCoverage

namespace CollatzConjecture.Ceiling.SmallEntranceCoverage
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance ShortcutImageBound SparseEntranceCriterion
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

lemma muslin_pad (p : 0 < y) (q : y%3 ≠ 0) (a : 4*t ≤ s+2) :
    ∃ w, 0 < w ∧ T^[s] w = y ∧ 3^t*w ≤ 2^s*y := by
  induction t generalizing s y with
  | zero =>
    exact ⟨2^s*y,by positivity,shortcutIterate_two_pow_mul _ _,by simp⟩
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      obtain ⟨i,b,x,u,v,e⟩ := muslin_short p q
      have l : i ≤ s := by omega
      refine ⟨2^(s-i)*x,by positivity,?_,?_⟩
      · have d : T^[s-i] (2^(s-i)*x) = x := shortcutIterate_two_pow_mul _ _
        exact (show T^[s] (2^(s-i)*x) = T^[i] (T^[s-i] (2^(s-i)*x)) by
          rw [← Function.iterate_add_apply,Nat.add_sub_of_le l]).trans (by rw [d,v])
      calc
        _ = 2^(s-i)*(3*x) := by ring
        _ ≤ 2^(s-i)*(2^i*y) := Nat.mul_le_mul_left _ e
        _ = _ := by rw [← mul_assoc,Nat.pow_sub_mul_pow _ l]
    obtain ⟨i,b,x,u,c,v,e⟩ := muslin_unit p q
    have l : i ≤ s := by omega
    obtain ⟨w,n,g,j⟩ := ih u c (s:=s-i) (by omega)
    refine ⟨w,n,?_,?_⟩
    · rw [← v,← g,← Function.iterate_add_apply,Nat.add_sub_of_le l]
    calc
      _ = 3*(3^t*w) := by ring
      _ ≤ 3*(2^(s-i)*x) := Nat.mul_le_mul_left _ j
      _ = 2^(s-i)*(3*x) := by ring
      _ ≤ 2^(s-i)*(2^i*y) := Nat.mul_le_mul_left _ e
      _ = _ := by rw [← mul_assoc,Nat.pow_sub_mul_pow _ l]

theorem muslin_budget (p : 0 < y) (q : y%3 ≠ 0) (a : 4*t ≤ s+d) :
    ∃ w, 0 < w ∧ T^[s] w = y ∧ 3^t*w ≤ 2^(s+d)*y := by
  induction t generalizing d with
  | zero =>
    refine ⟨2^s*y,by positivity,shortcutIterate_two_pow_mul _ _,?_⟩
    rw [pow_zero,one_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  | succ t ih =>
    by_cases l : d < 2
    · obtain ⟨w,h,b,e⟩ := muslin_pad p q (t:=t+1) (s:=s) (by omega)
      exact ⟨w,h,b,e.trans <| Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega))⟩
    obtain ⟨w,h,b,e⟩ := ih (d:=d-2) (by omega)
    refine ⟨w,h,b,?_⟩
    calc
      _ = 3*(3^t*w) := by ring
      _ ≤ 2^2*(2^(s+(d-2))*y) := Nat.mul_le_mul (by decide) e
      _ = _ := by rw [← mul_assoc,← pow_add,show 2+(s+(d-2))=s+d by omega]

end CollatzConjecture.Ceiling.SmallEntranceCoverage

namespace CollatzConjecture.Ceiling.SmallEntranceCoverage
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance ShortcutImageBound SparseEntranceCriterion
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

lemma muslin_forward (p : 0 < x) (q : x%3 ≠ 0) (b : x ≤ 3^t) (h : 4*t ≤ k)
    (l : d ≤ k) : T^[d] x ∈ flannelImage k := by
  obtain ⟨w,u,g,a⟩ := muslin_budget p q (s:=k-d) (d:=d) (t:=t) (by omega)
  rw [Nat.sub_add_cancel l] at a
  have v : w ≤ 2^k := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < (3:ℕ)) t)
    exact a.trans ((Nat.mul_le_mul_left _ b).trans_eq (mul_comm _ _))
  refine mem_image.mpr ⟨w,mem_Icc.mpr ⟨u,v⟩,?_⟩
  rw [← g,← Function.iterate_add_apply,Nat.add_sub_of_le l]

lemma muslin_small (p : 0 < x) (b : x ≤ R) (a : 3*R+1 ≤ 2*3^t) (h : 4*t ≤ k)
    (l : d ≤ k) (v : T^[d] x % 3 ≠ 0) : T^[d] x ∈ flannelImage k := by
  induction d generalizing x with
  | zero =>
    exact muslin_forward p v (show x ≤ 3^t by omega) h l
  | succ d ih =>
    rw [Function.iterate_succ_apply] at v ⊢
    have q : 0 < T x := shortcutStep_pos p
    have u : 2*T x ≤ 3*x+1 := two_mul_shortcutStep_le x
    by_cases c : T x % 3 ≠ 0
    · exact muslin_forward q c (show T x ≤ 3^t by omega) h (by omega)
    have e : T x ≤ x := by
      simp only [T,Nat.even_iff] at c ⊢
      split at c <;> split <;> omega
    exact ih q (e.trans b) (by omega) v

/-- Every odd unit hit from these small starts lies in the shortcut image. -/
theorem muslin_seed (p : 0 < x) (b : x ≤ R) (a : 3*R+1 ≤ 2*3^t) (h : 4*t ≤ k)
    (o : Odd y) (q : y%3 ≠ 0) (v : Inside (2^k) x y) : y ∈ flannelImage k := by
  obtain ⟨i,u,l⟩ := v
  obtain ⟨j,rfl,g⟩ := flannel_walk o u l
  rcases le_total j k with c|c
  · exact muslin_small p b a h c q
  exact mem_image.mpr ⟨T^[j-k] x,mem_Icc.mpr ⟨shortcutIterate_pos p _,g _ (by omega)⟩,
    by rw [← Function.iterate_add_apply,Nat.add_sub_of_le c]⟩

end CollatzConjecture.Ceiling.SmallEntranceCoverage

namespace CollatzConjecture.Ceiling.SmallEntranceCoverage
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance ShortcutImageBound SparseEntranceCriterion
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

lemma muslin_hit (b : 0 < visits N H y) : ∃ x ∈ Icc 1 N, Inside H x y := by
  by_contra! h
  have t : visits N H y = 0 := by
    unfold visits
    refine sum_eq_zero fun x p => ?_
    exact Frontier.unmarked fun q => h x p (mem_path.mp q)
  exact b.ne' t

lemma muslin_down (q : y%3 = 0) (o : Odd y) (a : Inside H x y) :
    ∃ j, x = 2^j * y := by
  obtain ⟨i,u,l⟩ := a
  obtain ⟨j,s,_⟩ := flannel_walk o u l
  have t := flannel_three_back (s.symm ▸ q : T^[j] x % 3 = 0)
  rw [s] at t
  exact ⟨j,t⟩

lemma muslin_le (q : y%3 = 0) (o : Odd y) (a : Inside H x y) : y ≤ x := by
  obtain ⟨j,e⟩ := muslin_down q o a
  rw [e]
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma muslin_doubles (q : y%3 = 0) (o : Odd y) (l : N ≤ 2^k) (H : ℕ) :
    visits N H y ≤ (k:ℝ)+1 := by
  let A := (range (k+1)).image (fun i => 2^i*y)
  have a : ((Icc 1 N).filter (fun x => y ∈ path H x)) ⊆ A := by
    intro x h
    obtain ⟨p,t⟩ := mem_filter.mp h
    obtain ⟨j,e⟩ := muslin_down q o (mem_path.mp t)
    have b : 0 < y := Nat.pos_of_ne_zero (by intro s;subst y;norm_num at o)
    have u : 2^j ≤ 2^k := (Nat.le_mul_of_pos_right _ b).trans
      ((le_of_eq e.symm).trans ((mem_Icc.mp p).2.trans l))
    exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u)),e.symm⟩
  rw [flannel_visits]
  have z : A.card ≤ k+1 := card_image_le.trans (card_range _).le
  exact_mod_cast (card_le_card a).trans z

theorem muslin_select (v : z ∈ ginghamRows (2^k)) (l : 0 < ginghamBill R (2^k) z)
    (a : 3*R+1 ≤ 2*3^t) (h : 4*t ≤ k) :
    ∃ m, Odd m ∧ 1 < m ∧ m ≤ 2^k ∧ z = 3*m+1 ∧
      (m ∈ flannelImage k ∨ (m%3 = 0 ∧ m ≤ R)) := by
  obtain ⟨m,o,u,b,rfl⟩ := gingham_source v l
  obtain ⟨x,g,w⟩ := muslin_hit (l.trans_le (gingham_cap R _ o))
  obtain ⟨c,d⟩ := mem_Icc.mp g
  refine ⟨m,o,u,b,rfl,?_⟩
  by_cases q : m%3 = 0
  · exact Or.inr ⟨q,(muslin_le q o w).trans d⟩
  exact Or.inl (muslin_seed c d a h o q w)

end CollatzConjecture.Ceiling.SmallEntranceCoverage

namespace CollatzConjecture.Ceiling.SmallEntranceCoverage
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance ShortcutImageBound SparseEntranceCriterion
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

/-- Hart's list of exits and off-cycle entrances from starts through R.
    The same linear formula computes it, with a smaller first argument. -/
noncomputable def muslinList (R H : ℕ) :=
  (ginghamRows H).filter fun z => 0 < ginghamBill R H z

lemma muslin_sub (R H : ℕ) : muslinList R H ⊆ ginghamRows H := filter_subset ..

lemma muslin_beyond (a : 3*R+1 ≤ 2*3^t) (h : 4*t ≤ k) : 3*R+1 ≤ 2^k := by
  by_cases b : t = 0
  · subst t
    norm_num at a
    have := Nat.one_le_pow k 2 (by decide)
    omega
  calc
    _ ≤ _ := a
    _ ≤ 2^t*3^t := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    _ = 6^t := by rw [← mul_pow];norm_num
    _ ≤ 2^(4*t) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

lemma muslin_miss (s : z ∈ muslinList R (gabardineN r)) (u : z ∈ S)
    (b : z ∉ gabardineKeep r S) (a : 3*R+1 ≤ 2*3^t) (h : 4*t ≤ 2*r) :
    z ≤ 3*R+1 ∧ ginghamBill (gabardineN r) (gabardineN r) z ≤ (↑(2*r:ℕ):ℝ)+1 := by
  obtain ⟨p,q⟩ := mem_filter.mp s
  obtain ⟨m,o,d,e,rfl,g⟩ := muslin_select p q a h
  rcases g with g|⟨c,l⟩
  · exact False.elim (b (gabardine_in (mem_filter.mpr ⟨g,o,d,e⟩) u))
  exact ⟨by omega,(gingham_cap _ _ o).trans (muslin_doubles c o le_rfl _)⟩

/-- On exterior rows there is no loss at all in intersecting with D. -/
theorem muslin_outer (a : 3*R+1 ≤ 2*3^t) (h : 4*t ≤ 2*r) :
    muslinList R (gabardineN r) ∩ ginghamOuter (gabardineN r) ⊆
      gabardineKeep r (ginghamOuter (gabardineN r)) := by
  intro z p
  obtain ⟨s,u⟩ := mem_inter.mp p
  by_contra b
  exact (mem_filter.mp u).2.not_ge ((muslin_miss s u b a h).1.trans (muslin_beyond a h))

theorem muslin_extra (a : 3*R+1 ≤ 2*3^t) (h : 4*t ≤ 2*r)
    (s : S ⊆ muslinList R (gabardineN r)) :
    let N := gabardineN r
    ginghamSum N N S - ginghamSum N N (gabardineKeep r S) ≤ ((↑(2*r:ℕ):ℝ)+1) * N := by
  exact (gingham_loss le_rfl (gabardine_subrange (s.trans (muslin_sub ..)))
    (gabardine_sub r S) (by positivity : 0 ≤ (↑(2*r:ℕ):ℝ)+1)
    (fun z hz e => (muslin_miss (s hz) hz e a h).2)).2

end CollatzConjecture.Ceiling.SmallEntranceCoverage

namespace CollatzConjecture.Ceiling.SmallEntranceCoverage
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier LinearEntranceBalance ShortcutImageBound SparseEntranceCriterion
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

lemma muslin_positive (p : 0 < ginghamBill N H z) : 1 ≤ ginghamBill N H z := by
  rw [ginghamBill,lt_max_iff] at p
  have t := sub_pos.mp (p.resolve_right (lt_irrefl _))
  apply le_max_of_le_left
  rw [le_sub_iff_add_le]
  simp only [flannel_visits,← Nat.cast_sum] at t ⊢
  have a := Nat.cast_lt.mp t
  rw [add_comm]
  exact_mod_cast a

theorem muslin_size (k : R ≤ H) : (muslinList R H).card ≤ R := by
  have a : ((muslinList R H).card:ℝ) ≤ (R:ℝ) := by
    calc
      _ = ∑ _z ∈ muslinList R H, (1:ℝ) := by simp
      _ ≤ ∑ z ∈ muslinList R H, ginghamBill R H z :=
        sum_le_sum fun z t => muslin_positive (mem_filter.mp t).2
      _ ≤ ∑ z ∈ ginghamRange H, ginghamBill R H z :=
        sum_le_sum_of_subset_of_nonneg (gabardine_subrange (muslin_sub ..))
          fun _ _ _ => gingham_nonneg ..
      _ ≤ _ := gingham_budget k
  exact_mod_cast a

theorem muslin_kept_size (k : R ≤ gabardineN r) :
    (gabardineKeep r (muslinList R (gabardineN r))).card ≤ R :=
  (card_le_card (gabardine_sub ..)).trans (muslin_size k)

end CollatzConjecture.Ceiling.SmallEntranceCoverage
