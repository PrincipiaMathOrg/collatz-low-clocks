import Collatz.Community.Ledger.FitsWindowDeterminant
import Collatz.Community.Ledger.SparseCylinderFitsCount
import Collatz.Ledger.SignedShortcutClock

/-!
# Classification of retained words by their possible changes

A fixed exterior determines the window for a word in the first class.
Otherwise take the shortest possible changes at each end of the Q-letter
prefix. These changes can be used in the two extreme L-letter windows.
The determinant bound then relates the two minimal lengths.
-/

namespace CollatzConjecture.FitsWindowSplit

open FitsWindowDeterminant

/-- The exterior of the window starting at i with length l determines
the whole word among the elements of F. -/
def Fixed (F : Finset (List Bool)) (w : List Bool) (i l : ℕ) : Prop :=
  ∀ v ∈ F, v.take i = w.take i → v.drop (i+l) = w.drop (i+l) → v = w

private theorem fixedZero (F : Finset (List Bool)) (w : List Bool) (i : ℕ) :
    Fixed F w i 0 := by
  intro v _ hp hs
  rw [Nat.add_zero] at hs
  calc
    v = v.take i ++ v.drop i := (List.take_append_drop _ _).symm
    _ = w := by rw [hp, hs, List.take_append_drop]

private theorem alternative {F : Finset (List Bool)} {w : List Bool} {i l : ℕ}
    (h : ¬ Fixed F w i l) :
    ∃ v ∈ F, v.take i = w.take i ∧ v.drop (i+l) = w.drop (i+l) ∧ v ≠ w := by
  unfold Fixed at h
  push Not at h
  exact h

private theorem firstFailure {S : ℕ → Prop} {L : ℕ}
    (h0 : S 0) (hl : ¬ S L) :
    ∃ x ∈ Finset.Icc 1 L, ¬ S x ∧ S (x-1) := by
  classical
  have he : ∃ t, ¬ S t := ⟨L, hl⟩
  have hx := Nat.find_spec he
  have hpos : Nat.find he ≠ 0 := fun h => hx (h.symm ▸ h0)
  refine ⟨Nat.find he, Finset.mem_Icc.mpr ⟨by omega, Nat.find_min' he hl⟩, hx, ?_⟩
  exact Classical.byContradiction (Nat.find_min he (by omega))

/-- Equality off a window and the common prefix count supply precisely
the count equality needed in a determinant change. -/
private theorem changeOfExterior {H M h Q i L : ℕ} {w v : List Bool}
    (bound : i + L ≤ Q) (lw : Q ≤ w.length) (lv : Q ≤ v.length)
    (alt : Allowed H M h v)
    (cw : (w.take Q).count true = M) (cv : (v.take Q).count true = M)
    (hp : v.take i = w.take i) (hs : v.drop (i+L) = w.drop (i+L)) (ne : v ≠ w) :
    Change H M h L w i (block v i L) := by
  have recov (s : List Bool) :
      s.take i ++ block s i L ++ (s.drop i).drop L = s := by
    rw [block, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have eqv := recov v
  rw [hp, List.drop_drop, hs, ← List.drop_drop] at eqv
  refine ⟨?_, ?_, ?_, eqv.symm ▸ alt⟩
  · simp only [block, List.length_take, List.length_drop]
    omega
  · rw [show Q = i+L+(Q-(i+L)) by omega, List.take_add, List.take_add,
        List.count_append, List.count_append] at cw cv
    rw [hp, hs] at cv
    unfold block
    omega
  · intro heq
    apply ne
    rw [← heq, recov] at eqv
    exact eqv.symm

/-- An L-letter window has a unique filling, or the two shortest
possible end changes satisfy the determinant inequality. -/
theorem classify {F : Finset (List Bool)} {H M h Q L : ℕ} {w : List Bool}
    (gap : L + 2 ≤ h) (hL : 0 < L) (hQ : 2*L ≤ Q)
    (allowed : ∀ v ∈ F, Allowed H M h v)
    (cnt : ∀ v ∈ F, (v.take Q).count true = M)
    (len : ∀ v ∈ F, Q ≤ v.length) (hw : w ∈ F) :
    (∃ i ≤ Q-L, Fixed F w i L) ∨
    ∃ x ∈ Finset.Icc 1 L, ∃ y ∈ Finset.Icc 1 L,
      (2 : ℤ)^Q < 2^(x+y) * 3^M ∧ Fixed F w 0 (x-1) ∧ Fixed F w (Q-(y-1)) (y-1) := by
  classical
  by_cases hfix : ∃ i ≤ Q-L, Fixed F w i L
  · exact Or.inl hfix
  right
  have hn : ∀ i ≤ Q-L, ¬ Fixed F w i L :=
    fun i hi h => hfix ⟨i, hi, h⟩
  obtain ⟨x, hx, nx, fx⟩ := firstFailure (S := fun t => Fixed F w 0 t)
    (fixedZero _ _ _) (hn 0 (by omega))
  obtain ⟨y, hy, ny, fy⟩ := firstFailure (S := fun t => Fixed F w (Q-t) t)
    (fixedZero _ _ _) (hn (Q-L) (by omega))
  refine ⟨x, hx, y, hy, ?_, fx, fy⟩
  have xl := (Finset.mem_Icc.mp hx).2
  have yl := (Finset.mem_Icc.mp hy).2
  have mk {i : ℕ} (hi : i ≤ Q-L) {v : List Bool} (hv : v ∈ F)
      (hp : v.take i = w.take i) (hs : v.drop (i+L) = w.drop (i+L)) (hne : v ≠ w) :
      Change H M h L w i (block v i L) :=
    changeOfExterior (by omega) (len w hw) (len v hv) (allowed v hv)
      (cnt w hw) (cnt v hv) hp hs hne
  have windows : ∀ i ≤ Q-L, ∃ a, Change H M h L w i a ∧
      (i = 0 → (block w i L).drop x = a.drop x) ∧
      (i = Q-L → (block w i L).take (L-y) = a.take (L-y)) := by
    intro i hi
    by_cases left : i = 0
    · subst i
      obtain ⟨v, hv, hp, hs, hne⟩ := alternative nx
      rw [Nat.zero_add] at hs
      have tail := congrArg (List.drop (L-x)) hs
      rw [List.drop_drop, List.drop_drop, show x+(L-x)=L by omega] at tail
      refine ⟨_, mk hi hv hp (by simpa only [Nat.zero_add] using tail) hne, ?_, ?_⟩
      · intro _
        simp only [block, List.drop_zero, List.drop_take, hs]
      · intro hfalse
        omega
    by_cases right : i = Q-L
    · subst i
      obtain ⟨v, hv, hp, hs, hne⟩ := alternative ny
      rw [show Q-y+y = Q-L+L by omega] at hs
      have head := congrArg (List.take (Q-L)) hp
      rw [List.take_take, List.take_take, min_eq_left (by omega : Q-L ≤ Q-y)] at head
      refine ⟨_, mk hi hv head hs hne, fun h => (left h).elim, ?_⟩
      intro _
      have inner := congrArg (List.drop (Q-L)) hp
      rw [List.drop_take, List.drop_take, show Q-y-(Q-L)=L-y by omega] at inner
      simp only [block, List.take_take, min_eq_left (by omega : L-y ≤ L)]
      exact inner.symm
    obtain ⟨v, hv, hp, hs, hne⟩ := alternative (hn i hi)
    exact ⟨_, mk hi hv hp hs hne, fun h => (left h).elim, fun h => (right h).elim⟩
  choose! a ha using windows
  have endeq : Q-L+L = Q := by omega
  have res := wordBound (n := Q-L) (a := a) (x := x) (y := y) gap
    (by rw [endeq]; exact len w hw) (by rw [endeq, cnt w hw]) (allowed w hw)
    (fun i hi => (ha i hi).1)
    ((ha 0 (by omega)).2.1 rfl) ((ha (Q-L) (by omega)).2.2 rfl)
  rwa [endeq] at res

#print axioms classify

end CollatzConjecture.FitsWindowSplit

/-!
# Counting the retained inverse words

The weights here are counts in disguise. There is no distribution
assumption on the lifts. We only sum over actual words and use injective
maps into products of alphabets. For the two ends we apply Cauchy–Schwarz
once to the entire family, with common weights for the middle and suffix.
-/

namespace CollatzConjecture.FitsWindowMass

open FitsWindowDeterminant FitsWindowSplit Finset
noncomputable section

def wt (a b : ℝ) (w : List Bool) : ℝ := a ^ w.count true * b ^ w.count false

private theorem wt_app (a b : ℝ) (u v : List Bool) :
    wt a b (u ++ v) = wt a b u * wt a b v := by
  simp only [wt, List.count_append, pow_add]
  ring

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).image (true :: ·) ∪ (words n).image (false :: ·)

private theorem words_mem {n : ℕ} {w : List Bool} (h : w.length = n) : w ∈ words n := by
  subst n
  induction w with
  | nil => simp [words]
  | cons a t ih =>
    cases a
    · exact mem_union_right _ (mem_image_of_mem _ ih)
    · exact mem_union_left _ (mem_image_of_mem _ ih)

private theorem total (a b : ℝ) (n : ℕ) :
    ∑ w ∈ words n, wt a b w = (a+b)^n := by
  induction n with
  | zero => simp [words, wt]
  | succ n ih =>
    have sep : Disjoint ((words n).image (true :: ·)) ((words n).image (false :: ·)) := by
      rw [Finset.disjoint_left]
      simp
    have ia (c : Bool) : Set.InjOn (c :: ·) (↑(words n) : Set (List Bool)) := by
      intro u _ v _ h
      simpa using h
    have hd (w : List Bool) : wt a b (true :: w) = a * wt a b w := by
      simp [wt, pow_succ]
      ring
    have ht (w : List Bool) : wt a b (false :: w) = b * wt a b w := by
      simp [wt, pow_succ]
      ring
    rw [words, sum_union sep, sum_image (ia true), sum_image (ia false)]
    simp only [hd, ht, ← Finset.mul_sum, ih, pow_succ]
    ring

abbrev P := wt 0.61 0.39
abbrev S := wt 0.852 0.148
def mass (Q : ℕ) (w : List Bool) := P (w.take Q) * S (w.drop Q)

theorem mass_nonneg (Q : ℕ) (w : List Bool) : 0 ≤ mass Q w := by
  unfold mass P S wt
  positivity

theorem prefix_le_one {F : Finset (List Bool)} {Q : ℕ}
    (len : ∀ w ∈ F, w.length = Q) :
    ∑ w ∈ F, P w ≤ 1 := by
  have sub : F ⊆ words Q := fun w hw => words_mem (len w hw)
  refine (sum_le_sum_of_subset_of_nonneg (f := P) sub ?_).trans ?_
  · intros; unfold P wt; positivity
  · unfold P; rw [total]; norm_num

private theorem triple {F : Finset (List Bool)} {A B C : List Bool → List Bool}
    {i j k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sizes : ∀ w ∈ F, (A w).length = i ∧ (B w).length = j ∧ (C w).length = k)
    (inj : ∀ u ∈ F, ∀ v ∈ F, A u = A v → B u = B v → C u = C v → u = v) :
    ∑ w ∈ F, wt a b (A w) * (P (B w) * S (C w)) ≤ (a+b)^i := by
  let f (w : List Bool) := (A w, B w, C w)
  let g (t : List Bool × List Bool × List Bool) := wt a b t.1 * (P t.2.1 * S t.2.2)
  have sub : F.image f ⊆ words i ×ˢ (words j ×ˢ words k) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    obtain ⟨e, e', e''⟩ := sizes w hw
    exact mem_product.mpr ⟨words_mem e, mem_product.mpr ⟨words_mem e', words_mem e''⟩⟩
  have hin : Set.InjOn f F := by
    intro u hu v hv eq
    simp only [f, Prod.mk.injEq] at eq
    exact inj u hu v hv eq.1 eq.2.1 eq.2.2
  change ∑ w ∈ F, g (f w) ≤ _
  rw [← sum_image hin]
  refine (sum_le_sum_of_subset_of_nonneg (f := g) sub ?_).trans ?_
  · intros; dsimp [g, P, S, wt]; positivity
  · simp only [sum_product, g, ← Finset.mul_sum, ← Finset.sum_mul, P, S, total]
    norm_num

private theorem decomp (i j k : ℕ) (w : List Bool) :
    mass (i+j+k) w = P (w.take i) * P (block w i j) * P (block w (i+j) k) *
      S (w.drop (i+j+k)) := by
  unfold mass P block
  rw [List.take_add, List.take_add, wt_app, wt_app]

private theorem recover {i j : ℕ} {u v : List Bool}
    (h : block u i j = block v i j) (e : u.drop (i+j) = v.drop (i+j)) :
    u.drop i = v.drop i := by
  unfold block at h
  rw [← List.drop_drop, ← List.drop_drop] at e
  exact (List.take_append_drop j (u.drop i)).symm.trans
    (by rw [h,e,List.take_append_drop])

theorem singleton_bound {F : Finset (List Bool)} {i L Q n : ℕ}
    (len : ∀ w ∈ F, w.length = n) (bound : Q ≤ n) (hi : i+L ≤ Q)
    (fix : ∀ w ∈ F, Fixed F w i L) :
    ∑ w ∈ F, mass Q w ≤ (0.61:ℝ)^L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have ext := triple (F := F) (i := i) (j := k) (k := n-(i+L+k))
    (A := fun w => w.take i) (B := fun w => block w (i+L) k)
    (C := fun w => w.drop (i+L+k)) (a := 0.61) (b := 0.39)
    (by norm_num) (by norm_num)
    (by
      intro w hw
      simp only [block, List.length_take, List.length_drop, len w hw]
      exact ⟨by omega,by omega,trivial⟩)
    (fun u hu v hv hp hm hs => fix v hv u hu hp (recover hm hs))
  rw [show (0.61:ℝ) + 0.39 = 1 by norm_num, one_pow] at ext
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ext (by positivity : 0 ≤ (0.61:ℝ)^L)).trans
    (mul_one _).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun w hw => ?_
  have e : (block w i L).length = L := by
    rw [block, List.length_take, List.length_drop, len w hw]; omega
  have hP : P (block w i L) ≤ (0.61:ℝ)^L := by
    unfold P wt
    conv_rhs => rw [← e, ← List.count_true_add_count_false, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.39) (by norm_num : (0.39:ℝ) ≤ 0.61) _) (by positivity : (0:ℝ) ≤ (0.61:ℝ)^((block w i L).count true))
  rw [decomp]
  convert mul_le_mul_of_nonneg_right hP
    (show 0 ≤ P (w.take i) * (P (block w (i+L) k) * S (w.drop (i+L+k))) by
      unfold P S wt; positivity) using 1
  ring

private theorem sqP (w : List Bool) : P w ^ 2 = wt (0.61^2) (0.39^2) w := by
  unfold P wt
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2]

/-- Either of the two exterior conditions makes the projection dropping
that end injective. Thus we can bound both squared sums separately. -/
theorem paired_bound {F : Finset (List Bool)} {i k Q n : ℕ}
    (len : ∀ w ∈ F, w.length = n) (bound : Q ≤ n) (hk : i+k ≤ Q)
    (fst : ∀ w ∈ F, Fixed F w 0 i) (lst : ∀ w ∈ F, Fixed F w (Q-k) k) :
    ∑ w ∈ F, mass Q w ≤ Real.sqrt (((0.61:ℝ)^2+0.39^2)^(i+k)) := by
  let j := Q - (i+k)
  have eq : Q = i+j+k := by unfold j; omega
  rw [eq] at bound lst ⊢
  let A := fun w : List Bool => w.take i
  let B := fun w => block w i j
  let C := fun w => block w (i+j) k
  let D := fun w : List Bool => w.drop (i+j+k)
  have sizes (w) (hw : w ∈ F) :
      (A w).length = i ∧ (B w).length = j ∧ (C w).length = k ∧
      (D w).length = n-(i+j+k) := by
    simp only [A,B,C,D,block,List.length_take,List.length_drop,len w hw]
    exact ⟨by omega,by omega,by omega,trivial⟩
  let f := fun w => P (A w)^2 * (P (B w) * S (D w))
  let g := fun w => P (C w)^2 * (P (B w) * S (D w))
  have f0 (w) : 0 ≤ f w := by unfold f P S wt; positivity
  have g0 (w) : 0 ≤ g w := by unfold g P S wt; positivity
  have hf : ∑ w ∈ F, f w ≤ ((0.61:ℝ)^2 + 0.39^2)^i := by
    simp only [f, sqP]
    refine triple (B := B) (C := D) (j := j) (k := n-(i+j+k))
      (by positivity) (by positivity)
      (fun w hw => ⟨(sizes w hw).1, (sizes w hw).2.1, (sizes w hw).2.2.2⟩) ?_
    intro u hu v hv ha hb hd
    have hx := lst v hv
    rw [Nat.add_sub_cancel] at hx
    exact hx u hu (by rw [List.take_add, List.take_add]; exact congrArg₂ List.append ha hb) hd
  have hg : ∑ w ∈ F, g w ≤ ((0.61:ℝ)^2 + 0.39^2)^k := by
    simp only [g, sqP]
    refine triple (B := B) (C := D) (j := j) (k := n-(i+j+k))
      (by positivity) (by positivity)
      (fun w hw => ⟨(sizes w hw).2.2.1, (sizes w hw).2.1, (sizes w hw).2.2.2⟩) ?_
    intro u hu v hv hc hb hd
    apply fst v hv u hu (by simp)
    rw [zero_add]
    exact recover hb (recover hc hd)
  calc
    _ = ∑ w ∈ F, Real.sqrt (f w) * Real.sqrt (g w) := by
      apply sum_congr rfl
      intro w _
      have hmid : 0 ≤ P (B w) * S (D w) := by unfold P S wt; positivity
      rw [decomp]
      change P (A w) * P (B w) * P (C w) * S (D w) = _
      unfold f g
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by unfold P wt; positivity : 0 ≤ P (A w)),
        Real.sqrt_sq (by unfold P wt; positivity : 0 ≤ P (C w))]
      linear_combination -P (A w) * P (C w) * Real.sq_sqrt hmid
    _ ≤ _ := by
      refine (Real.sum_sqrt_mul_sqrt_le F f0 g0).trans ?_
      rw [pow_add, Real.sqrt_mul (by positivity)]
      exact mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The class index sets may overlap. Nonnegative weights allow a sum over all of them. -/
theorem cover_two {α β γ : Type} {F : Finset α} {I : Finset β} {J : Finset γ}
    {f : α → ℝ} (nn : ∀ a, 0 ≤ f a)
    (p : β → α → Prop) (q : γ → α → Prop)
    [∀ i, DecidablePred (p i)] [∀ j, DecidablePred (q j)]
    (cov : ∀ a ∈ F, (∃ i ∈ I, p i a) ∨ (∃ j ∈ J, q j a)) :
    ∑ a ∈ F, f a ≤ (∑ i ∈ I, ∑ a ∈ F with p i a, f a) +
      ∑ j ∈ J, ∑ a ∈ F with q j a, f a := by
  simp only [sum_filter]
  rw [sum_comm (s := I), sum_comm (s := J), ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have pos {δ : Type} (r : δ → α → Prop) [∀ i, DecidablePred (r i)]
      (D : Finset δ) (i) (_ : i ∈ D) : 0 ≤ if r i a then f a else 0 :=
    by split <;> simp [nn]
  rcases cov a ha with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg (pos q J))
    simpa only [ite_eq_left h] using single_le_sum (pos p I) hi
  · refine le_add_of_nonneg_of_le (sum_nonneg (pos p I)) ?_
    simpa only [ite_eq_left h] using single_le_sum (pos q J) hj

def pairs (M Q L : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).filter
    (fun t => (2:ℤ)^Q < 2^(t.1+t.2) * 3^M)

/-- The mass estimate, uniform in H, for an arbitrary family of the prescribed
length. In particular one can take Q=M+p and n=Q+h+s. -/
theorem retained {F : Finset (List Bool)} {H M h Q L n : ℕ}
    (gap : L+2 ≤ h) (hL : 0 < L) (hQ : 2*L ≤ Q) (bound : Q ≤ n)
    (allowed : ∀ w ∈ F, Allowed H M h w)
    (cnt : ∀ w ∈ F, (w.take Q).count true = M)
    (len : ∀ w ∈ F, w.length = n) :
    ∑ w ∈ F, mass Q w ≤ Q * (0.61:ℝ)^L +
      ∑ t ∈ pairs M Q L, Real.sqrt (((0.61:ℝ)^2+0.39^2)^(t.1+t.2-2)) := by
  classical
  let p := fun i w => Fixed F w i L
  let q := fun (t : ℕ × ℕ) w => Fixed F w 0 (t.1-1) ∧ Fixed F w (Q-(t.2-1)) (t.2-1)
  let I := Finset.range (Q-L+1)
  have cv : ∀ w ∈ F, (∃ i ∈ I, p i w) ∨ (∃ t ∈ pairs M Q L, q t w) := by
    intro w hw
    rcases classify gap hL hQ allowed cnt (fun v hv => (len v hv).symm ▸ bound) hw with
      ⟨i, hi, hp⟩ | ⟨x, hx, y, hy, hd, ha, hb⟩
    · exact Or.inl ⟨i, mem_range.mpr (by omega), hp⟩
    · exact Or.inr ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hd⟩, ha, hb⟩
  refine (cover_two (mass_nonneg Q) p q cv).trans (add_le_add ?_ ?_)
  · refine (sum_le_card_nsmul I _ ((0.61:ℝ)^L) ?_).trans ?_
    · intro i hi
      have hi' := mem_range.mp hi
      apply singleton_bound (fun w hw => len w (mem_filter.mp hw).1) bound (i := i) (by omega)
      intro w hw v hv
      exact (mem_filter.mp hw).2 v (mem_filter.mp hv).1
    · rw [nsmul_eq_mul, show I.card = Q-L+1 from card_range _]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show Q-L+1 ≤ Q by omega)) (by positivity)
  · refine sum_le_sum fun t ht => ?_
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨xl,xu⟩ := mem_Icc.mp hx
    obtain ⟨yl,yu⟩ := mem_Icc.mp hy
    rw [show t.1+t.2-2 = t.1-1+(t.2-1) by omega]
    apply paired_bound (fun w hw => len w (mem_filter.mp hw).1) bound (by omega)
    · intro w hw v hv
      exact (mem_filter.mp hw).2.1 v (mem_filter.mp hv).1
    · intro w hw v hv
      exact (mem_filter.mp hw).2.2 v (mem_filter.mp hv).1

#print axioms retained

end
end CollatzConjecture.FitsWindowMass

/-!
# Numerical rate for retained inverse words

The logarithmic estimates are certified by integer power comparisons.
The two longer-word estimates absorb the floor error in one factor of 3.
-/

namespace CollatzConjecture.FitsWindowRate

open Real

private theorem pos2 : 0 < log 2 := log_pos (by norm_num)
private theorem pos3 : 0 < log 3 := log_pos (by norm_num)

private theorem ratio : log 3 ≤ 1.584963 * log 2 := by
  have hn : (3 : ℕ)^1000000 ≤ 2^1584963 := by decide +kernel
  have hr : (3 : ℝ)^1000000 ≤ 2^1584963 := by exact_mod_cast hn
  have h := log_le_log (by positivity) hr
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith only [h]

private theorem upper {a d e : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hb : d^100000 ≤ a^100000 * 3^e) :
    -log ((a : ℝ)/d) ≤ (e : ℝ)/100000 * log 3 := by
  have hr : (d : ℝ)^100000 ≤ (a : ℝ)^100000 * 3^e := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [log_div (by positivity) (by positivity)]
  norm_num at h
  linarith only [h]

private theorem lower {a d e : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hb : a^100000 * 3^e ≤ d^100000) :
    log ((a : ℝ)/d) ≤ -((e : ℝ)/100000) * log 3 := by
  have hr : (a : ℝ)^100000 * 3^e ≤ (d : ℝ)^100000 := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [log_div (by positivity) (by positivity)]
  norm_num at h
  linarith only [h]

private theorem costA : -log 0.61 ≤ 0.44993 * log 3 := by
  have h := upper (a := 61) (d := 100) (e := 44993) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem costB : -log 0.39 ≤ 0.85709 * log 3 := by
  have h := upper (a := 39) (d := 100) (e := 85709) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem costC : -log 0.852 ≤ 0.14580 * log 3 := by
  have h := upper (a := 852) (d := 1000) (e := 14580) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem costD : -log 0.148 ≤ 1.73906 * log 3 := by
  have h := upper (a := 148) (d := 1000) (e := 173906) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem windowA : log 0.61 ≤ -0.44992 * log 3 := by
  have h := lower (a := 61) (d := 100) (e := 44992) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem windowPair : log (0.61^2+0.39^2) ≤ -0.58790 * log 3 := by
  have h := lower (a := 5242) (d := 10000) (e := 58790) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- The price inequality and the cap of 1.108 M imply the rounded bound
on the total number of doublings. -/
theorem priceCap {i p s M : ℕ} (price : (2 : ℕ)^(i+p+s) ≤ 3^i)
    (cap : 1000*i ≤ 1108*M) : 100000*(p+s) ≤ 64814*M := by
  have pr : (2 : ℝ)^(i+p+s) ≤ 3^i := by exact_mod_cast price
  have hp := log_le_log (by positivity) pr
  rw [log_pow, log_pow] at hp
  push_cast at hp
  have hb : (p : ℝ) + s ≤ 0.584963 * i := by
    apply le_of_mul_le_mul_right _ pos2
    linarith only [hp, mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg i)]
  have hc : 1000*(i : ℝ) ≤ 1108*M := by exact_mod_cast cap
  have fin : 100000*((p : ℝ) + s) ≤ 64814*M := by
    linarith only [hb, hc, Nat.cast_nonneg (α := ℝ) M]
  exact_mod_cast fin

/-- Prefixes with at most .6417 M doubles already have enough mass. -/
theorem short {M p : ℕ} (hp : 10000*p ≤ 6417*M) :
    ((0.61 : ℝ)^M * 0.39^p)⁻¹ ≤ (3 : ℝ)^((0.999925 : ℝ)*M) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_inv, log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_rpow (by norm_num)]
  have hp' : 10000*(p : ℝ) ≤ 6417*M := by exact_mod_cast hp
  linarith only [mul_le_mul_of_nonneg_left costA (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left costB (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_right hp' pos3.le, mul_nonneg (Nat.cast_nonneg M) pos3.le]

private theorem longCost {M p h s : ℕ}
    (hp : 6417*M ≤ 10000*p) (hps : 100000*(p+s) ≤ 64814*M)
    (hh : h = 372*M/10000) :
    log (((0.61 : ℝ)^M * 0.39^p * (0.852^h * 0.148^s))⁻¹) ≤
      (1.016548 * M) * log 3 := by
  rw [log_inv, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  have hp' : 6417*(M : ℝ) ≤ 10000*p := by exact_mod_cast hp
  have hs' : 100000*((p : ℝ)+s) ≤ 64814*M := by exact_mod_cast hps
  have hh' : (h : ℝ)*10000 ≤ 372*M := by
    exact_mod_cast (show h*10000 ≤ 372*M by rw [hh]; exact Nat.div_mul_le_self _ _)
  linarith only [mul_le_mul_of_nonneg_left costA (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left costB (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left costC (Nat.cast_nonneg h),
    mul_le_mul_of_nonneg_left costD (Nat.cast_nonneg s),
    mul_le_mul_of_nonneg_right hp' pos3.le, mul_le_mul_of_nonneg_right hs' pos3.le,
    mul_le_mul_of_nonneg_right hh' pos3.le, mul_nonneg (Nat.cast_nonneg M) pos3.le]

private theorem combine {M : ℕ} {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (cost : log X ≤ 1.016548 * M * log 3)
    (saving : log Y ≤ (1 - 0.01666 * M) * log 3) :
    X * Y ≤ 3 * (3 : ℝ)^((0.999925 : ℝ)*M) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hx.ne' hy.ne', log_mul (by positivity) (by positivity),
    log_rpow (by norm_num)]
  linarith only [cost, saving, mul_nonneg (Nat.cast_nonneg M) pos3.le]

/-- The loss on a fixed L-letter window absorbs the excess cost.
The factor 3 accommodates the rounding of the window length. -/
theorem singleton {M p h s L : ℕ}
    (hp : 6417*M ≤ 10000*p) (hps : 100000*(p+s) ≤ 64814*M)
    (hh : h = 372*M/10000) (hl : L = 371*M/10000) :
    ((0.61 : ℝ)^M * 0.39^p * (0.852^h * 0.148^s))⁻¹ * 0.61^L ≤
      3 * (3 : ℝ)^((0.999925 : ℝ)*M) := by
  apply combine (by positivity) (by positivity) (longCost hp hps hh)
  rw [log_pow]
  have hl' : 371*(M : ℝ) < L*10000+10000 := by
    exact_mod_cast (show 371*M < L*10000+10000 by
      rw [hl]
      exact Nat.lt_div_mul_add (by decide))
  linarith only [mul_le_mul_of_nonneg_left windowA (Nat.cast_nonneg L),
    mul_lt_mul_of_pos_right hl' pos3, pos3, mul_nonneg (Nat.cast_nonneg M) pos3.le]

private theorem changeLength {M p x y : ℕ}
    (hp : 6417*M ≤ 10000*p)
    (det : (2 : ℤ)^(M+p) < 2^(x+y) * 3^M) :
    0.056737 * (M : ℝ) ≤ ((x+y-2 : ℕ) : ℝ) + 2 := by
  have hr : (2 : ℝ)^(M+p) < 2^(x+y) * 3^M := by exact_mod_cast det
  have ht := log_lt_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at ht
  push_cast at ht
  have hp' : 6417*(M : ℝ) ≤ 10000*p := by exact_mod_cast hp
  have hxy : (x : ℝ)+y ≤ ((x+y-2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show x+y ≤ x+y-2+2 by omega)
  apply le_of_mul_le_mul_right _ pos2
  linarith only [ht, mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right hp' pos2.le, mul_le_mul_of_nonneg_right hxy pos2.le]

/-- In the matching case the determinant forces sufficient joint length
at the two ends of the prefix. -/
theorem paired {M p h s x y : ℕ}
    (hp : 6417*M ≤ 10000*p) (hps : 100000*(p+s) ≤ 64814*M)
    (hh : h = 372*M/10000)
    (det : (2 : ℤ)^(M+p) < 2^(x+y) * 3^M) :
    ((0.61 : ℝ)^M * 0.39^p * (0.852^h * 0.148^s))⁻¹ *
      Real.sqrt ((0.61^2 + 0.39^2)^(x+y-2)) ≤
      3 * (3 : ℝ)^((0.999925 : ℝ)*M) := by
  apply combine (by positivity) (by positivity) (longCost hp hps hh)
  rw [log_sqrt (by positivity), log_pow]
  linarith only [mul_le_mul_of_nonneg_left windowPair (Nat.cast_nonneg (x+y-2)),
    mul_le_mul_of_nonneg_right (changeLength hp det) pos3.le, pos3,
    mul_nonneg (Nat.cast_nonneg M) pos3.le]

#print axioms priceCap
#print axioms short
#print axioms singleton
#print axioms paired

end CollatzConjecture.FitsWindowRate

/-!
# Cutting inverse words at two prescribed odd counts

First cut at M odd steps. If this already uses more than .6417 M
doublings, the price forces enough odd steps for a second cut at
M + ⌊.0372 M⌋. Both cuts keep the same bounded lift.
-/

namespace CollatzConjecture.FitsWindowCut

open FitsWindowDeterminant

/-- A legal inverse word with its actual lift recorded. -/
def Mark (H M : ℕ) (u : ℤ) (w : List Bool) : Prop :=
  0 < u ∧ u < 3^M ∧ ∃ z, Runs w (2^H*u-1) z

theorem Mark.allowed {H M h : ℕ} {u : ℤ} {w : List Bool}
    (mark : Mark H M u w) (hc : w.count true = M+h) : Allowed H M h w := by
  obtain ⟨hu, hu', y, path⟩ := mark
  exact path.allowed hc hu hu'

theorem Mark.unique {H M : ℕ} {u v : ℤ} {w : List Bool}
    (a : Mark H M u w) (b : Mark H M v w) (hc : M ≤ w.count true) : u = v := by
  obtain ⟨hu, hu', y, path⟩ := a
  obtain ⟨hv, hv', z, other⟩ := b
  exact lift_unique (q := []) (r := []) (y := y) (z := z) hc hu hu' hv hv'
    (by simpa using path) (by simpa using other)

private theorem runPrefix {a b : List Bool} {x y : ℤ}
    (r : Runs (a ++ b) x y) : ∃ z, Runs a x z := by
  induction a generalizing x with
  | nil => exact ⟨x, Runs.nil x⟩
  | cons t a ih =>
    cases t
    · cases r with
      | double p =>
        obtain ⟨z, q⟩ := ih p
        exact ⟨z, Runs.double q⟩
    · cases r with
      | inverseOdd e p =>
        obtain ⟨z, q⟩ := ih p
        exact ⟨z, Runs.inverseOdd e q⟩

theorem Mark.prefix {H M : ℕ} {u : ℤ} {a b : List Bool}
    (mark : Mark H M u (a ++ b)) : Mark H M u a := by
  obtain ⟨hu, hu', y, path⟩ := mark
  exact ⟨hu, hu', runPrefix path⟩

private theorem splitOdds {n : ℕ} {w : List Bool} (h : n ≤ w.count true) :
    ∃ a b : List Bool, w = a ++ b ∧ a.count true = n := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, Nat.le_antisymm (Nat.zero_le _) h⟩
  | append_singleton w t ih =>
    by_cases hw : n ≤ w.count true
    · obtain ⟨a, c, rfl, ha⟩ := ih hw
      exact ⟨a, c ++ [t], List.append_assoc .., ha⟩
    · refine ⟨_, [], (List.append_nil _).symm, ?_⟩
      rw [List.count_append] at h ⊢
      have : [t].count true ≤ 1 := List.count_le_length
      omega

private theorem coarse {l i : ℕ} (price : (2 : ℕ)^l ≤ 3^i) : l*5 ≤ 8*i := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ((2 : ℕ)^l)^5 := pow_mul ..
    _ ≤ (3^i)^5 := Nat.pow_le_pow_left price _
    _ = (3^5)^i := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2^8)^i := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul ..).symm

/-- Short prefixes use the first price threshold. For longer prefixes
the two sections together obey the total price cap. -/
theorem cut {H M : ℕ} {u : ℤ} {w : List Bool} (mark : Mark H M u w)
    (depth : M < w.count true) (cap : 1000*w.count true ≤ 1108*M)
    (price : (2 : ℕ)^w.length ≤ 3^(w.count true)) :
    (∃ p ≤ M, 10000*p ≤ 6417*M ∧ ∃ a, Mark H M u a ∧
      a.length = M+p ∧ a.count true = M) ∨
    (∃ p ≤ M, ∃ s ≤ M, 6417*M ≤ 10000*p ∧ 100000*(p+s) ≤ 64814*M ∧
      ∃ a, Mark H M u a ∧ a.length = M+p+372*M/10000+s ∧
        (a.take (M+p)).count true = M ∧ a.count true = M+372*M/10000) := by
  obtain ⟨a, b, rfl, ha⟩ := splitOdds depth.le
  let p := a.length - M
  have al : a.length = M+p := (Nat.add_sub_of_le (ha ▸ List.count_le_length)).symm
  by_cases cheap : 10000*p ≤ 6417*M
  · exact Or.inl ⟨p, by omega, cheap, a, mark.prefix, al, ha⟩
  have enough : 372*M/10000 ≤ b.count true := by
    have t := coarse price
    rw [List.length_append, List.count_append, ha] at t
    have : b.count true ≤ b.length := List.count_le_length
    omega
  obtain ⟨c, d, rfl, hc⟩ := splitOdds enough
  let s := c.length - 372*M/10000
  have cl : c.length = 372*M/10000+s := (Nat.add_sub_of_le (hc ▸ List.count_le_length)).symm
  have total : 100000*(p+s) ≤ 64814*M := by
    refine FitsWindowRate.priceCap ?_ cap
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) price
    rw [List.length_append, List.length_append, List.count_append, List.count_append, ha, hc]
    have : d.count true ≤ d.length := List.count_le_length
    omega
  rw [← List.append_assoc] at mark
  refine Or.inr ⟨p, by omega, s, by omega, by omega, total, a ++ c, mark.prefix, ?_, ?_, ?_⟩
  · rw [List.length_append, al, cl, ← add_assoc]
  · rw [← al, List.take_left, ha]
  · rw [List.count_append, ha, hc]

#print axioms cut

end CollatzConjecture.FitsWindowCut

/-!
# From actual Fits buyers to bounded inverse words

Read the given forward orbit backwards and use the quotient transport
identity to bound its clock even beyond the first N+5 ternary digits.
-/

namespace CollatzConjecture.FitsWindowBuyers

open Function SparseCylinderFitsCount FitsWindowDeterminant

/-- Reverse the forward orbit, preserving both its clock and its odd count. -/
theorem reverseOrbit (j y : ℕ) :
    ∃ w : List Bool, Runs w (shortcutStep^[j] y : ℤ) y ∧
      w.length = j ∧ w.count true = shortcutOddCount j y := by
  induction j with
  | zero => exact ⟨[], .nil _, rfl, by simp [shortcutOddCount]⟩
  | succ j ih =>
    obtain ⟨w, path, len, cnt⟩ := ih
    let x := shortcutStep^[j] y
    have last : shortcutOddCount (j+1) y =
        shortcutOddCount j y + if Even x then 0 else 1 := by
      rw [shortcutOddCount_add]
      simp [shortcutOddCount, x]
    rw [iterate_succ_apply', last]
    by_cases he : Even x
    · have ev : 2 * shortcutStep x = x := by
        rw [shortcutStep, ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      have edge : 2 * (shortcutStep x : ℤ) = x := by exact_mod_cast ev
      refine ⟨false :: w, Runs.double ?_, by simp [len], by simp [cnt, he]⟩
      rw [edge]
      exact path
    · have odd : 2 * shortcutStep x = 3*x+1 := by
        rw [shortcutStep, ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      have edge : 2 * (shortcutStep x : ℤ) - 1 = 3 * x := by
        have c : 2 * (shortcutStep x : ℤ) = 3 * x + 1 := by exact_mod_cast odd
        omega
      exact ⟨true :: w, Runs.inverseOdd edge path, by simp [len], by simp [cnt, he]⟩

/-- A capped path has slope no larger than the Fits lower scale. Thus
its target exceeds its starting value by at least one slope block. -/
theorem relaxedPrice {N k j y : ℕ} (fit : Fits N k)
    (hit : shortcutStep^[j] y = 972*k+67) (cash : 196609*y ≤ 10+144*k)
    (cap : 1000*shortcutOddCount j y ≤ 1108*(N+5)) :
    (2 : ℕ)^j ≤ 3^(shortcutOddCount j y) := by
  have sm : shortcutSlope j y ≤ 17+243*k := by
    rw [shortcutSlope_eq_three_pow]
    calc
      _ ≤ (2^2)^(shortcutOddCount j y) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*shortcutOddCount j y) := (pow_mul _ _ _).symm
      _ ≤ 2^(4*N+100) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := fit.2.1
  rw [← shortcutSlope_eq_three_pow]
  by_contra! bad
  have quo := shortcutIterate_div_slope j y
  rw [hit] at quo
  have lt := Nat.lt_div_mul_add (a := 972*k+67) (shortcutSlope_pos j y)
  rw [quo] at lt
  have le := (Nat.mul_le_mul_left (y / 2^j) bad.le).trans (Nat.div_mul_le_self y _)
  omega

/-- Each paid deeper contact in the stated range gives an actual positive
lift below 3^(N+5) and a word with the required binary clock bound.
The proof also works at shallower depths. -/
theorem actual {N k j y : ℕ} (fit : Fits N k)
    (hit : shortcutStep^[j] y = 972*k+67) (cash : 196609*y ≤ 10+144*k)
    (_depth : N+5 < shortcutOddCount j y)
    (cap : 1000*shortcutOddCount j y ≤ 1108*(N+5)) :
    ∃ (u : ℤ) (w : List Bool), 0 < u ∧ u < 3^(N+5) ∧
      (972*(k : ℤ)+67 = 2^(4*N+102)*u-1) ∧
      Runs w (2^(4*N+102)*u-1) (y : ℤ) ∧ w.length = j ∧
      w.count true = shortcutOddCount j y ∧ (2 : ℕ)^j ≤ 3^(w.count true) := by
  obtain ⟨w, path, len, cnt⟩ := reverseOrbit j y
  obtain ⟨u, hu⟩ := fit.1
  have pos : 0 < u := by
    by_contra! hz
    rw [show u = 0 by omega, mul_zero, tval] at hu
    omega
  have small : u < 3^(N+5) := by
    have h := fit.2.2
    rw [hu] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have lift : 972*k+68 = 2^(4*N+102)*u := by
    calc
      _ = 4*tval k := by unfold tval; omega
      _ = _ := by rw [hu, show 4*N+102 = 4*N+100+2 by omega, pow_add]; ring
  have elift : 972*(k : ℤ)+67 = 2^(4*N+102)*(u : ℤ)-1 := by
    have hi : 972*(k : ℤ)+68 = 2^(4*N+102)*(u : ℤ) := by exact_mod_cast lift
    omega
  refine ⟨u, w, by exact_mod_cast pos, by exact_mod_cast small, elift, ?_, len, cnt, ?_⟩
  · rw [hit] at path
    push_cast at path
    rw [← elift]
    exact path
  · rw [cnt]
    exact relaxedPrice fit hit cash cap

#print axioms reverseOrbit
#print axioms relaxedPrice
#print axioms actual

end CollatzConjecture.FitsWindowBuyers

/-!
# Counting bounded lifts up to 1.108 M inverse odd steps

Only one cut word per lift is used. Distinct lifts have distinct chosen
words, even when they admit other legal words. The last two sums count
possible length parameters and give an explicit polynomial factor.
-/

namespace CollatzConjecture.FitsWindowCount

open FitsWindowCut FitsWindowMass Finset
noncomputable section

private def rate (M : ℕ) : ℝ := (3:ℝ)^((0.999925:ℝ)*M)

private theorem shortWords {M p : ℕ} {F : Finset (List Bool)}
    (hp : 10000*p ≤ 6417*M)
    (hl : ∀ w ∈ F, w.length = M+p)
    (hc : ∀ w ∈ F, w.count true = M) :
    (F.card : ℝ) ≤ rate M := by
  let z := (0.61:ℝ)^M * 0.39^p
  have hz : 0 < z := by unfold z; positivity
  have eq : ∑ w ∈ F, P w = F.card * z := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro w hw
    have hf := List.count_true_add_count_false w
    rw [hl w hw, hc w hw] at hf
    unfold P wt
    rw [hc w hw, show w.count false = p by omega]
  have hh := prefix_le_one hl
  rw [eq] at hh
  rw [← le_div_iff₀ hz, one_div] at hh
  exact hh.trans (FitsWindowRate.short hp)

private theorem pairs_card {M Q L : ℕ} (hl : L ≤ M) :
    ((pairs M Q L).card : ℝ) ≤ (M:ℝ)^2 := by
  have ht : (pairs M Q L).card ≤ (Icc 1 L ×ˢ Icc 1 L).card := card_filter_le _ _
  rw [card_product, Nat.card_Icc] at ht
  exact_mod_cast ht.trans (show (L+1-1)*(L+1-1) ≤ M^2 by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))

private theorem longWords {M p s h L : ℕ} {F : Finset (List Bool)} {H : ℕ}
    (large : 20000 ≤ M) (hp : 6417*M ≤ 10000*p)
    (hps : 100000*(p+s) ≤ 64814*M)
    (hh : h = 372*M/10000) (hL : L = 371*M/10000)
    (hl : ∀ w ∈ F, w.length = M+p+h+s)
    (hc : ∀ w ∈ F, (w.take (M+p)).count true = M)
    (ct : ∀ w ∈ F, w.count true = M+h)
    (legal : ∀ w ∈ F, FitsWindowDeterminant.Allowed H M h w) :
    (F.card : ℝ) ≤ 9 * (M:ℝ)^2 * rate M := by
  let z := (0.61:ℝ)^M * 0.39^p * (0.852^h * 0.148^s)
  have hz : 0 < z := by unfold z; positivity
  have eq : ∑ w ∈ F, mass (M+p) w = F.card * z := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro w hw
    have hc' := hc w hw
    have cl := hl w hw
    have hd := List.count_append (a := true) (l₁ := w.take (M+p)) (l₂ := w.drop (M+p))
    rw [List.take_append_drop, ct w hw, hc'] at hd
    have lt := List.count_true_add_count_false (w.take (M+p))
    have ld := List.count_true_add_count_false (w.drop (M+p))
    rw [List.length_take, cl, hc'] at lt
    rw [List.length_drop, cl] at ld
    unfold mass P S wt
    rw [hc', show (w.take (M+p)).count false = p by omega,
      show (w.drop (M+p)).count true = h by omega,
      show (w.drop (M+p)).count false = s by omega]
  have ma := retained (L := L) (by omega) (by omega) (by omega) (by omega) legal hc hl
  rw [eq] at ma
  have hr : 0 ≤ rate M := by unfold rate; positivity
  have t := mul_le_mul_of_nonneg_left ma (inv_nonneg.mpr hz.le)
  rw [← mul_assoc, mul_comm z⁻¹ _, mul_assoc, inv_mul_cancel₀ hz.ne', mul_one, mul_add,
    mul_left_comm z⁻¹, Finset.mul_sum] at t
  have s1 : z⁻¹ * (0.61:ℝ)^L ≤ 3 * rate M := FitsWindowRate.singleton hp hps hh hL
  refine t.trans ((add_le_add
    (mul_le_mul_of_nonneg_left s1 (by positivity)) (sum_le_card_nsmul _ _ (3 * rate M) ?_)).trans ?_)
  · intro a ha
    exact FitsWindowRate.paired hp hps hh (mem_filter.mp ha).2
  · rw [nsmul_eq_mul, ← add_mul]
    have hp' : (p:ℝ) ≤ M := by exact_mod_cast (show p ≤ M by omega)
    have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hq : (↑(M+p : ℕ) : ℝ) + ((pairs M (M+p) L).card:ℝ) ≤ 3*(M:ℝ)^2 := by
      push_cast
      nlinarith [pairs_card (Q := M+p) (M := M) (L := L) (by omega)]
    calc
      _ ≤ 3*(M:ℝ)^2 * (3 * rate M) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by ring

private theorem byWords {M H : ℕ} {U : Finset ℤ} {B : ℝ}
    (R : List Bool → Prop)
    (many : ∀ w, R w → M ≤ w.count true)
    (goal : ∀ F : Finset (List Bool), (∀ w ∈ F, R w) → (F.card:ℝ) ≤ B)
    (ex : ∀ u ∈ U, ∃ a, Mark H M u a ∧ R a) :
    (U.card:ℝ) ≤ B := by
  classical
  choose! a ha using ex
  have inj : Set.InjOn a U := by
    intro u hu v hv eq
    have h := ha u hu
    rw [eq] at h
    exact h.1.unique (ha v hv).1 (many _ h.2)
  rw [← card_image_of_injOn inj]
  apply goal
  intro w hw
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
  exact (ha u hu).2

private def small (H M p : ℕ) (u : ℤ) : Prop :=
  10000*p ≤ 6417*M ∧ ∃ a, Mark H M u a ∧ a.length = M+p ∧ a.count true = M

private def big (H M : ℕ) (t : ℕ × ℕ) (u : ℤ) : Prop :=
  6417*M ≤ 10000*t.1 ∧ 100000*(t.1+t.2) ≤ 64814*M ∧
    ∃ a, Mark H M u a ∧ a.length = M+t.1+372*M/10000+t.2 ∧
      (a.take (M+t.1)).count true = M ∧ a.count true = M+372*M/10000

private theorem smallBound {M p H : ℕ} {U : Finset ℤ}
    (ok : ∀ u ∈ U, small H M p u) : (U.card:ℝ) ≤ rate M := by
  rcases U.eq_empty_or_nonempty with e|⟨u,hu⟩
  · rw [e,card_empty,Nat.cast_zero]; unfold rate; positivity
  apply byWords (H := H) (M := M) (fun w => w.length = M+p ∧ w.count true = M)
    (fun _ hw => hw.2.ge)
  · intro F hf
    exact shortWords (ok u hu).1 (fun w hw => (hf w hw).1) (fun w hw => (hf w hw).2)
  · exact fun v hv => (ok v hv).2

private theorem bigBound {M H : ℕ} {t : ℕ × ℕ} {U : Finset ℤ}
    (large : 20000 ≤ M) (ok : ∀ u ∈ U, big H M t u) :
    (U.card:ℝ) ≤ 9 * (M:ℝ)^2 * rate M := by
  rcases U.eq_empty_or_nonempty with e|⟨u,hu⟩
  · rw [e,card_empty,Nat.cast_zero]; unfold rate; positivity
  let h := 372*M/10000
  apply byWords (H := H) (M := M) (fun w => w.length = M+t.1+h+t.2 ∧
    (w.take (M+t.1)).count true = M ∧ w.count true = M+h ∧
      FitsWindowDeterminant.Allowed H M h w)
    (fun w hw => (Nat.le_add_right M h).trans hw.2.2.1.ge)
  · intro F hf
    exact longWords (L := 371*M/10000) large (ok u hu).1 (ok u hu).2.1 rfl rfl
      (fun w hw => (hf w hw).1) (fun w hw => (hf w hw).2.1)
      (fun w hw => (hf w hw).2.2.1) (fun w hw => (hf w hw).2.2.2)
  · intro v hv
    obtain ⟨w, mark, l, c, d⟩ := (ok v hv).2.2
    exact ⟨w, mark, l, c, d, mark.allowed d⟩

theorem count {M H : ℕ} {U : Finset ℤ} (large : 20000 ≤ M)
    (paths : ∀ u ∈ U, ∃ w : List Bool, Mark H M u w ∧ M < w.count true ∧
      1000*w.count true ≤ 1108*M ∧ (2:ℕ)^w.length ≤ 3^(w.count true)) :
    (U.card:ℝ) ≤ 40 * (M:ℝ)^4 * (3:ℝ)^((0.999925:ℝ)*M) := by
  classical
  let I := range (M+1)
  have cv : ∀ u ∈ U, (∃ p ∈ I, small H M p u) ∨ (∃ t ∈ I ×ˢ I, big H M t u) := by
    intro u hu
    obtain ⟨w, mark, depth, cap, price⟩ := paths u hu
    rcases cut mark depth cap price with ⟨p,hp,ok⟩ | ⟨p,hp,s,hs,ok⟩
    · exact Or.inl ⟨p, mem_range.mpr (by omega), ok⟩
    · exact Or.inr ⟨(p,s), mem_product.mpr
        ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ok⟩
  have c := cover_two (f := fun _ => (1:ℝ)) (by intros; norm_num)
    (small H M) (big H M) cv
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at c
  refine c.trans ((add_le_add (sum_le_card_nsmul I _ (rate M) ?_)
    (sum_le_card_nsmul (I ×ˢ I) _ (9*(M:ℝ)^2*rate M) ?_)).trans ?_)
  · intro p _
    exact smallBound (fun u hu => (mem_filter.mp hu).2)
  · intro t _
    exact bigBound large (fun u hu => (mem_filter.mp hu).2)
  · rw [nsmul_eq_mul, nsmul_eq_mul, card_product, show I.card = M+1 from card_range _]
    push_cast
    change _ ≤ 40 * (M:ℝ)^4 * rate M
    have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hr : 0 ≤ rate M := by unfold rate; positivity
    calc
      _ = ((M:ℝ)+1 + ((M:ℝ)+1)^2 * (9*(M:ℝ)^2)) * rate M := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hr
        have h1 : (M:ℝ)+1 ≤ 2*M := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (M:ℝ) ≤ (M:ℝ)^4 := le_self_pow₀ hm (by decide)
        nlinarith only [h1,h3,mul_le_mul_of_nonneg_right h2 (sq_nonneg (M:ℝ)),hm]

#print axioms count

end
end CollatzConjecture.FitsWindowCount

/-!
# Counting actual Fits buyers with a direct payment above depth N+5

The lift is a function of the buyer index alone. It is injective on
the Fits indices, so counting its image counts each buyer exactly once,
even if several clocks or starting points give direct payments.
-/

namespace CollatzConjecture.FitsWindowActual

open Function SparseCylinderFitsCount FitsWindowCut

/-- The full direct payment condition. Only the number of odd departures
is capped. The clock and starting point are existentially quantified. -/
def Direct (N k : ℕ) : Prop :=
  Fits N k ∧ ∃ y j : ℕ, 0 < y ∧ shortcutStep^[j] y = 972*k+67 ∧
    196609*y ≤ 10+144*k ∧ N+5 < shortcutOddCount j y ∧
    1000*shortcutOddCount j y ≤ 1108*(N+5)

noncomputable def buyers (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^(4*N+100)*3^N)).filter (Direct N)

/-- The range in the finite enumeration contains every Fits index. -/
theorem fits_lt {N k : ℕ} (fit : Fits N k) : k < 2^(4*N+100)*3^N := by
  have h := fit.2.2
  rw [tval, pow_add 3 N 5, ← mul_assoc] at h
  omega

theorem mem_buyers {N k : ℕ} : k ∈ buyers N ↔ Direct N k := by
  classical
  rw [buyers, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨fits_lt h.1, h⟩⟩

/-- The integer multiplying the high binary power in the target plus one. -/
def lift (N k : ℕ) : ℤ := (972*(k : ℤ)+68) / 2^(4*N+102)

theorem lift_eq {N k : ℕ} (fit : Fits N k) :
    2^(4*N+102) * lift N k = 972*(k : ℤ)+68 := by
  obtain ⟨v, hv⟩ := fit.1
  have ev : 972*k+68 = 2^(4*N+102)*v := by
    calc
      _ = 4*tval k := by unfold tval; omega
      _ = _ := by rw [hv, show 4*N+102 = 4*N+100+2 by omega, pow_add]; ring
  have eq : 972*(k : ℤ)+68 = 2^(4*N+102)*(v : ℤ) := by exact_mod_cast ev
  exact Int.mul_ediv_cancel' ⟨v, eq⟩

theorem lift_injective {N k l : ℕ} (fk : Fits N k) (fl : Fits N l)
    (eq : lift N k = lift N l) : k = l := by
  have h := lift_eq fk
  rw [eq, lift_eq fl] at h
  omega

theorem lift_path {N k : ℕ} (hk : k ∈ buyers N) :
    ∃ w : List Bool, Mark (4*N+102) (N+5) (lift N k) w ∧
      N+5 < w.count true ∧ 1000*w.count true ≤ 1108*(N+5) ∧
      (2 : ℕ)^w.length ≤ 3^(w.count true) := by
  obtain ⟨fit, y, j, _, hit, cash, depth, cap⟩ := mem_buyers.mp hk
  obtain ⟨u, w, pos, small, eq, run, len, cnt, price⟩ :=
    FitsWindowBuyers.actual fit hit cash depth cap
  have el : lift N k = u := by
    unfold lift
    rw [show 972*(k : ℤ)+68 = 2^(4*N+102)*u by omega]
    exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [el]
  exact ⟨w, ⟨pos, small, y, run⟩, by rwa [cnt], by rwa [cnt], by rwa [len]⟩

/-- An explicit bound for the entire set of Fits buyers in the given range. -/
theorem buyers_card {N : ℕ} (large : 20000 ≤ N+5) :
    ((buyers N).card : ℝ) ≤ 40 * ((N+5 : ℕ) : ℝ)^4 *
      (3 : ℝ)^((0.999925 : ℝ)*((N+5 : ℕ) : ℝ)) := by
  have eq : ((buyers N).image (lift N)).card = (buyers N).card := by
    apply Finset.card_image_of_injOn
    intro k hk l hl
    exact lift_injective (mem_buyers.mp hk).1 (mem_buyers.mp hl).1
  rw [← eq]
  apply FitsWindowCount.count (H := 4*N+102) large
  intro u hu
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
  exact lift_path hk

#print axioms buyers_card

end CollatzConjecture.FitsWindowActual
