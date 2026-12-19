import Collatz.Ledger.PowerMidpointMass

/-!
# Fixed shifts, dilations and residue classes for summable exceptions

Use the scaled counting version. In particular, any fixed finite
number of exclusions may be combined before applying the result.
-/
namespace CollatzConjecture.PowerWindowFilter
open Finset Filter
open PowerBoundaryCollect (tally as_card)
open PowerBoundaryMeans (Small scaled mass mass_nonneg scaled_sum)
open PowerBoundaryVariation (mono)
open PowerBoundaryQuartet (mark)
open PowerMidpointMass (add)
open scoped Classical
noncomputable section
set_option maxHeartbeats 38000000
set_option maxRecDepth 45000

abbrev Tiny (p : ℕ → Prop) := Small (tally p)
variable {p q : ℕ → Prop} {a b d r : ℕ}

theorem Tiny.sub (s : Tiny q) (f : ∀ n, p n → q n) : Tiny p := by
  apply Summable.of_nonneg_of_le (mass_nonneg _) _ s
  intro j
  unfold mass
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [as_card,as_card]
  apply card_le_card
  intro i h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,f i (mem_filter.mp h).2⟩

theorem Tiny.union (s : Tiny p) (t : Tiny q) : Tiny (fun i => p i ∨ q i) := by
  have e (n : ℕ) : tally (fun i => p i ∨ q i) n ≤ tally p n + tally q n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      simp only [add]
      by_cases x : p n <;> by_cases y : q n <;> simp [mark,x,y] <;> omega
  apply Summable.of_nonneg_of_le (mass_nonneg _) _ (s.add t)
  intro j
  change mass _ _ ≤ mass (tally p) j + mass (tally q) j
  unfold mass
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast e (4^j)) (by positivity)

theorem Tiny.inject (s : Tiny q) (f : ℕ → ℕ) (m : ℕ)
    (hit : ∀ i, p i → q (f i))
    (inj : ∀ i j, p i → p j → f i=f j → i=j)
    (size : ∀ i n, i<n → p i → f i < m*n) : Tiny p := by
  have e (n : ℕ) : tally p n ≤ tally q (m*n) := by
    rw [as_card,as_card]
    apply card_le_card_of_injOn f
    · intro i u
      obtain ⟨l,r⟩:=mem_filter.mp u
      exact mem_filter.mpr ⟨mem_range.mpr (size _ _ (mem_range.mp l) r),hit i r⟩
    intro i u j v
    exact inj i j (mem_filter.mp u).2 (mem_filter.mp v).2
  apply Summable.of_nonneg_of_le (mass_nonneg _) _ (scaled_sum (mono _) s m)
  exact fun j => div_le_div_of_nonneg_right (Nat.cast_le.mpr (e _)) (by positivity)

theorem Tiny.early (d : ℕ) : Tiny (fun n => n < d) := by
  apply PowerBoundaryReciprocal.small
  apply summable_of_ne_finset_zero (s:=range d)
  intro n h
  simp [PowerBoundaryReciprocal.reciprocal,mark,show ¬n<d from fun a => h (mem_range.mpr a)]

def usual : Filter ℕ where
  sets := {s | Tiny (fun n => n ∉ s)}
  univ_sets := (Tiny.early 0).sub (by simp)
  sets_of_superset := by
    intro s t h st
    exact Tiny.sub h (fun _ v w => v (st w))
  inter_sets := by
    intro s t h u
    exact (Tiny.union h u).sub (fun n v => by
      exact or_iff_not_imp_left.mpr (fun l r => v ⟨not_not.mp l,r⟩))

theorem outside (s : Tiny p) : ∀ᶠ n in usual, ¬p n := by
  exact s.sub (fun n h => by simpa using h)

theorem remove_bad (s : ∀ᶠ n in usual, ¬p n) : Tiny p := by
  apply Tiny.sub (q:=fun n => ¬¬p n) s
  exact fun _ h u => u h

theorem late (d : ℕ) : ∀ᶠ n in usual, d ≤ n := by
  simpa using outside (Tiny.early d)

theorem affine (s : ∀ᶠ n in usual, p n) (a b : ℕ) (u : 0 < a) :
    ∀ᶠ n in usual, p (a*n+b) := by
  change Tiny (fun n => ¬p (a*n+b))
  change Tiny (fun n => ¬p n) at s
  apply Tiny.inject s (fun n => a*n+b) (a+b)
  · exact fun _ h => h
  · intro i j _ _ e
    exact Nat.eq_of_mul_eq_mul_left u (Nat.add_right_cancel e)
  intro i n h _
  rw [Nat.add_mul]
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h u)
    (Nat.le_mul_of_pos_right b (by omega))

theorem translate (s : ∀ᶠ n in usual, p n) (b : ℕ) :
    ∀ᶠ n in usual, p (n+b) := by
  simpa using affine s 1 b (by decide)

theorem back (s : ∀ᶠ n in usual, p n) (b : ℕ) :
    ∀ᶠ n in usual, p (n-b) := by
  change Tiny (fun n => ¬p (n-b))
  change Tiny (fun n => ¬p n) at s
  have t : Tiny (fun n => b ≤ n ∧ ¬p (n-b)) := by
    apply Tiny.inject s (fun n => n-b) 1
    · exact fun _ h => h.2
    · intro i j h q e
      have:=h.1
      have:=q.1
      omega
    intro i n h _
    rw [one_mul]
    omega
  exact ((Tiny.early b).union t).sub (fun n v => by
    rcases lt_or_ge n b with u|u
    · exact .inl u
    exact .inr ⟨u,v⟩)

theorem near (s : ∀ᶠ n in usual, p n) (b : ℕ) :
    ∀ᶠ n in usual, ∀ t, t ≤ n+b → n ≤ t+b → p t := by
  induction b with
  | zero =>
    filter_upwards [s] with n v t a c
    rwa [show t=n by omega]
  | succ b ih =>
    filter_upwards [ih,translate s (b+1),back s (b+1)] with n v r l t a c
    by_cases u : t=n+(b+1)
    · exact u.symm ▸ r
    by_cases z : t=n-(b+1)
    · exact z.symm ▸ l
    exact v t (by omega) (by omega)

theorem all_lt {g : ℕ → ℕ → Prop} (m : ℕ)
    (s : ∀ i < m, ∀ᶠ n in usual, g i n) : ∀ᶠ n in usual, ∀ i < m, g i n := by
  induction m with
  | zero => exact Eventually.of_forall (by simp)
  | succ m ih =>
    filter_upwards [ih (fun j b => s j (by omega)),s m (by omega)] with n a b
    intro i h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with v|rfl
    · exact a _ v
    exact b

theorem branch (d r : ℕ) (s : ∀ᶠ n in usual, p (d*n+r)) :
    ∀ᶠ n in usual, n%d=r → p n := by
  change Tiny (fun n => ¬(n%d=r → p n))
  change Tiny (fun n => ¬p (d*n+r)) at s
  apply Tiny.inject s (fun n => n/d) 1
  · intro n h
    obtain ⟨a,b⟩:=not_imp.mp h
    rw [←a,Nat.div_add_mod]
    exact b
  · intro i j h g e
    have u:=Nat.div_add_mod i d
    have v:=Nat.div_add_mod j d
    rw [(not_imp.mp h).1,e] at u
    rw [(not_imp.mp g).1] at v
    exact u.symm.trans v
  intro i n h _
  rw [one_mul]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) h

theorem residues (hd : 0 < d)
    (s : ∀ r < d, ∀ᶠ n in usual, p (d*n+r)) : ∀ᶠ n in usual, p n := by
  have u:=all_lt (g:=fun r n => n%d=r → p n) d (fun r v => branch d r (s r v))
  filter_upwards [u] with n t
  exact t _ (Nat.mod_lt _ hd) rfl

#print axioms Tiny.sub
#print axioms Tiny.union
#print axioms Tiny.inject
#print axioms Tiny.early
#print axioms outside
#print axioms remove_bad
#print axioms late
#print axioms affine
#print axioms translate
#print axioms back
#print axioms near
#print axioms all_lt
#print axioms branch
#print axioms residues
end
end CollatzConjecture.PowerWindowFilter
