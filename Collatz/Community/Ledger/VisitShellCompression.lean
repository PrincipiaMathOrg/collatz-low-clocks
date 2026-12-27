import Collatz.Ledger.ShortcutOddCountMoment

/- For each scale, count the difference of two visit counts along one
   simple segment. A shift of clocks removes the small image term from
   the ordinary dyadic packing argument. No data or finite search. -/
namespace CollatzConjecture.VisitShellCompression
open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

def high (b : ℕ) : Finset ℕ :=
  (range (2^b)).filter (fun r => 2^b < 2*shortcutSlope b r)

theorem unit_after_odd {n : ℕ} (ho : ¬Even n) (i : ℕ) :
    shortcutStep^[i+1] n % 3 ≠ 0 := by
  induction i with
  | zero =>
    rw [iterate_one,shortcutStep,ite_eq_right ho]
    rw [Nat.even_iff] at ho
    omega
  | succ i ih =>
    rw [iterate_succ_apply',shortcutStep]
    split_ifs with h <;> rw [Nat.even_iff] at h <;> omega

theorem same_block {x y b : ℕ}
    (hx : x < 3*2^b) (hy : y < 3*2^b)
    (h : (x%3,x%2^b) = (y%3,y%2^b)) : x=y := by
  have hc := (show Nat.Coprime 3 2 by norm_num).pow_right b
  have he : Nat.ModEq (3*2^b) x y :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using he

private theorem slope_mod (x b : ℕ) : shortcutSlope b (x%2^b) = shortcutSlope b x := by
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,shortcutOddCount_mod_pow]

/-- Indices are 0,...,L-1. All sampled values are prime to three. -/
theorem visit_shell (x : ℕ → ℕ) (L b : ℕ)
    (hinj : Set.InjOn x ↑(range L))
    (hu : ∀ i < L, x i % 3 ≠ 0)
    (horb : ∀ i, x (i+b) = shortcutStep^[b] (x i)) :
    ((range L).filter (fun i => 3*2^b ≤ 2*x i ∧ x i < 3*2^b)).card ≤
      2*(high b).card+b := by
  let U := (range L).filter (fun i => x i < 3*2^b)
  let V := (range L).filter (fun i => 2*x i < 3*2^b)
  let P := fun i => 2^b < 2*shortcutSlope b (x i)
  let _ : DecidablePred P := fun i => Nat.decLt _ _
  have hc : (U.filter P).card ≤ 2*(high b).card := by
    let R := ({1,2} : Finset ℕ) ×ˢ high b
    have hr : R.card = 2*(high b).card := by simp [R]
    rw [← hr]
    apply card_le_card_of_injOn (fun i => (x i % 3,x i % 2^b))
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      obtain ⟨hl,_⟩ := mem_filter.mp hi
      have h3 := hu i (mem_range.mp hl)
      apply mem_product.mpr
      refine ⟨by simp; omega,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩⟩
      rw [slope_mod]
      exact hp
    · intro i hi j hj he
      obtain ⟨li,xi⟩ := mem_filter.mp (mem_filter.mp hi).1
      obtain ⟨lj,xj⟩ := mem_filter.mp (mem_filter.mp hj).1
      exact hinj li lj (same_block xi xj he)
  have hd : (U.filter (fun i => ¬P i)).card ≤ V.card + b := by
    apply le_trans (b:=(V ∪ Ico L (L+b)).card)
    · apply card_le_card_of_injOn (fun i => i+b)
      · intro i hi
        obtain ⟨hi,hp⟩ := mem_filter.mp hi
        obtain ⟨hl,hx⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hl
        apply mem_union.mpr
        by_cases hb : i+b < L
        · left
          apply mem_filter.mpr
          refine ⟨mem_range.mpr hb,?_⟩
          have ht := (shortcutIterate_lt_slope_mul_iff b (x i) 3).mpr (by rwa [mul_comm])
          rw [horb]
          unfold P at hp
          omega
        · right
          exact mem_Ico.mpr ⟨Nat.le_of_not_lt hb,Nat.add_lt_add_right hiL b⟩
      · intro i _ j _ hij
        exact Nat.add_right_cancel hij
    · simpa using card_union_le V (Ico L (L+b))
  have hupp := card_filter_add_card_filter_not (s:=U) P
  have hsplit := card_filter_add_card_filter_not (s:=U) (fun i => 2*x i < 3*2^b)
  have heq : U.filter (fun i => 2*x i < 3*2^b) = V := by
    ext i
    simp only [U,V,mem_filter,mem_range]
    omega
  have heq' : U.filter (fun i => ¬2*x i < 3*2^b) =
      (range L).filter (fun i => 3*2^b ≤ 2*x i ∧ x i < 3*2^b) := by
    ext i
    simp only [U,mem_filter,mem_range]
    omega
  rw [heq,heq'] at hsplit
  omega

theorem shortcut_shell {n : ℕ} (ho : ¬Even n) (L b : ℕ)
    (hinj : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L)) :
    ((range L).filter (fun i => 3*2^b ≤ 2*shortcutStep^[i+1] n ∧
      shortcutStep^[i+1] n < 3*2^b)).card ≤ 2*(high b).card + b := by
  refine visit_shell (fun i => shortcutStep^[i+1] n) L b hinj
    (fun i _ => unit_after_odd ho i) ?_
  intro i
  rw [← iterate_add_apply,show i+b+1=b+(i+1) by omega]

#print axioms visit_shell
#print axioms shortcut_shell
end CollatzConjecture.VisitShellCompression
