import Collatz.Community.Ledger.UniformGainForcing

/-! A single integer moment encodes all the odd-count frequencies without
carries. Remove the low digits by division and add the rest modulo B-1.
This avoids iterating over a dyadic block in a kernel calculation. -/
namespace CollatzConjecture.MomentTailDigits
open Finset VisitShellCompression
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem digit_sum (s : Finset ℕ) (f : ℕ → ℕ) (B : ℕ) (hb : 2 ≤ B) :
    (∑ i ∈ s, B ^ f i) ≡ s.card [MOD B-1] := by
  have he : B ≡ 1 [MOD B-1] := by
    change B % (B-1) = 1 % (B-1)
    calc
      _ = (1+(B-1)) % (B-1) := congrArg (fun a => a % (B-1)) (by omega)
      _ = _ := Nat.add_mod_right _ _
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha,add_comm s.card]
    simpa only [one_pow] using (he.pow (f a)).add ih

theorem extract (s : Finset ℕ) (f : ℕ → ℕ) (B t : ℕ) (hb : s.card+1 < B) :
    (s.filter (fun i => t < f i)).card =
    ((∑ i ∈ s, B ^ f i) / B^(t+1)) % (B-1) := by
  let U := s.filter (fun i => t < f i)
  let V := s.filter (fun i => ¬ t < f i)
  let g (i : ℕ) := f i - (t+1)
  let y := ∑ i ∈ U, B ^ g i
  let z := ∑ i ∈ V, B ^ f i
  have hp : 0 < B := by omega
  have hu : U.card < B-1 := by
    have : U.card ≤ s.card := card_filter_le _ _
    omega
  have hz : z < B^(t+1) := by
    calc
      _ ≤ ∑ _i ∈ V, B^t := sum_le_sum fun i hi =>
        Nat.pow_le_pow_right hp (le_of_not_gt (mem_filter.mp hi).2)
      _ = V.card * B^t := by simp
      _ < B^(t+1) := by
        rw [pow_succ']
        have hv : V.card ≤ s.card := card_filter_le _ _
        simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_right
          (show V.card < B by omega) (pow_pos hp t)
  have hs : (∑ i ∈ s, B ^ f i) = B^(t+1)*y + z := by
    rw [← sum_filter_add_sum_filter_not s (fun i => t < f i)]
    change (∑ i ∈ U, B ^ f i) + z = B^(t+1)*y + z
    unfold y
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have h : t < f i := (mem_filter.mp hi).2
    unfold g
    rw [← pow_add,Nat.add_sub_of_le (show t+1 ≤ f i from h)]
  have hd : (∑ i ∈ s, B ^ f i) / B^(t+1) = y := by
    rw [hs,add_comm,Nat.add_mul_div_left _ _ (pow_pos hp (t+1)),Nat.div_eq_of_lt hz,zero_add]
  rw [hd]
  have h := digit_sum U g B (by omega)
  exact ((show y % (B-1) = U.card % (B-1) from h).trans (Nat.mod_eq_of_lt hu)).symm

def tail (b t : ℕ) : ℕ :=
  let B := 2^(b+1)+2
  ((1+B)^(b+1) / B^(t+1)) % (B-1)

theorem exact_tail (b t : ℕ) :
    ((range (2^(b+1))).filter (fun i => t < shortcutOddCount (b+1) i)).card =
      tail b t := by
  let B : ℕ := 2^(b+1)+2
  have h := sum_shortcutOddCount_pow_dyadic B (b+1) 1
  simp only [mul_one,one_smul] at h
  rw [extract _ _ B t (by rw [card_range]; unfold B; omega),h]
  rfl

theorem shell (b t : ℕ) (ht : 3^t ≤ 2^b) :
    (high (b+1)).card ≤ tail b t := by
  rw [← exact_tail]
  apply card_le_card
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  apply mem_filter.mpr
  refine ⟨hi,?_⟩
  by_contra! h
  have h' := (Nat.pow_le_pow_right (by decide : 0 < 3) h).trans ht
  rw [shortcutSlope_eq_three_pow,pow_succ] at hg
  omega

#print axioms extract
#print axioms exact_tail
#print axioms shell
end CollatzConjecture.MomentTailDigits
