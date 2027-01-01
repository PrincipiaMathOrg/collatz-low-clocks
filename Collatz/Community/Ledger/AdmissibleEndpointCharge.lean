import Collatz.Community.Ledger.EndpointCrowding

/-! A necessary condition on the low endpoint reduces the multiplicity
of an exceptional window. This permits, for example, C7's unit restriction
and an inverse-visitor test with up to k ternary digits. -/
namespace CollatzConjecture.AdmissibleEndpointCharge
open Finset Function Q5InversePrefix PairedTerminalWindow EndpointCrowding
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem weighted (A : Finset ℕ) (h k L d C Q R : ℕ) (s U : ℕ → ℕ) (P : ℕ → Prop)
    (hq : 3^k ≤ 2^d*Q)
    (ha : ∀ r ∈ A, 0 < r ∧ r < 2^h ∧ odds r h = k ∧ (fiber r h L).Nonempty)
    (hshift : ∀ r ∈ A, s r < 2^d ∧ 3^k * s r ≡ shortcutStep^[h] r [MOD 2^d])
    (hp : ∀ r ∈ A, P (shortcutStep^[h] r))
    (hr : ∀ y < 2^d, ((range Q).filter (fun i => P (y+2^d*i))).card ≤ R)
    (hu : ∀ r ∈ A, (fiber r h L).card ≤ U (s r)) :
    ∑ r ∈ A, ((fiber r h L).card-C) ≤ R * ∑ j ∈ range (2^d), (U j-C) := by
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x < y → shortcutStep^[h] x ≠ shortcutStep^[h] y := by
    intro x hx y hy hlt he
    have ho := outside x y h L (ha x hx).1 hlt
      ((ha y hy).2.2.1.trans (ha x hx).2.2.1.symm) he.symm
    exact (ha y hy).2.2.2.ne_empty ho
  have bound : ∀ j : ℕ, (A.filter fun r => s r=j).card ≤ R := by
    intro j
    let y := 3^k*j%2^d
    have eq : ∀ r ∈ A.filter (fun r => s r=j),
        y+2^d*(shortcutStep^[h] r/2^d) = shortcutStep^[h] r := by
      intro r hrr
      obtain ⟨ha',hj⟩ := mem_filter.mp hrr
      have he := (hshift r ha').2
      rw [hj] at he
      have hm : y = shortcutStep^[h] r % 2^d := he
      rw [hm,Nat.mod_add_div]
    apply le_trans _ (hr y (Nat.mod_lt _ (by positivity)))
    apply card_le_card_of_injOn (fun r : ℕ => shortcutStep^[h] r / 2^d)
    · intro r hrr
      have hA := (mem_filter.mp hrr).1
      obtain ⟨_,hlt,hk,_⟩ := ha r hA
      have hs := short_end h r hlt
      rw [hk] at hs
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_,?_⟩
      · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^d)).mpr
        rw [mul_comm]
        exact hs.trans_le hq
      · rw [eq r hrr]
        exact hp r hA
    · intro x hx z hz he
      change shortcutStep^[h] x / 2^d = shortcutStep^[h] z / 2^d at he
      have hx' := (mem_filter.mp hx).1
      have hz' := (mem_filter.mp hz).1
      have hv := eq x hx
      rw [he,eq z hz] at hv
      rcases lt_trichotomy x z with hl|hl|hl
      · exact (hsep x hx' z hz' hl hv.symm).elim
      · exact hl
      · exact (hsep z hz' x hx' hl hv).elim
  calc
    _ ≤ ∑ r ∈ A, (U (s r)-C) := sum_le_sum fun r h => Nat.sub_le_sub_right (hu r h) C
    _ = ∑ j ∈ range (2^d), ∑ r ∈ A, (if s r=j then U j-C else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r hrr
      simp [(hshift r hrr).1]
    _ ≤ ∑ j ∈ range (2^d), R*(U j-C) := by
      apply sum_le_sum
      intro j _
      rw [← sum_filter, sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (bound j)
    _ = _ := (Finset.mul_sum _ _ _).symm

#print axioms weighted
end CollatzConjecture.AdmissibleEndpointCharge
