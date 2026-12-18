import Collatz.Community.Ledger.BatchedTerminalWindows
import Collatz.Ledger.ShortcutOddCountMoment

/-! Distinct occupied prefixes with the same number of odd steps cannot
have the same endpoint. This limits the reuse of an exceptional binary
window. No independence between residues is assumed. -/
namespace CollatzConjecture.EndpointCrowding
open Function Finset Q5InversePrefix PairedTerminalWindow BatchedTerminalWindows
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- A shorter binary prefix giving the same endpoint and odd count pays
for the longer one above the bottom lift. At equal widths the smaller
positive residue pays for all lifts, including the bottom. -/
theorem collision (r z h g t : ℕ) (hp : 0 < z + 2^g*t)
    (hlt : z + 2^g*t < r + 2^h*t) (hk : odds r h = odds z g)
    (hy : shortcutStep^[h] r = shortcutStep^[g] z) :
    MeetsSmaller (r+2^h*t) := by
  apply via_target _ (z+2^g*t) h g hp hlt
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,slope_count,slope_count,hk,hy]

theorem outside (z r h L : ℕ) (hz : 0 < z) (hlt : z < r)
    (hk : odds r h = odds z h) (hy : shortcutStep^[h] r = shortcutStep^[h] z) :
    fiber r h L = ∅ := by
  apply eq_empty_of_forall_notMem
  intro n hn
  obtain ⟨_,hr,_,hno⟩ := mem_filter.mp hn
  have he : r + 2^h*(n/2^h) = n := by rw [← hr,Nat.mod_add_div]
  exact hno (he ▸ collision r z h h (n/2^h) (by omega) (by omega) hk hy)

theorem short_end (h r : ℕ) (hr : r < 2^h) : shortcutStep^[h] r < 3^(odds r h) := by
  have ht := (shortcutIterate_lt_slope_mul_iff h r 1).mpr (by simpa using hr)
  simpa only [slope_count, mul_one, one_mul] using ht

/-- A simultaneous charge over all occupied prefixes at (h,k).
The upper bound U only depends on the binary window origin. -/
theorem excess (A : Finset ℕ) (h k L d C Q : ℕ) (s U : ℕ → ℕ)
    (hq : 3^k ≤ 2^d*Q)
    (ha : ∀ r ∈ A, 0 < r ∧ r < 2^h ∧ odds r h = k ∧ (fiber r h L).Nonempty)
    (hshift : ∀ r ∈ A, s r < 2^d ∧ 3^k * s r ≡ shortcutStep^[h] r [MOD 2^d])
    (hu : ∀ r ∈ A, (fiber r h L).card ≤ U (s r)) :
    ∑ r ∈ A, ((fiber r h L).card-C) ≤ Q * ∑ j ∈ range (2^d), (U j-C) := by
  let f : ℕ → ℕ × ℕ := fun r => (s r,shortcutStep^[h] r / 2^d)
  let B := range (2^d) ×ˢ range Q
  have hs : A.image f ⊆ B := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    obtain ⟨_,hr',hk,_⟩ := ha r hr
    have he := short_end h r hr'
    rw [hk] at he
    apply mem_product.mpr
    refine ⟨mem_range.mpr (hshift r hr).1,mem_range.mpr ?_⟩
    change shortcutStep^[h] r / 2^d < Q
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^d)).mpr
    rw [mul_comm]
    exact he.trans_le hq
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x < y → shortcutStep^[h] x ≠ shortcutStep^[h] y := by
    intro x hx y hy hlt he
    have ho := outside x y h L (ha x hx).1 hlt
      ((ha y hy).2.2.1.trans (ha x hx).2.2.1.symm) he.symm
    exact (ha y hy).2.2.2.ne_empty ho
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    have he : s x = s y := congrArg Prod.fst hxy
    have hd : shortcutStep^[h] x / 2^d = shortcutStep^[h] y / 2^d := congrArg Prod.snd hxy
    have hm := (hshift x hx).2
    rw [he] at hm
    have hh : shortcutStep^[h] x % 2^d = shortcutStep^[h] y % 2^d :=
      hm.symm.trans (hshift y hy).2
    have eq : shortcutStep^[h] x = shortcutStep^[h] y := by
      have h1 := Nat.mod_add_div (shortcutStep^[h] x) (2^d)
      rw [hh,hd,Nat.mod_add_div] at h1
      exact h1.symm
    rcases lt_trichotomy x y with hlt|heq|hgt
    · exact (hsep x hx y hy hlt eq).elim
    · exact heq
    · exact (hsep y hy x hx hgt eq.symm).elim
  calc
    _ ≤ ∑ r ∈ A, (U (s r)-C) := sum_le_sum fun r hr => Nat.sub_le_sub_right (hu r hr) C
    _ = ∑ p ∈ A.image f, (U p.1-C) := by rw [sum_image hinj]
    _ ≤ ∑ p ∈ B, (U p.1-C) := sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
    _ = _ := by simp [B,sum_product,Finset.mul_sum]

#print axioms collision
#print axioms short_end
#print axioms excess
end CollatzConjecture.EndpointCrowding
