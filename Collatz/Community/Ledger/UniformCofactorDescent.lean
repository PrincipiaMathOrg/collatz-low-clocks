import Collatz.Community.Ledger.MixedFirstDropCensus
import Collatz.Ledger.ShortcutOddCountMoment

/-! First descent in every complete cofactor block. An arbitrary previous
binary history and an arbitrary odd stride, including any fixed power of
three, are allowed. A block need not start at the origin. -/
namespace CollatzConjecture.UniformCofactorDescent
open Function Finset Q5InversePrefix PairedTerminalWindow LiftedLateDescent MixedFirstDropCensus
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4000

private theorem compatible (x D : ℕ) : odds x D = shortcutOddCount D x := by
  apply Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ))
  change (3:ℕ)^odds x D = 3^shortcutOddCount D x
  rw [← slope_count,shortcutSlope_eq_three_pow]

/-- Permute the full binary period using the odd stride. -/
theorem moment (x A D : ℕ) (hc : Nat.Coprime 2 A) :
    (∑ i ∈ range (2^D), (2:ℕ)^odds (x+A*i) D) = 3^D := by
  let e (i : Fin (2^D)) : Fin (2^D) :=
    ⟨(A*i.val+x)%2^D, Nat.mod_lt _ (by positivity)⟩
  have hi : Injective e := by
    intro i j h
    have hm : A*i.val+x ≡ A*j.val+x [MOD 2^D] := congrArg Fin.val h
    have ht := (Nat.ModEq.add_right_cancel' x hm).cancel_left_of_coprime (hc.pow_left D)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] using ht)
  let E := Equiv.ofBijective e ((Finite.injective_iff_bijective).1 hi)
  let f (i : ℕ) := (2:ℕ)^shortcutOddCount D i
  let g (i : ℕ) := f ((A*i+x)%2^D)
  have hs : (∑ i : Fin (2^D), g (i : ℕ)) = ∑ i : Fin (2^D), f (i : ℕ) :=
    Equiv.sum_comp E (fun i : Fin (2^D) => f i.val)
  have hs' : (∑ i ∈ range (2^D),g i) = ∑ i ∈ range (2^D),f i := by
    simpa only [Fin.sum_univ_eq_sum_range] using hs
  simp only [g,f,shortcutOddCount_mod_pow] at hs'
  calc
    _ = ∑ i ∈ range (2^D), (2:ℕ)^shortcutOddCount D (A*i+x) := by
      apply sum_congr rfl
      intro i _
      rw [add_comm x,compatible]
    _ = _ := hs'.trans (by simpa using sum_shortcutOddCount_pow_dyadic (2:ℕ) D 1)

noncomputable def slow (r h M D : ℕ) : Finset ℕ :=
  (range (2^D)).filter fun i =>
    ∀ j ≤ h+D, r+2^h*(M*i) ≤ shortcutStep^[j] (r+2^h*(M*i))

theorem count (r h M D L : ℕ) (hr : 2048 ≤ r) (hc : Nat.Coprime 2 M)
    (hd : 0 < h+D) (hp : 65*(odds r h + L) ≤ 41*(h+D)+65) :
    (slow r h M D).card * 2^L ≤ 3^D := by
  let x := shortcutStep^[h] r
  let A := 3^(odds r h)*M
  have hA : Nat.Coprime 2 A :=
    ((show Nat.Coprime 2 3 by decide).pow_right _).mul_right hc
  have high : ∀ i ∈ slow r h M D, L ≤ odds (x+A*i) D := by
    intro i hi
    by_contra! hf
    let n := r+2^h*(M*i)
    have hn : 2048 ≤ n := by dsimp [n]; omega
    have he : odds n (h+D) = odds r h + odds (x+A*i) D := by
      dsimp [n,A,x]
      rw [odds_add,odds_periodic r h _ h le_rfl,shortcutIterate_add_pow,slope_count,
        mul_assoc (3^odds r h)]
    have hg : 65*odds n (h+D) ≤ 41*(h+D) := by omega
    have ht := close_prices _ _ hd hg
    have hl : ∀ j ≤ 0, 53*j ≤ 84*odds n j := by intro j hj; omega
    obtain ⟨_,_,j,hj,_,hs⟩ := drop_interval n 0 0 (h+D) hn (by omega) hl ht
    simp only [mul_zero,add_zero] at hs
    exact (not_lt_of_ge ((mem_filter.mp hi).2 j hj)) hs
  calc
    _ = ∑ _i ∈ slow r h M D, (2:ℕ)^L := by simp
    _ ≤ ∑ i ∈ slow r h M D, (2:ℕ)^odds (x+A*i) D :=
      sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide) (high i hi)
    _ ≤ ∑ i ∈ range (2^D), (2:ℕ)^odds (x+A*i) D :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := moment x A D hA

/-- At depth 41m more bits, at most one in 2^t can still be waiting
for a strict drop. The permitted t grows without bound. -/
theorem decay (r h M m t : ℕ) (hr : 2048 ≤ r) (hc : Nat.Coprime 2 M)
    (hm : 0 < m) (hp : 65*odds r h + 65*t ≤ 41*h+121*m+65) :
    (slow r h M (41*m)).card * 2^t ≤ 2^(41*m) := by
  have hs := count r h M (41*m) (t+24*m) hr hc (by omega) (by omega)
  have hlt : (3:ℕ)^(41*m) ≤ 2^(65*m) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (3:ℕ)^41 ≤ 2^65) _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(24*m))
  rw [mul_assoc,←pow_add,←pow_add,show 41*m+24*m=65*m by omega]
  exact hs.trans hlt

theorem after37 (r M : ℕ) (hr : 2048 ≤ r) (hc : Nat.Coprime 2 M) :
    (slow r 37 M 1517).card * 2^56 ≤ 2^1517 := by
  have hl : ∀ j, odds r j ≤ j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [odds]; split <;> omega
  exact decay r 37 M 37 56 hr hc (by decide) (by have := hl 37; omega)

#print axioms moment
#print axioms count
#print axioms decay
#print axioms after37
end CollatzConjecture.UniformCofactorDescent
