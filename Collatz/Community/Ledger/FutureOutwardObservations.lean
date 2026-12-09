import Collatz.Community.Ledger.ExitFluxIdentifiability
open Finset
noncomputable section
namespace CollatzConjecture.DyadicExitPotential

def oddValue (φ : ℕ → ℝ) (n : ℕ) := if Odd n then φ n else 0

private theorem boundary_prefix {p : ℕ → ℝ}
    (hp : ∀ n,p n=shortcutSurvival 1 n*p (shortcutStep n)) (φ : ℕ → ℝ) (R : ℕ) :
    (∑ n ∈ Icc 1 R,p n*(oddValue φ n-shortcutDualAdjoint (oddValue φ) n)) =
    shortcutDualOutwardFlux p φ R := by
  have h := shortcutDualAdjoint_boundary (φ:=oddValue φ) hp R
  have hin : shortcutDualInwardFlux p (oddValue φ) R=0 := by
    rw [shortcutDualInwardFlux_eq_even_shell]
    apply sum_eq_zero
    intro n _
    simp [oddValue, Nat.not_odd_iff_even.mpr (even_two_mul n)]
  have hout : shortcutDualOutwardFlux p (oddValue φ) R=shortcutDualOutwardFlux p φ R := by
    apply sum_congr rfl
    intro n hn
    obtain ⟨hi,ht⟩ := mem_filter.mp hn
    have hl := (mem_Icc.mp hi).2
    have ho : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro he
      rw [shortcutStep,ite_eq_left he] at ht
      omega
    simp [oddValue,ho]
  simpa only [hout,hin,sub_zero] using h

theorem outward_jump {p : ℕ → ℝ}
    (hp : ∀ n,p n=shortcutSurvival 1 n*p (shortcutStep n)) (φ : ℕ → ℝ)
    (n : ℕ) (ho : Odd n) :
    let y := shortcutStep n
    shortcutDualOutwardFlux p φ y-shortcutDualOutwardFlux p φ (y-1) =
      p y*oddValue φ y-p n*φ n := by
  let y := shortcutStep n
  have hne := Nat.not_even_iff_odd.mpr ho
  have hno := Nat.odd_iff.mp ho
  have hy : y=(3*n+1)/2 := by simp [y,shortcutStep,hne]
  have hyp : 0<y := by omega
  have hm : y%3=2 := by omega
  have hpar : (2*y-1)/3=n := by omega
  have heq : Icc 1 y=insert y (Icc 1 (y-1)) := by ext i; simp; omega
  have hnot : y∉Icc 1 (y-1) := by simp; omega
  change shortcutDualOutwardFlux p φ y-shortcutDualOutwardFlux p φ (y-1) = _
  rw [←boundary_prefix hp, ←boundary_prefix hp, heq, sum_insert hnot]
  rw [add_sub_cancel_right, mul_sub, OddNegativeStationaryAdapter.stationary_weighted_adjoint hp,
    ite_eq_left hm,hpar]
  simp [oddValue,ho,Nat.not_odd_iff_even.mpr (even_two_mul y),y]

/-- Tail observations control an odd value through its actual odd run, with
no assumption on earlier cutoffs. The depth is the dyadic valuation of n+1. -/
theorem odd_value_from_future {p : ℕ → ℝ}
    (hp : ∀ n,p n=shortcutSurvival 1 n*p (shortcutStep n)) (φ : ℕ → ℝ)
    (h t n : ℕ) (hfac : n+1=2^h*t) (ht : Odd t) (ε : ℝ)
    (hflux : ∀ R, n≤R → |shortcutDualOutwardFlux p φ R| ≤ ε) :
    |p n*oddValue φ n| ≤ 2*h*ε := by
  induction h generalizing t n with
  | zero =>
    simp only [pow_zero,one_mul] at hfac
    have htt := Nat.odd_iff.mp ht
    have he : Even n := Nat.even_iff.mpr (by omega)
    simp [oddValue,Nat.not_odd_iff_even.mpr he]
  | succ h ih =>
    rw [pow_succ] at hfac
    have hn : Odd n := Nat.odd_iff.mpr (by
      have he : n+1=2*(2^h*t) := by rw [hfac]; ring
      omega)
    let y := shortcutStep n
    have hno := Nat.odd_iff.mp hn
    have hy : y=(3*n+1)/2 := by simp [y,shortcutStep,Nat.not_even_iff_odd.mpr hn]
    have hgt : n<y := by omega
    have hyfac : y+1=2^h*(3*t) := by
      have e : 2*(y+1)=3*(n+1) := by omega
      rw [hfac] at e
      nlinarith only [e]
    have hind := ih (3*t) y hyfac (Odd.mul (by decide : Odd 3) ht)
      (fun R hR => hflux R (by omega))
    have hj := outward_jump hp φ n hn
    change shortcutDualOutwardFlux p φ y-shortcutDualOutwardFlux p φ (y-1) =
      p y*oddValue φ y-p n*φ n at hj
    have htri := abs_sub_le (shortcutDualOutwardFlux p φ y) 0 (shortcutDualOutwardFlux p φ (y-1))
    simp only [sub_zero,zero_sub,abs_neg] at htri
    rw [hj] at htri
    have htri2 := abs_sub_le (p n*φ n) (p y*oddValue φ y) 0
    simp only [sub_zero] at htri2
    rw [abs_sub_comm (p n*φ n) (p y*oddValue φ y)] at htri2
    simp only [oddValue,ite_eq_left hn,Nat.cast_succ] at ⊢
    linarith only [htri,htri2,hind,hflux y (by omega),hflux (y-1) (by omega)]
end CollatzConjecture.DyadicExitPotential
