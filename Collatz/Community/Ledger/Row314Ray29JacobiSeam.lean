import Collatz.Community.Ledger.Row314JacobiPriceWindow
import Collatz.Community.Ledger.Row314Ray29SeamComplete

namespace CollatzConjecture.Row314Ray29JacobiSeam

open CollatzSequentialRay (ray29)
open Row314Ray29SeamReduction (unit)
open Row314Ray29Seam (buyerIndex donorIndex)
open Row314Ray29SeamComplete (Hit)
open Row314JacobiThetaCoefficient (productCoeff mark)

/-- On the clock-64 sheet the donor index is 555393930048 + 2^40*j.
    Natural subtraction also defines the budget before its first donor. -/
def cap (m : ℕ) : ℕ := (m-555393930049)/2^40

/-- Displacement from the common clock-64 head at sheet parameter zero. -/
def displacement (m : ℕ) : ℤ := (unit m : ℤ)-13430750279606281323079

/-- A single coefficient of the exponent-47 Eisenstein pencil times the E8 theta
    series. The two clock-64 target values are equal, so the second charge is zero. -/
noncomputable def coefficient (m : ℕ) : ℝ :=
  (productCoeff (Row314JacobiEisensteinPencil.series 47)
    ((3:ℤ)^47*(cap m : ℤ)*displacement m) (mark (displacement m) 0)).re

private theorem cap_iff {m j a b : ℕ} (start : a < m) (positive : 0 < b) :
    j ≤ (m-(a+1))/b ↔ a+b*j < m := by
  rw [Nat.le_div_iff_mul_le positive, Nat.mul_comm j b]
  omega

private theorem above_base {m j : ℕ}
    (h : unit m=13430750279606281323079+3^47*j) : 555393930048 < m := by
  by_contra! small
  have bound := Nat.add_le_add_left (Nat.mul_le_mul_left 21743271936 small) 36609460927
  have strict : 36609460927+21743271936*555393930048 < 13430750279606281323079 := by decide
  change 36609460927+21743271936*m=_ at h
  exact (not_lt_of_ge (Nat.le_add_right 13430750279606281323079 (3^47*j)))
    (h ▸ bound.trans_lt strict)

private theorem index_nonnegative {m b d n : ℤ} (hm : 0 ≤ m) (hb : b < d)
    (hd : 0 ≤ d) (eqn : m=b+d*n) : 0 ≤ n := by
  by_contra! hn
  have le := mul_le_mul_of_nonneg_left (show n ≤ -1 by omega) hd
  rw [mul_neg_one] at le
  omega

/-- The real coefficient sees precisely the natural sheet parameters that fit
    the strict earlier-index bound. The assertion includes the empty budget. -/
theorem window (m : ℕ) :
    0 < coefficient m ↔ ∃ j : ℕ, 555393930048+2^40*j < m ∧
      unit m=13430750279606281323079+3^47*j := by
  have detection := Row314JacobiThetaCoefficient.detects 47 (cap m : ℤ) ((3:ℤ)^47)
    13430750279606281323079 13430750279606281323079 (unit m) (unit m) (by positivity)
  dsimp only at detection
  simp only [sub_self, mul_zero, and_self] at detection
  change 0 < coefficient m ↔ _ at detection
  rw [detection]
  constructor
  · rintro ⟨k,hk,hle,he⟩
    lift k to ℕ using hk
    have hcap : k ≤ cap m := by exact_mod_cast hle
    have hhead : unit m=13430750279606281323079+3^47*k := by exact_mod_cast he
    exact ⟨k,(cap_iff (above_base hhead) (by decide : 0 < 2^40)).mp hcap,hhead⟩
  · rintro ⟨j,hlt,he⟩
    have hcap : j ≤ cap m := (cap_iff (above_base he) (by decide : 0 < 2^40)).mpr hlt
    exact ⟨(j:ℤ), by positivity, by exact_mod_cast hcap, by exact_mod_cast he⟩

/-- Solve the head equation in the natural sheet parameter. After dividing by
    81 the slope is 2^28; its inverse modulo 3^43 is 18018013714695882967. -/
private theorem sheet (m : ℕ) :
    (∃ j : ℕ, 555393930048+2^40*j < m ∧
      unit m=13430750279606281323079+3^47*j) ↔ ∃ n : ℕ, m=buyerIndex n := by
  constructor
  · rintro ⟨j,_,he⟩
    change 36609460927+21743271936*m=13430750279606281323079+26588814358957503287787*j at he
    have raw : (36609460927:ℤ)+21743271936*(m:ℤ) =
        13430750279606281323079+26588814358957503287787*(j:ℤ) := by exact_mod_cast he
    have eqn : (268435456:ℤ)*(m-228101993079521905336) =
        328256967394537077627*(j-186532712) := by
      apply mul_left_cancel₀ (a := (81:ℤ)) (by decide)
      linear_combination raw
    let n : ℤ := 18018013714695882967*(j-186532712)-14734413*(m-228101993079521905336)
    have index : (m:ℤ) = 228101993079521905336+328256967394537077627*n := by
      dsimp [n]
      linear_combination 18018013714695882967 * eqn
    have hn := index_nonnegative (Int.natCast_nonneg m) (by decide) (by decide) index
    refine ⟨n.toNat,?_⟩
    change m=228101993079521905336+328256967394537077627*n.toNat
    have restored : (m:ℤ)=228101993079521905336+328256967394537077627*(n.toNat:ℤ) := by
      rwa [Int.toNat_of_nonneg hn]
    exact_mod_cast restored
  · rintro ⟨n,rfl⟩
    refine ⟨186532712+268435456*n,?_,?_⟩
    · change 555393930048+1099511627776*(186532712+268435456*n) <
        228101993079521905336+328256967394537077627*n
      rw [show 555393930048+1099511627776*(186532712+268435456*n) =
        205094886359985738560+295147905179352825856*n by ring]
      exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right n (by decide))
    · change 36609460927+21743271936*(228101993079521905336+328256967394537077627*n) =
        13430750279606281323079+26588814358957503287787*(186532712+268435456*n)
      ring

/-- Positivity of the literal marked Jacobi coefficient is equivalent to the
    original two-arm hit at some clock with at most 22 lower section odds. -/
theorem detects (m : ℕ) : 0 < coefficient m ↔ ∃ s t : ℕ, Hit s m t :=
  ((window m).trans (sheet m)).trans (Row314Ray29SeamComplete.exists_iff m).symm

/-- The detected donor hits at the physical clock 64 and is strictly cheaper
    in the original price than the buyer. -/
theorem priced (m : ℕ) : 0 < coefficient m ↔
    ∃ s : ℕ, Hit s m 64 ∧ Row314CriticalOriginal.old (ray29 s) <
      Row314CriticalOriginal.old (ray29 m) := by
  constructor
  · intro pos
    obtain ⟨n,rfl⟩ := (sheet m).mp ((window m).mp pos)
    exact ⟨donorIndex n,(Row314Ray29SeamComplete.classification _ _ _).mpr
      ⟨rfl,n,rfl,rfl⟩,Row314Ray29Seam.cheaper n⟩
  · rintro ⟨s,hit,_⟩
    exact (detects m).mpr ⟨s,64,hit⟩

/-- Only indices with a nonpositive Fourier coefficient remain in the
    original all-input criterion. -/
theorem goals_iff_outside : Row314RayFirstFailureCriteria.Goals ↔
    ∀ m, coefficient m ≤ 0 → ReachesOne (ray29 m) := by
  rw [Row314RayFirstFailureCriteria.ray29]
  change (∀ m, ReachesOne (ray29 m)) ↔ _
  constructor
  · exact fun all m _ => all m
  · intro outside m
    induction m using Nat.strongRecOn with
    | ind m prior =>
      by_cases pos : 0 < coefficient m
      · obtain ⟨n,rfl⟩ := (sheet m).mp ((window m).mp pos)
        exact Row314Ray29Seam.exclude_first n prior
      · exact outside m (le_of_not_gt pos)

end CollatzConjecture.Row314Ray29JacobiSeam
