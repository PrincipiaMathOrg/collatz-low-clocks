import Mathlib

/-!
An integral version of the polynomial obstruction in n-11fbb8cc51.
At X = a/b, hom a b k f is b^k times the degree-k evaluation
of the coefficients f (low degree first). The sparse itinerary application
uses a = 2^L, b = 3^A. The grid and construction of a multiplier
are separate from the exclusion proved here.
-/

namespace CollatzConjecture.BoundaryGrid

def hom (a b : Nat) : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k+1, f => f 0 * (↑(b^(k+1)) : Int) + (a : Int) * hom a b k (fun i => f (i+1))

def Bounded (k H : Nat) (f : Nat → Int) : Prop := ∀ i, i ≤ k → (f i).natAbs ≤ H

theorem hom_upper {a b H : Nat} (hab : 2 * a ≤ b) (k : Nat)
    (f : Nat → Int) (hf : Bounded k H f) :
    (hom a b k f).natAbs ≤ 2 * H * b^k := by
  induction k generalizing f with
  | zero => simpa [hom] using Nat.le_trans (hf 0 (by decide)) (show H ≤ 2*H by omega)
  | succ k ih =>
    have ht := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    rw [hom]
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (hf 0 (by omega)))
      (Nat.mul_le_mul_left _ ht))
    have e := Nat.mul_le_mul_right (H*b^k) hab
    rw [Nat.pow_succ]
    grind

theorem hom_lower {a b H : Nat} (hab : 2 * a ≤ b) (hH : 4 * H * a ≤ b)
    (k : Nat) (f : Nat → Int) (hf : Bounded k H f)
    (hn : ∃ i, i ≤ k ∧ f i ≠ 0) :
    a^k ≤ 2 * (hom a b k f).natAbs := by
  induction k generalizing f with
  | zero =>
    obtain ⟨i, hi, h⟩ := hn
    have : i = 0 := by omega
    subst i
    simp only [hom, Nat.pow_zero]
    omega
  | succ k ih =>
    let g := fun i => f (i+1)
    have hg : Bounded k H g := fun i hi => hf (i+1) (by omega)
    change a^(k+1) ≤ 2 * (f 0 * (↑(b^(k+1)) : Int) + (a : Int) * hom a b k g).natAbs
    by_cases hz : f 0 = 0
    · obtain ⟨i, hi, h⟩ := hn
      cases i with
      | zero => contradiction
      | succ i =>
        have h1 := Nat.mul_le_mul_left a (ih g hg ⟨i, by omega, h⟩)
        rw [hz, Int.zero_mul, Int.zero_add, Int.natAbs_mul, Int.natAbs_natCast, Nat.pow_succ]
        grind
    · have ht := hom_upper hab k g hg
      have small : 2 * ((a : Int) * hom a b k g).natAbs ≤ b^(k+1) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left a ht))
        rw [Nat.pow_succ]
        have e := Nat.mul_le_mul_right (b^k) hH
        grind
      have big : b^(k+1) ≤ (f 0 * (↑(b^(k+1)) : Int)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        simpa using Nat.mul_le_mul_right (b^(k+1)) (show 1 ≤ (f 0).natAbs by omega)
      have e := Nat.pow_le_pow_left (show a ≤ b by omega) (k+1)
      omega

private theorem integral_gap {a b : Nat} (hc : a.Coprime b)
    {s r c t : Int} (hd : (a : Int) ∣ s)
    (eq : r * s = c * (b : Int) + (a : Int) * t)
    (hsize : c.natAbs < a) : r * s = (a : Int) * t := by
  have hdiv : (a : Int) ∣ c * (b : Int) := by
    obtain ⟨w, hw⟩ := hd
    exact ⟨r*w-t, by grind⟩
  have hn := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hn
  have hz : c = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.natAbs_dvd_natAbs.mp (show (a : Int).natAbs ∣ c.natAbs by
      rw [Int.natAbs_natCast]
      exact hc.dvd_of_dvd_mul_right hn)) (by simpa)
  rw [eq, hz, Int.zero_mul, Int.zero_add]

/-- A bounded multiplier cannot have the asserted central coefficient gap
at a coprime grid point. The product identity is in homogeneous coordinates:
r F = p + X^d t at X = a/b, with r,p,t of degree at most k and F of degree
at most d. Its only required input from F is its integer evaluation f. -/
theorem impossible {a b d k H G : Nat} (hc : a.Coprime b)
    (hab : 2 * a ≤ b) (hH : 4 * H * a ≤ b)
    (u f : Int) (r p t : Nat → Int)
    (hr : Bounded k H r) (hp : Bounded k G p) (ht : Bounded k G t)
    (hn : ∃ i, i ≤ k ∧ r i ≠ 0)
    (hd : (↑(a^d) : Int) ∣ u * (↑(b^d) : Int) + f)
    (he : b^d ≤ 2 * (u * (↑(b^d) : Int) + f).natAbs)
    (hgap : hom a b k r * f =
      hom a b k p * (↑(b^d) : Int) + (↑(a^d) : Int) * hom a b k t)
    (hbudget : u.natAbs * (2*H*b^k) + 2*G*b^k < a^d)
    (htail : 8*G*a^d*b^k < a^k*b^d) : False := by
  have hr' := hom_upper hab k r hr
  have hp' := hom_upper hab k p hp
  have ht' := hom_upper hab k t ht
  have hl := hom_lower hab hH k r hr hn
  have hsmall : (u * hom a b k r + hom a b k p).natAbs < a^d := by
    apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ hr') hp') hbudget
  have eq : hom a b k r * (u * (↑(b^d) : Int) + f) =
      (u * hom a b k r + hom a b k p) * (↑(b^d) : Int) +
      (↑(a^d) : Int) * hom a b k t := by grind
  have hn' := congrArg Int.natAbs (integral_gap (hc.pow d d) hd eq hsmall)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at hn'
  have hu := Nat.mul_le_mul hl he
  have hv := Nat.mul_le_mul_left (a^d) ht'
  have hw : a^k*b^d ≤ 8*G*a^d*b^k := by
    apply Nat.le_trans hu
    apply Nat.le_trans _ (show 4 * (a^d * (2*G*b^k)) ≤ 8*G*a^d*b^k by
      grind)
    apply Nat.le_trans _ (Nat.mul_le_mul_left 4 hv)
    rw [← hn']
    grind
  exact Nat.not_lt_of_ge hw htail

#print axioms hom_lower
#print axioms impossible

end CollatzConjecture.BoundaryGrid
