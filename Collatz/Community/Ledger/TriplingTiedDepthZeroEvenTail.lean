import Collatz.Community.Ledger.TriplingTiedDepthZeroOddTail

/-! Every exact even width at least 24 of the depth-zero tied family.
Two final halvings put the upper endpoint below the lower paid endpoint.
The comparison is uniform in the odd cofactor and preserves the original rank.
Together with the imported odd-tail theorem, every exact width at least 26 is paid. -/

namespace CollatzConjecture.TriplingTiedDepthZeroEvenTail

open Function TriplingTiedDepthZeroOddTail

/-- At exact even width, two final halvings on the upper arm give a donor below K. -/
theorem even_width_orbits (j t : ℕ) (hj : 2 ≤ j) (ht : Odd t) :
    let U := 3 + 16 * 4 ^ j * t
    let K := 1 + 2 * 3 ^ (j+1) * t
    shortcutStep^[2*j+3] U = K ∧ shortcutStep^[2*j+3] (9*U-1) = 3*K-1 ∧
      4 ∣ 3*K-1 ∧ shortcutStep^[2] (3*K-1) = (3*K-1)/4 ∧
      0 < (3*K-1)/4 ∧ (3*K-1)/4 < K := by
  dsimp only
  obtain ⟨lower,upper,_⟩ := orbits j (2*t) hj
  have parent : 3+8*4^j*(2*t) = 3+16*4^j*t := by ring
  have base : 1+3^(j+1)*(2*t) = 1+2*3^(j+1)*t := by ring
  rw [parent,base] at lower upper
  refine ⟨lower,upper,?_⟩
  have oddProduct : Odd (3^(j+1)*t) := ((by decide : Odd (3 : ℕ)).pow).mul ht
  obtain ⟨a,ha⟩ := oddProduct
  have K : 1+2*3^(j+1)*t = 4*a+3 := by rw [mul_assoc, ha]; omega
  rw [K]
  have upperEnd : 3*(4*a+3)-1 = 0+2^2*(3*a+2) := by omega
  rw [upperEnd, shortcutIterate_add_pow, show shortcutStep^[2] 0 = 0 by decide,
    show shortcutSlope 2 0 = 1 by decide]
  exact ⟨⟨3*a+2, by omega⟩, by omega, by omega, by omega⟩

/-- Both donors from the even-width replay lie in the original factor-38 interval. -/
theorem even_width_price (j t : ℕ) (hj : 10 ≤ j) (ht : 1 ≤ t) :
    38 * (1 + 2*3^(j+1)*t) < 3 + 16*4^j*t := by
  have margin : 228*3^j + 36 ≤ 16*4^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => simp only [pow_succ]; omega
  have scaled := Nat.mul_le_mul_right t margin
  rw [Nat.add_mul] at scaled
  rw [pow_succ]
  have left : 38*(1+2*(3^j*3)*t) = 38+228*3^j*t := by ring
  omega

private theorem labelsAtEndpoint {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h x y : ℕ} (hit : shortcutStep^[h] x = y) :
    P x ↔ P y := by
  subst y
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp x).trans ih

/-- Comparison at the initial parent for the full even-width tail. -/
theorem agreement_even_tail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j t : ℕ) (hj : 10 ≤ j) (ht : Odd t)
    (below : TriplingAgreementBelowWith W P (3 + 16*4^j*t)) :
    P (3+16*4^j*t) ↔ P (9*(3+16*4^j*t)-1) := by
  let U := 3+16*4^j*t
  let K := 1+2*3^(j+1)*t
  obtain ⟨lo,hi,_,quarter,positive,smaller⟩ := even_width_orbits j t (by omega) ht
  have fee : 38*K < U := even_width_price j t hj (by obtain ⟨o,ho⟩ := ht; omega)
  have rank := fee.trans_le ((extendedTriplingWeight_ge U).trans (hw.1 U))
  have paid := TriplingInitialInterval38.initial_interval hp hw below (show 0<K by dsimp [K]; omega) rank
  have upperPaid := TriplingInitialInterval38.initial_interval hp hw below positive
    ((Nat.mul_le_mul_left 38 smaller.le).trans_lt rank)
  exact (labelsAtEndpoint hp lo).trans (paid.trans (upperPaid.symm.trans
    ((labelsAtEndpoint hp quarter).symm.trans (labelsAtEndpoint hp hi).symm)))

theorem agreement_of_even_width {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (s t : ℕ) (hs : Even s) (large : 24 ≤ s) (ht : Odd t)
    (below : TriplingAgreementBelowWith W P (3+2^s*t)) :
    P (3+2^s*t) ↔ P (9*(3+2^s*t)-1) := by
  obtain ⟨r,hr⟩ := hs
  have shape : s = 2*(r-2)+4 := by omega
  have power : (2 : ℕ)^s = 16*4^(r-2) := by
    rw [shape,pow_add,pow_mul]
    norm_num
    ring
  rw [power] at below ⊢
  exact agreement_even_tail hp hw (r-2) t (by omega) ht below

/-- The two parity tails give one bound for every actual width at least 26. -/
theorem agreement_of_large_width {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (s t : ℕ) (large : 26 ≤ s) (ht : Odd t)
    (below : TriplingAgreementBelowWith W P (3+2^s*t)) :
    P (3+2^s*t) ↔ P (9*(3+2^s*t)-1) := by
  rcases Nat.even_or_odd s with hs | hs
  · exact agreement_of_even_width hp hw s t hs (by omega) ht below
  · exact TriplingTiedDepthZeroOddTail.agreement_of_odd_width hp hw s t hs
      (by obtain ⟨r,hr⟩ := hs; omega) (by obtain ⟨r,hr⟩ := ht; omega) below

#print axioms agreement_of_large_width
#print axioms even_width_orbits
#print axioms even_width_price
#print axioms agreement_even_tail
#print axioms agreement_of_even_width

end CollatzConjecture.TriplingTiedDepthZeroEvenTail
