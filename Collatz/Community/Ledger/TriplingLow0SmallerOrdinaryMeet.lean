import Collatz.Ledger.MixedResiduesMore

/-! # An ordinary return on the retained Low0 domain

For t = 256w−1, the upper arm 81t−5 meets the smaller positive q = 32w−1.
Three ordinary steps on the lower arm take t to 27q+26. Both clocks
extend along the same cofactor at every additional dyadic depth.

The coordinating root supplied the return, and the constructive and
independent reviewers checked its ordinary words and the retained domain.
-/

namespace CollatzConjecture.TriplingLow0SmallerOrdinaryMeet

/-- Each factor of two licenses the next odd step before the subtraction of one. -/
private theorem odd_run (a v : ℕ) (hv : 0 < v) :
    shortcutStep^[a] (2^a*v-1) = 3^a*v-1 := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    have pos : 0 < 2^a*v := Nat.mul_pos (pow_pos (by decide) _) hv
    have first : shortcutStep (2*(2^a*v)-1) = 3*(2^a*v)-1 := by
      rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    rw [Function.iterate_succ_apply,
        show 2^(a+1)*v=2*(2^a*v) by rw [pow_succ]; ring,
        first, show 3*(2^a*v)=2^a*(3*v) by ring,
        ih (3*v) (by omega), show 3^a*(3*v)=3^(a+1)*v by rw [pow_succ]; ring]

/-- The upper word is one halving, one odd step, and six halvings. -/
private theorem upper_eight (w : ℕ) (hw : 0 < w) :
    shortcutStep^[8] (81*(256*w-1)-5) = 243*w-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have lift := shortcutIterate_add_pow 8 20650 (81*k)
  rw [show shortcutStep^[8] 20650 = 242 by decide +kernel,
      show shortcutSlope 8 20650 = 3 by decide +kernel] at lift
  rw [show 81*(256*(k+1)-1)-5 = 20650+2^8*(81*k) by omega, lift]
  omega

/-- The positive smaller representative and both ordinary comparisons, for every cofactor. -/
theorem smaller_ordinary_meet (w : ℕ) (hw : 0 < w) :
    let q := 32 * w - 1
    let t := 256 * w - 1
    shortcutStep^[3] t = 27 * q + 26 ∧
      shortcutStep^[8] (81 * t - 5) = shortcutStep^[5] q ∧
      0 < q ∧ q < t := by
  dsimp only
  refine ⟨?_, (upper_eight w hw).trans (odd_run 5 w hw).symm, by omega, by omega⟩
  rw [show 256*w-1 = 2^3*(32*w)-1 by omega, odd_run 3 (32*w) (by omega)]
  omega

/-- The inverse coordinate t = 8q+7 identifies the complete retained domain. -/
theorem retained_domain_iff (t : ℕ) :
    (t % 27 = 1 ∧ 256 ∣ t + 1) ↔
      ∃ q : ℕ, t = 8 * q + 7 ∧ 0 < q ∧ q % 32 = 31 ∧ q % 27 = 6 := by
  constructor
  · rintro ⟨phase, w, hw⟩
    let q := 32*w-1
    have shape : t = 8*q+7 := by dsimp [q]; omega
    refine ⟨q, shape, by dsimp [q]; omega, by dsimp [q]; omega, ?_⟩
    calc
      q%27 = (27*(5*q+5)+q)%27 := by simp
      _ = (17*t+16)%27 := by
        rw [shape]
        congr 1
        ring
      _ = 6 := by rw [Nat.add_mod, Nat.mul_mod 17 t, phase]
  · rintro ⟨q,rfl,_,binary,ternary⟩
    refine ⟨?_,q/32+1,?_⟩
    · rw [Nat.add_mod, Nat.mul_mod 8 q, ternary]
    · have shape : q=32*(q/32)+31 := by omega
      omega

/-- At every dyadic depth, both original arms reach explicit negative towers at the same cofactor. -/
theorem tensor_ladder (d v : ℕ) (hv : 0 < v) :
    let t := 2^(8+d)*v-1
    shortcutStep^[8+d] t = 3^(8+d)*v-1 ∧
      shortcutStep^[8+d] (81*t-5) = 3^(5+d)*v-1 := by
  dsimp only
  refine ⟨odd_run (8+d) v hv, ?_⟩
  have compose (x : ℕ) : shortcutStep^[8+d] x = shortcutStep^[d] (shortcutStep^[8] x) := by
    rw [Nat.add_comm 8 d, Function.iterate_add_apply]
  rw [compose, show 2^(8+d)*v=256*(2^d*v) by rw [pow_add]; ring,
      upper_eight (2^d*v) (Nat.mul_pos (pow_pos (by decide) _) hv),
      show 243*(2^d*v)=2^d*(243*v) by ring, odd_run d (243*v) (by omega),
      show 3^d*(243*v)=3^(5+d)*v by rw [pow_add]; ring]

#print axioms smaller_ordinary_meet
#print axioms retained_domain_iff
#print axioms tensor_ladder

end CollatzConjecture.TriplingLow0SmallerOrdinaryMeet
