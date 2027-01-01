import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.Ray40ShortReturnCandidateCore
open Function

structure Candidate (u : ℕ) where
  helper : ℕ
  lowerClock : ℕ
  upperClock : ℕ
  helperClock : ℕ
  helper_pos : 0 < helper
  phase : helper%288=244
  guard : ¬256 ∣ 56+72*(helper/288)
  size : helper≤2+2048*u
  stopped : (243*u)%2048≠1
  lower : shortcutStep^[lowerClock] (1+243*u)=helper
  upper : shortcutStep^[upperClock] (2+729*u)=shortcutStep^[helperClock] (9*helper-1)

private theorem first_upper (z : ℕ) :
    shortcutStep^[4] (731+23328*z)=shortcutStep^[4] (2195+69984*z) := by
  rw [show 731+23328*z=731+2^4*(1458*z) by ring,
    show 2195+69984*z=2195+2^4*(4374*z) by ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[4] 731=1235 by decide +kernel,
    show shortcutStep^[4] 2195=1235 by decide +kernel,
    show shortcutSlope 4 731=27 by decide +kernel,
    show shortcutSlope 4 2195=9 by decide +kernel]
  ring

private theorem divisibility_iff (i : ℕ) : (256 ∣ 56+72*i) ↔ i%32=17 := by
  constructor
  · rintro ⟨k,heq⟩
    omega
  · intro h
    refine ⟨5+9*(i/32),?_⟩
    omega

/-- The exact low-row guard on the n-671 progression, including odd row indices. -/
theorem first_guard (z : ℕ) :
    (¬256 ∣ 56+72*((244+7776*z)/288)) ↔ z%32≠3 := by
  rw [show (244+7776*z)/288=27*z by omega,divisibility_iff]
  omega

/-- The second progression has row index 27+81*z and an exact distinct exclusion. -/
theorem second_guard (z : ℕ) :
    (¬256 ∣ 56+72*((8020+23328*z)/288)) ↔ z%32≠22 := by
  rw [show (8020+23328*z)/288=27+81*z by omega,divisibility_iff]
  omega

theorem first_candidate (z : ℕ) (off : z%32≠3) : Nonempty (Candidate (1+32*z)) := by
  refine ⟨⟨244+7776*z,0,4,4,by omega,by omega,(first_guard z).2 off,
    by omega,by omega,?_,?_⟩⟩
  · rw [iterate_zero_apply]
    ring
  · rw [show 2+729*(1+32*z)=731+23328*z by ring,
      show 9*(244+7776*z)-1=2195+69984*z by omega]
    exact first_upper z

private theorem second_lower (z : ℕ) :
    shortcutStep^[2] (10693+31104*z)=8020+23328*z := by
  rw [show 10693+31104*z=10693+2^2*(7776*z) by ring,shortcutIterate_add_pow,
    show shortcutStep^[2] 10693=8020 by decide +kernel,
    show shortcutSlope 2 10693=3 by decide +kernel]
  ring

private theorem second_upper (z : ℕ) :
    shortcutStep^[6] (32078+93312*z)=shortcutStep^[4] (72179+209952*z) := by
  rw [show 32078+93312*z=32078+2^6*(1458*z) by ring,
    show 72179+209952*z=72179+2^4*(13122*z) by ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[6] 32078=40601 by decide +kernel,
    show shortcutStep^[4] 72179=40601 by decide +kernel,
    show shortcutSlope 6 32078=81 by decide +kernel,
    show shortcutSlope 4 72179=9 by decide +kernel]
  ring

theorem second_candidate (z : ℕ) (off : z%32≠22) : Nonempty (Candidate (44+128*z)) := by
  refine ⟨⟨8020+23328*z,2,6,4,by omega,by omega,(second_guard z).2 off,
    by omega,by omega,?_,?_⟩⟩
  · rw [show 1+243*(44+128*z)=10693+31104*z by ring]
    exact second_lower z
  · rw [show 2+729*(44+128*z)=32078+93312*z by ring,
      show 9*(8020+23328*z)-1=72179+209952*z by omega]
    exact second_upper z

/-- The usual first G gate is disjoint from the initial eleven-step class. -/
theorem no_initial_G {q : ℕ} (gate : q%2048=1) : (1+q)%64≠6 := by omega

theorem post_return_G (u : ℕ) : (1+243*u)%64=6 ↔ u%64=39 := by omega

/-- The two single-G open-row targets, expressed in the u parameter after H. -/
theorem post_return_single_G_open (u : ℕ) :
    (243*u)%4096=581 ∨ (243*u)%4096=1733 ↔ u%4096=3559 ∨ u%4096=1895 := by
  omega

#print axioms first_guard
#print axioms second_guard
#print axioms first_candidate
#print axioms second_candidate
#print axioms no_initial_G
#print axioms post_return_G
#print axioms post_return_single_G_open
end CollatzConjecture.Ray40ShortReturnCandidateCore
