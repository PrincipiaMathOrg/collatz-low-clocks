import Collatz.Community.Ledger.TriplingOneFamilyRetainedSubsets

/-! Ordinary source descents for the eleven original incidences at
    k = 780821 modulo 18874368. The CRT projection from the one-family
    descent packet is checked by the accompanying arithmetic verifier. -/

namespace CollatzConjecture.TriplingOneFamilyPhase780821
open TriplingAffineRoute TriplingTowerForkRoute TriplingOneFamilyRetainedSubsets
open private walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- Six ordinary forward steps on the smaller endpoint give IIDIII in reverse. -/
theorem ordinary_IIDIII {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (152 + 243*t) ↔ P (39 + 64*t) := by
  exact walk_label hp (afford := fun _ => false) (k := t) (by intros; contradiction)
    (digits "IIDIII") (152,243) (39,64) (by decide +kernel)

/-- One affine source for each original compatible comparison occurrence. -/
def sources : List Form :=
  [(449752935, 10871635968),
   (40626934011, 65229815808),
   (18883662075, 65229815808),
   (62370205947, 65229815808),
   (22104887547, 65229815808),
   (33326861551, 521838526464),
   (379479039, 9172942848),
   (1078845317103, 2087354105856),
   (1482572242927, 2087354105856),
   (91002839023, 2087354105856),
   (26417601119359, 75144747810816)]

/-- Every listed source has a strict ordinary descent for every cofactor. -/
theorem all_source_descents {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (u : ℕ) (f : Form) (hf : f ∈ sources) : Smaller P (value f u) := by
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact retained_word hp u (449752935, 10871635968) (341916775, 8264970432) []
      "OOOHOOOOOOOOOOOHOHOHOHOHHHHIIDIII" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (40626934011, 65229815808) (26059989535, 41841412812) []
      "OOHOOHOOOOOOOHOHOOHHOHOHHH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (18883662075, 65229815808) (12112851931, 41841412812) []
      "OOHOOHOOOOOOOHOHOOHHOHOHHH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (62370205947, 65229815808) (40007127139, 41841412812) []
      "OOHOOHOOOOOOOHOHOOHHOHOHHH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (22104887547, 65229815808) (14179094539, 41841412812) []
      "OOHOOHOOOOOOOHOHOOHHOHOHHH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (33326861551, 521838526464) (19002121171, 297538935552) []
      "OOOOHOOOOOOHOHHOOOHHHHH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (379479039, 9172942848) (341916776, 8264970432) []
      "OOOOOOOOOOHHHHHH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (1078845317103, 2087354105856) (820173217060, 1586874322944) []
      "OOOOHOOOHHHOOHOOHOHOH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (1482572242927, 2087354105856) (1127099526436, 1586874322944) []
      "OOOOHOOOHHHOOHOOHOHOH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (91002839023, 2087354105856) (69183311140, 1586874322944) []
      "OOOOHOOOHHHOOHOOHOHOH" (by simp) (by decide +kernel) (by decide +kernel)
  · exact retained_word hp u (26417601119359, 75144747810816) (15868458338390, 45137758519296) []
      "OOOOOOOHOHOHHHH" (by simp) (by decide +kernel) (by decide +kernel)

#print axioms ordinary_IIDIII
#print axioms all_source_descents
end CollatzConjecture.TriplingOneFamilyPhase780821
