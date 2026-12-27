import Collatz.Community.Ledger.TriplingLowClockEighthClassification

namespace CollatzConjecture.TriplingClockThreeSixthClassification

open TriplingLowClockFreeProfiles

/-- The same 26 moduli and residues used in the landed clock-three interval certificate. -/
def baseBanned : List (ℕ × ℕ) :=
  [(4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(1099511627776,1099511627759),
  (1099511627776,1099511627768),(1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),
  (16,9),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,
  32),(1024,64),(1024,704),(1024,192)]

/-- A newly banned larger residue class contains every member of each earlier banned class. -/
private theorem old_classes_covered : ∀ c ∈ TriplingLowClockRank.banned,
    ∃ t ∈ baseBanned, t.1 ∣ c.1 ∧ c.2 % t.1 = t.2 := by decide +kernel

theorem previous_free {b : ℕ} (free : ∀ t ∈ baseBanned, b % t.1 ≠ t.2) :
    TriplingLowClockRank.Free b := by
  intro c hc h
  obtain ⟨t,ht,divides,same⟩ := old_classes_covered c hc
  apply free t ht
  rw [←Nat.mod_mod_of_dvd b divides,h,same]

private theorem high_residues : ∀ i : Fin 7, ∀ j : Fin 2, ∀ r : Fin 16,
    (3^(i.val+2+j.val)*r.val)%16=1 → (2^i.val*16,2^i.val*r.val)∈baseBanned :=
  by decide +kernel

/-- Every free physical parent of the clock-three base, before the two depth-six charges. -/
theorem base_of_free {d D g u v : ℕ}
    (free : ∀ t ∈ baseBanned, (2^d*u)%t.1 ≠ t.2)
    (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ g≤3 := by
  have old := previous_free free
  refine ⟨TriplingLowClockFreeProfiles.of_free old adm phase hg ov shape, ?_⟩
  obtain ⟨small,_⟩ := TriplingLowClockFreeProfiles.bounds old phase shape
  by_contra! h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤g by omega)
  have residue : (3^D*(u%16))%16=1 := by
    rw [Nat.mul_mod_mod,shape,pow_add,Nat.mul_assoc]
    simp
  let i : Fin 7 := ⟨d,by omega⟩
  let r : Fin 16 := ⟨u%16,Nat.mod_lt _ (by decide)⟩
  have mark : (2^d*16,2^d*(u%16)) ∈ baseBanned := by
    rcases phase with rfl|rfl
    · exact high_residues i 0 r residue
    · exact high_residues i 1 r residue
  exact free _ mark (Nat.mul_mod_mul_left _ _ _)

/-- Exactly the 22 possible coordinates: clock two at depths 1–5 and the twelve clock-three profiles. -/
theorem of_free {d D g u v : ℕ}
    (free : ∀ t ∈ baseBanned, (2^d*u)%t.1 ≠ t.2)
    (off3520 : (2^d*u)%4608≠3520) (off2368 : (2^d*u)%4608≠2368)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ g≤3 ∧ (g=2 → d≤5) := by
  obtain ⟨profiles,clock⟩ := base_of_free free ov hg adm phase shape
  obtain ⟨_,depth⟩ := TriplingLowClockEighthClassification.of_free (previous_free free)
    off3520 off2368 ou ov hg adm phase shape
  exact ⟨profiles,clock,depth⟩

#print axioms previous_free
#print axioms base_of_free
#print axioms of_free
end CollatzConjecture.TriplingClockThreeSixthClassification
