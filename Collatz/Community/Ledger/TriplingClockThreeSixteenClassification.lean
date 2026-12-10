import Collatz.Community.Ledger.TriplingClockThreeSixthClassification

namespace CollatzConjecture.TriplingClockThreeSixteenClassification
open TriplingLowClockFreeProfiles
open TriplingClockThreeSixthClassification (baseBanned)

/-- The six additional clock-three progressions in Sven's EighteenProfilesTree certificate. -/
def deepThree : List (ℕ × ℕ) :=
  [(1024,576),(512,352),(512,288),(256,16),(256,176),(128,8)]

private def selected (d D : ℕ) : Prop :=
  (d=6 ∧ D=8) ∨ d=5 ∨ d=4 ∨ (d=3 ∧ D=6)
private instance (d D : ℕ) : Decidable (selected d D) := by unfold selected; infer_instance

private theorem marked_residues : ∀ i : Fin 7, ∀ j : Fin 2, ∀ r : Fin 16,
    selected i.val (i.val+2+j.val) → (3^(i.val+2+j.val)*r.val)%16=9 →
    (2^i.val*16,2^i.val*r.val)∈deepThree := by decide +kernel

/-- Six clock-three profiles remain: (0,3), both phases at depths 1 and 2, and (3,5). -/
theorem short_three {d D g u v : ℕ}
    (off : ∀ t ∈ deepThree, (2^d*u)%t.1 ≠ t.2) (profile : Profile g d D)
    (ov : Odd v) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (clock : g=3) : d≤2 ∨ (d=3 ∧ D=5) := by
  have pd : (d=0 ∧ D=3) ∨ (1≤d ∧ d≤5 ∧ (D=d+2 ∨ D=d+3)) ∨ (d=6 ∧ D=8) := by
    rcases profile with p | ⟨_,p⟩
    · omega
    · exact p
  have small : d≤6 := by rcases pd with p|p|p <;> omega
  by_contra! notShort
  have deep : selected d D := by
    unfold selected
    rcases pd with p | ⟨_,_,p|p⟩ | p <;> omega
  have residue : (3^D*(u%16))%16=9 := by
    rw [Nat.mul_mod_mod,shape,clock]
    obtain ⟨k,hk⟩ := ov
    norm_num
    omega
  let i : Fin 7 := ⟨d,by omega⟩
  let r : Fin 16 := ⟨u%16,Nat.mod_lt _ (by decide)⟩
  have mem : (2^d*16,2^d*(u%16))∈deepThree := by
    rcases phase with rfl|rfl
    · exact marked_residues i 0 r deep residue
    · exact marked_residues i 1 r deep residue
  exact off _ mem (Nat.mul_mod_mul_left _ _ _)

/-- The merged 34-class mask leaves ten clock-two profiles and six clock-three profiles. -/
theorem of_free {d D g u v : ℕ}
    (free : ∀ t ∈ baseBanned, (2^d*u)%t.1 ≠ t.2)
    (offThree : ∀ t ∈ deepThree, (2^d*u)%t.1 ≠ t.2)
    (off3520 : (2^d*u)%4608≠3520) (off2368 : (2^d*u)%4608≠2368)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ g≤3 ∧ (g=2 → d≤5) ∧ (g=3 → d≤2 ∨ (d=3 ∧ D=5)) := by
  obtain ⟨profile,clock,depth⟩ := TriplingClockThreeSixthClassification.of_free
    free off3520 off2368 ou ov hg adm phase shape
  exact ⟨profile,clock,depth,short_three offThree profile ov phase shape⟩

#print axioms short_three
#print axioms of_free
end CollatzConjecture.TriplingClockThreeSixteenClassification
