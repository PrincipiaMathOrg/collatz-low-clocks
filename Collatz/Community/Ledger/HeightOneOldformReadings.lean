import Collatz.Community.Ledger.HeightOneBuyerCoefficient
import Mathlib.NumberTheory.Divisors

namespace CollatzConjecture.HeightOneBuyerCoefficient

/-- Split a positive scalar degree into its 2,3 part and the coprime remainder. -/
def parts (n : ℕ) : ℕ × ℕ :=
  if hz : n = 0 then (0, 1)
  else if n % 2 = 0 then
    let p := parts (n/2)
    (2*p.1, p.2)
  else if n % 3 = 0 then
    let p := parts (n/3)
    (3*p.1, p.2)
  else (1, n)
termination_by n
decreasing_by all_goals omega

theorem parts_spec (n : ℕ) : (parts n).1 * (parts n).2 = n ∧ Nat.Coprime 6 (parts n).2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [parts]
    split
    · subst n; decide
    split
    · rename_i even
      have splitSpec := ih (n/2) (by omega)
      change (2 * (parts (n/2)).1) * (parts (n/2)).2 = n ∧ _
      rw [Nat.mul_assoc, splitSpec.1]
      exact ⟨by omega, splitSpec.2⟩
    split
    · rename_i third
      have splitSpec := ih (n/3) (by omega)
      change (3 * (parts (n/3)).1) * (parts (n/3)).2 = n ∧ _
      rw [Nat.mul_assoc, splitSpec.1]
      exact ⟨by omega, splitSpec.2⟩
    · refine ⟨by simp, ?_⟩
      change Nat.gcd 6 n = 1
      rw [Nat.gcd_rec]
      have residues : n%6 = 1 ∨ n%6 = 5 := by omega
      rcases residues with hit | hit <;> rw [hit] <;> decide

def divisorMass (u : ℕ) := 240 * ∑ i ∈ u.divisors, i^3

private theorem divisorMass_pos {u : ℕ} (hu : 0 < u) : 0 < divisorMass u := by
  have member : 1 ∈ u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hu⟩
  have bound := Finset.single_le_sum (f := fun i : ℕ => i^3) (fun i _ => Nat.zero_le _) member
  unfold divisorMass
  omega

/-- Exact Gaussian-integer coordinates of the oldform pair after the theta
shift. The classical coefficient identity is stated in the companion proof. -/
def readAt (b r : ℕ) : ℕ × ℕ :=
  if b < r then (0, 0) else if b = r then (182, 0) else
    let p := parts (b-r)
    (divisorMass p.2, divisorMass p.2 * p.1^3)

theorem readAt_spec (b r : ℕ) : Coordinates b r (readAt b r).1 (readAt b r).2 := by
  unfold readAt
  split
  · exact Coordinates.before ‹b < r›
  split
  · subst b; exact Coordinates.vacuum r
  · have pos : 0 < b-r := by omega
    obtain ⟨product, cop⟩ := parts_spec (b-r)
    have mulpos : 0 < (parts (b-r)).1 * (parts (b-r)).2 := by rw [product]; exact pos
    have dp := Nat.pos_of_mul_pos_right mulpos
    have upos := Nat.pos_of_mul_pos_left mulpos
    have cert := Coordinates.positive r _ _ _ dp upos cop (divisorMass_pos upos)
    have restore : r + (parts (b-r)).1 * (parts (b-r)).2 = b := by omega
    rw [restore] at cert
    exact cert

def selected (b r D : ℕ) : Prop := accepts D (readAt b r).1 (readAt b r).2

theorem selected_iff (b r a e : ℕ) :
    selected b r (2^a*3^e) ↔ ∃ j, b = r + (2^a*3^e)*j :=
  membership (readAt_spec b r) a e

theorem selected_point (b r : ℕ) : readAt b r = (182, 0) ↔ b = r := by
  rw [Prod.ext_iff]
  exact singleton (readAt_spec b r)

end CollatzConjecture.HeightOneBuyerCoefficient
