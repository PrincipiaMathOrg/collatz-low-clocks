import Mathlib
import Collatz.Community.Ledger.JoinedCylinderPacking

/-! JoinedCylinderWindow (lean-g, 2026-12-18).

Exact-window companion to JoinedCylinderPacking (landed
8c05744738b24aff88053b653e7eff17) and JoinedCylinderPackingSharp
(landed 18b14cfb23474a6c8041a3685658e436). Consumer: the
joined-cylinder ceiling embedding stage still open on
lean-0105644e2c0d, which needs not only an upper packing count but
that every length-2^f window contains exactly one point of a given
f-cylinder, plus exact block counts.

Established here, sorry-free:
* every interval [A, A+m) contains exactly one x with x % m = r
  (r < m);
* a complete block range (t*m) contains exactly t such x;
* an interval [A, A+L) contains at least L/m such x;
* hence, for a <= A, [A, A+2^f) contains exactly one x with
  2^f | 3^k * (x-a);
* cylinders whose bases have distinct residues mod 2^f share no point.

Not established here: the embedding/phase-floor instantiation at
actual joined cylinders, the theta lower bound, and k >= 2 at actual
cylinders. Those remain open on lean-0105644e2c0d. -/

namespace CollatzConjecture.JoinedCylinderWindow

open CollatzConjecture.JoinedCylinderPacking

/-- Every length-m interval contains exactly one point of each residue. -/
theorem exists_unique_residue_interval {m A r : ℕ} (hm : 0 < m)
    (hr : r < m) : ∃! x, A ≤ x ∧ x < A + m ∧ x % m = r := by
  have hs : A % m < m := Nat.mod_lt A hm
  have hA : m * (A / m) + A % m = A := Nat.div_add_mod A m
  -- the representative, by cases on the position of A % m
  obtain ⟨x, hxA, hxlt, hxmod⟩ :
      ∃ x, A ≤ x ∧ x < A + m ∧ x % m = r := by
    by_cases hle : A % m ≤ r
    · refine ⟨A + (r - A % m), by omega, by omega, ?_⟩
      have hx : A + (r - A % m) = r + m * (A / m) := by omega
      rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · refine ⟨A + (m - (A % m - r)), by omega, by omega, ?_⟩
      have hexp : m * (A / m + 1) = m * (A / m) + m := by ring
      have hx : A + (m - (A % m - r)) = r + m * (A / m + 1) := by omega
      rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  refine ⟨x, ⟨hxA, hxlt, hxmod⟩, ?_⟩
  intro y hy
  obtain ⟨hyA, hylt, hymod⟩ := hy
  rcases le_total x y with hle | hle
  · have hdvd : m ∣ y - x :=
      (Nat.modEq_iff_dvd' hle).mp (hxmod.trans hymod.symm)
    have hlt : y - x < m := by omega
    have : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd : m ∣ x - y :=
      (Nat.modEq_iff_dvd' hle).mp (hymod.trans hxmod.symm)
    have hlt : x - y < m := by omega
    have : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

/-- A complete block of t periods contains exactly t points of a residue. -/
theorem card_filter_range_mul {m t r : ℕ} (hm : 0 < m) (hr : r < m) :
    ((Finset.range (t * m)).filter (fun x => x % m = r)).card = t := by
  have himage : (Finset.range t).image (fun q => r + m * q)
      = (Finset.range (t * m)).filter (fun x => x % m = r) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      constructor
      · have h1 : m * (q + 1) ≤ m * t := by
          apply Nat.mul_le_mul_left
          omega
        have hexp : m * (q + 1) = m * q + m := by ring
        have hcomm : m * t = t * m := by ring
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rintro ⟨hbound, hmod⟩
      refine ⟨x / m, ?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        have h1 : m * t ≤ m * (x / m) := Nat.mul_le_mul_left m hcon
        have h2 : m * (x / m) + x % m = x := Nat.div_add_mod x m
        have hcomm : m * t = t * m := by ring
        omega
      · have h2 : m * (x / m) + x % m = x := Nat.div_add_mod x m
        omega
  rw [← himage, Finset.card_image_of_injOn, Finset.card_range]
  intro q1 _ q2 _ h
  simp only at h
  have h' : m * q1 = m * q2 := by omega
  exact Nat.mul_left_cancel hm h'

/-- An interval of length L contains at least L/m points of a residue. -/
theorem card_filter_Ico_residue_ge {m A L r : ℕ} (hm : 0 < m)
    (hr : r < m) :
    L / m ≤ ((Finset.Ico A (A + L)).filter (fun x => x % m = r)).card := by
  obtain ⟨x0, ⟨hx0A, hx0lt, hx0mod⟩, _⟩ :=
    exists_unique_residue_interval (A := A) hm hr
  have hle : (Finset.range (L / m)).card
      ≤ ((Finset.Ico A (A + L)).filter (fun x => x % m = r)).card := by
    apply Finset.card_le_card_of_injOn (fun q => x0 + m * q)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_range] at hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have h1 : m * (q + 1) ≤ m * (L / m) := by
          apply Nat.mul_le_mul_left
          omega
        have h2 : m * (L / m) ≤ L := Nat.mul_div_le L m
        have hexp : m * (q + 1) = m * q + m := by ring
        omega
      · rw [Nat.add_mul_mod_self_left, hx0mod]
    · intro q1 _ q2 _ h
      simp only at h
      have h' : m * q1 = m * q2 := by omega
      exact Nat.mul_left_cancel hm h'
  simpa using hle

/-- Exactly one point of an f-cylinder in every length-2^f window
starting at or after the base. -/
theorem exists_unique_cylinder_window {f k a A : ℕ} (haA : a ≤ A) :
    ∃! x, A ≤ x ∧ x < A + 2 ^ f ∧ 2 ^ f ∣ 3 ^ k * (x - a) := by
  have hm : 0 < 2 ^ f := by positivity
  obtain ⟨x, ⟨hxA, hxlt, hxmod⟩, huniq⟩ :=
    exists_unique_residue_interval (m := 2 ^ f) (A := A) (r := a % 2 ^ f)
      hm (Nat.mod_lt a hm)
  have hdvd : 2 ^ f ∣ 3 ^ k * (x - a) := by
    have h1 : 2 ^ f ∣ x - a :=
      (Nat.modEq_iff_dvd' (by omega : a ≤ x)).mp hxmod.symm
    exact Dvd.dvd.mul_left h1 _
  refine ⟨x, ⟨hxA, hxlt, hdvd⟩, ?_⟩
  intro y hy
  obtain ⟨hyA, hylt, hydvd⟩ := hy
  exact huniq y ⟨hyA, hylt,
    mod_eq_of_cylinder (by omega : a ≤ y) hydvd⟩

/-- Cylinders with distinct base residues mod 2^f are disjoint. -/
theorem cylinders_disjoint_of_residue_ne {f k1 k2 a b x : ℕ}
    (ha : a ≤ x) (hb : b ≤ x)
    (h1 : 2 ^ f ∣ 3 ^ k1 * (x - a)) (h2 : 2 ^ f ∣ 3 ^ k2 * (x - b))
    (hne : a % 2 ^ f ≠ b % 2 ^ f) : False :=
  hne ((mod_eq_of_cylinder ha h1).symm.trans (mod_eq_of_cylinder hb h2))

end CollatzConjecture.JoinedCylinderWindow
