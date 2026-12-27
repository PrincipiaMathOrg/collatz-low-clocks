import Mathlib
import Collatz.Community.Ledger.JoinedCylinderConcrete

/-! JoinedCylinderPacking (lean-g, 2026-12-18).

Packing/cardinality companion to JoinedCylinderConcrete (landed
77b9d7a1100e4585b9bf5179380c903f, lean-0105644e2c0d concrete stage).
Consumer: the joined-cylinder ceiling embedding stage still open on
lean-0105644e2c0d, which needs a count of distinct cylinder points in a
bounded window, not only pairwise separation.

Established here, sorry-free:
* points of one f-cylinder (2^f | 3^k * (x - a), a <= x) all share the
  residue a % 2^f;
* a finite set of naturals sharing one residue mod m, all below N,
  has card <= (N - 1) / m + 1 (quotient map is injective);
* hence a finite set of points of one f-cylinder below N has
  card <= (N - 1) / 2^f + 1, and in an interval [A, A + N) likewise
  card <= (N - 1) / 2^f + 1 for N >= 1.

Not established here: the embedding/phase-floor instantiation at actual
joined cylinders, the theta lower bound, and k >= 2 at actual cylinders.
Those remain open on lean-0105644e2c0d. -/

namespace CollatzConjecture.JoinedCylinderPacking

open CollatzConjecture.JoinedCylinderConcrete

/-- A point of one f-cylinder shares the base residue mod 2^f. -/
theorem mod_eq_of_cylinder {f k a x : ℕ} (hax : a ≤ x)
    (h : 2 ^ f ∣ 3 ^ k * (x - a)) : x % 2 ^ f = a % 2 ^ f := by
  have hdvd : 2 ^ f ∣ x - a := cylinder_separation h
  obtain ⟨t, ht⟩ := hdvd
  have hx : x = a + 2 ^ f * t := by omega
  rw [hx, Nat.add_mul_mod_self_left]

/-- Quotient injectivity on one residue class. -/
theorem eq_of_div_eq_of_mod_eq {m x y : ℕ} (hm : 0 < m)
    (hmod : x % m = y % m) (hdiv : x / m = y / m) : x = y := by
  conv_lhs => rw [← Nat.div_add_mod x m]
  conv_rhs => rw [← Nat.div_add_mod y m]
  rw [hmod, hdiv]

/-- Packing bound: one residue class mod m below N is sparse. -/
theorem card_le_of_same_residue {m N r : ℕ} (hm : 0 < m) (hN : 0 < N)
    (S : Finset ℕ) (hres : ∀ x ∈ S, x % m = r)
    (hbound : ∀ x ∈ S, x < N) :
    S.card ≤ (N - 1) / m + 1 := by
  have hle : S.card ≤ (Finset.range ((N - 1) / m + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / m)
    · intro x hx
      have hxN : x < N := hbound x hx
      have h1 : x / m ≤ (N - 1) / m :=
        Nat.div_le_div_right (by omega)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le h1)
    · intro x hx y hy hxy
      exact eq_of_div_eq_of_mod_eq hm
        (by rw [hres x hx, hres y hy]) hxy
  simpa using hle

/-- Cylinder packing below N. -/
theorem card_cylinder_le {f k a N : ℕ} (hN : 0 < N)
    (S : Finset ℕ) (hbase : ∀ x ∈ S, a ≤ x)
    (hcyl : ∀ x ∈ S, 2 ^ f ∣ 3 ^ k * (x - a))
    (hbound : ∀ x ∈ S, x < N) :
    S.card ≤ (N - 1) / 2 ^ f + 1 :=
  card_le_of_same_residue (by positivity) hN S
    (fun x hx => mod_eq_of_cylinder (hbase x hx) (hcyl x hx)) hbound

/-- Cylinder packing in an interval of length N. -/
theorem card_cylinder_interval_le {f k a A N : ℕ} (hN : 0 < N)
    (S : Finset ℕ) (hbase : ∀ x ∈ S, a ≤ x)
    (hcyl : ∀ x ∈ S, 2 ^ f ∣ 3 ^ k * (x - a))
    (hlo : ∀ x ∈ S, A ≤ x) (hhi : ∀ x ∈ S, x < A + N) :
    S.card ≤ (N - 1) / 2 ^ f + 1 := by
  have hle : S.card ≤ (Finset.range ((N - 1) / 2 ^ f + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x - A) / 2 ^ f)
    · intro x hx
      have h1 : (x - A) / 2 ^ f ≤ (N - 1) / 2 ^ f :=
        Nat.div_le_div_right (by have := hhi x hx; have := hlo x hx; omega)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le h1)
    · intro x hx y hy hxy
      have hmodx : x % 2 ^ f = a % 2 ^ f :=
        mod_eq_of_cylinder (hbase x hx) (hcyl x hx)
      have hmody : y % 2 ^ f = a % 2 ^ f :=
        mod_eq_of_cylinder (hbase y hy) (hcyl y hy)
      have hpos : 0 < 2 ^ f := by positivity
      have hAx := hlo x hx
      have hAy := hlo y hy
      have e1 := Nat.div_add_mod (x - A) (2 ^ f)
      have e2 := Nat.div_add_mod (y - A) (2 ^ f)
      have hxy' : (x - A) / 2 ^ f = (y - A) / 2 ^ f := hxy
      rw [hxy'] at e1
      have l1 := Nat.mod_lt (x - A) hpos
      have l2 := Nat.mod_lt (y - A) hpos
      rcases le_total x y with hle | hle
      · have hdvd : 2 ^ f ∣ y - x :=
          (Nat.modEq_iff_dvd' hle).mp (hmodx.trans hmody.symm)
        have hlt : y - x < 2 ^ f := by omega
        have : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · have hdvd : 2 ^ f ∣ x - y :=
          (Nat.modEq_iff_dvd' hle).mp (hmody.trans hmodx.symm)
        have hlt : x - y < 2 ^ f := by omega
        have : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
  simpa using hle

end CollatzConjecture.JoinedCylinderPacking
