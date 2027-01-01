import Mathlib.Tactic

namespace CollatzConjecture.CylinderContainment

/-- Binary residue cylinder: numbers congruent to `r` mod `2^k`. -/
def Cyl (k r : ℕ) : Set ℕ := {x | x % 2 ^ k = r % 2 ^ k}

/-- Refinement: a deeper cylinder is contained in the shallower
    cylinder with the same residue. -/
theorem cyl_subset_of_le {k l r : ℕ} (h : k ≤ l) :
    Cyl l r ⊆ Cyl k r := by
  intro x hx
  simp only [Cyl, Set.mem_setOf_eq] at hx ⊢
  have hdvd : 2 ^ k ∣ 2 ^ l := pow_dvd_pow 2 h
  have := Nat.ModEq.of_dvd hdvd hx
  exact this

/-- Containment criterion: for `k ≤ l`, `Cyl l r ⊆ Cyl k s` iff
    `r ≡ s (mod 2^k)`.  This is the finite containment certificate
    check: one congruence decides containment. -/
theorem cyl_subset_iff {k l r s : ℕ} (h : k ≤ l) :
    Cyl l r ⊆ Cyl k s ↔ r % 2 ^ k = s % 2 ^ k := by
  constructor
  · intro hsub
    have hr : r ∈ Cyl l r := by simp [Cyl]
    have := hsub hr
    simpa [Cyl] using this
  · intro hcong x hx
    simp only [Cyl, Set.mem_setOf_eq] at hx ⊢
    have hdvd : 2 ^ k ∣ 2 ^ l := pow_dvd_pow 2 h
    have h1 : x % 2 ^ k = r % 2 ^ k :=
      Nat.ModEq.of_dvd hdvd hx
    rw [h1, hcong]

/-- Disjointness certificate: incompatible residues at the shallow
    level give disjoint deeper cylinders. -/
theorem cyl_disjoint {k l r s : ℕ} (h : k ≤ l)
    (hcong : r % 2 ^ k ≠ s % 2 ^ k) :
    Disjoint (Cyl l r) (Cyl l s) := by
  rw [Set.disjoint_left]
  intro x hx hx2
  apply hcong
  have h1 : x % 2 ^ k = r % 2 ^ k :=
    Nat.ModEq.of_dvd (pow_dvd_pow 2 h) hx
  have h2 : x % 2 ^ k = s % 2 ^ k :=
    Nat.ModEq.of_dvd (pow_dvd_pow 2 h) hx2
  rw [← h1, h2]

/-- Counting precheck: the shallow cylinder has exactly `2^(l-k)`
    residue classes mod `2^l` inside it, so a containment/count
    certificate only needs to check that many classes.  Stated as:
    the map `t ↦ r + t * 2^k` injects `range (2^(l-k))` into
    residues mod `2^l` lying in `Cyl k r`. -/
theorem counting_injection {k l r : ℕ} (h : k ≤ l) (hr : r < 2 ^ k) :
    Function.Injective
      (fun t : Fin (2 ^ (l - k)) => (⟨r + t.val * 2 ^ k, by
        have h1 : t.val < 2 ^ (l - k) := t.isLt
        have h2 : 2 ^ (l - k) * 2 ^ k = 2 ^ l := by
          rw [← pow_add, Nat.sub_add_cancel h]
        have h4 : (t.val + 1) * 2 ^ k ≤ 2 ^ (l - k) * 2 ^ k :=
          Nat.mul_le_mul_right _ h1
        have h5 : (t.val + 1) * 2 ^ k = t.val * 2 ^ k + 2 ^ k := by ring
        omega⟩ :
        Fin (2 ^ l))) := by
  intro a b hab
  simp only [Fin.mk.injEq] at hab
  have hpos : 0 < 2 ^ k := by positivity
  have : a.val * 2 ^ k = b.val * 2 ^ k := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos this)

end CollatzConjecture.CylinderContainment
