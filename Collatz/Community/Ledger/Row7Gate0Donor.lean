/- Gate0 donor progression `c t = 31129325362 + 19327352832 * t`
(tcejvan19, part lean-9e8f8611d830), standalone, no imports.

Catalogue definitions (Live, Floor, price, `V_L`, the Row7 `D/X/B7/G`
contact clocks) are ledger-heavy; per hybrid policy they enter here as
explicit hypotheses. What is proved unconditionally for every `t`:
the residues persist (`c t ≡ 82 [MOD 288]`, `c t ≡ 1 [MOD 9]`,
`c t ≡ 370 [MOD 576]`), the slope factorisation, the `82 + 288 * h`
form, and the abstract gcd-integrality obstruction that kills an
affine contact equation. Hence any Live/Floor/price-1/`V_L = c`
criterion depending only on those residues and holding at the base
persists for all `t`, and a double contact is impossible as soon as
either arm's affine equation fails the gcd test.

Plain significance: verification/formalization of tcejvan19's claim,
not a new mechanism. No payment, no Remaining shrink, no callback
discharged alone; residual non-affine / larger-clock contacts and the
clock enumeration itself remain external. -/

namespace Row7Gate0Donor

/-- The Gate0 donor progression. -/
def c (t : Nat) : Nat := 31129325362 + 19327352832 * t

theorem c_zero : c 0 = 31129325362 := rfl

/-- Slope factorisation: `19327352832 = 9 * 2^31`. -/
theorem slope_eq : 19327352832 = 9 * 2 ^ 31 := by decide

theorem c_mod288 (t : Nat) : c t % 288 = 82 := by
  unfold c; omega

theorem c_mod9 (t : Nat) : c t % 9 = 1 := by
  unfold c; omega

theorem c_mod576 (t : Nat) : c t % 576 = 370 := by
  unfold c; omega

theorem c_even (t : Nat) : c t % 2 = 0 := by
  unfold c; omega

/-- Row form `c t = 82 + 288 * h t` with `h t = 108087935 + 2^26 * t`. -/
theorem c_eq_82_add_288 (t : Nat) :
    c t = 82 + 288 * (108087935 + 67108864 * t) := by
  unfold c; omega

theorem c_pos (t : Nat) : 0 < c t := by
  unfold c; omega

theorem c_strictMono : ∀ s t : Nat, s < t → c s < c t := by
  intro s t h; unfold c; omega

/-- Budget form: once the buyer satisfies `c t ≤ B7`, the donor is
strictly inside the `2^30` budget, `c t < 2^30 * B7`. -/
theorem budget_of_le {B7 t : Nat} (h : c t ≤ B7) (hB : 0 < B7) :
    c t < 2 ^ 30 * B7 := by
  have hc := c_pos t
  omega

/-- Persistence packaging: any predicate `P` on donors that depends
only on the residues mod 288 and mod 9, and holds at the base donor,
holds for every `c t`.  This is the form in which Live / Floor /
price-1 / `V_L = c` criteria enter: the ledger side supplies `P`,
its residue-dependence, and the base case. -/
theorem persist_of_residues {P : Nat → Prop}
    (hdep : ∀ x y : Nat, x % 288 = y % 288 → x % 9 = y % 9 → P x → P y)
    (hbase : P (c 0)) (t : Nat) : P (c t) := by
  apply hdep (c 0) (c t)
  · rw [c_mod288, c_mod288]
  · rw [c_mod9, c_mod9]
  · exact hbase

/-- `V_L = c` for all `t`, given the ledger criterion in residue form:
`V` is the identity on every donor satisfying `P`, and `P` persists. -/
theorem vl_eq_c {P : Nat → Prop} {V : Nat → Nat}
    (hdep : ∀ x y : Nat, x % 288 = y % 288 → x % 9 = y % 9 → P x → P y)
    (hbase : P (c 0))
    (hV : ∀ x : Nat, P x → V x = x) (t : Nat) : V (c t) = c t :=
  hV (c t) (persist_of_residues hdep hbase t)

/-- Gcd-integrality obstruction for one affine contact arm, over `Int`:
if `g` divides the contact slope product `A * 19327352832`, but
does not divide the constant mismatch `B - A * c0`, then the contact
equation `A * c t = B` has no solution at any `t`.  This is the exact
mechanism reported for the slope-compatible fixed-word cases
(clocks `≤ 31/29` and `≤ 31/40`, straight and crossed): each such case
supplies `A`, `B`, `g` satisfying these three divisibility facts. -/
theorem no_affine_contact {A B g : Int}
    (hgA : g ∣ A * 19327352832)
    (hB : ¬ g ∣ (B - A * 31129325362)) :
    ¬ ∃ t : Nat, A * (c t : Int) = B := by
  rintro ⟨t, ht⟩
  apply hB
  obtain ⟨k, hk⟩ := hgA
  have hc : (c t : Int) = 31129325362 + 19327352832 * (t : Int) := by
    unfold c; omega
  refine ⟨k * (t : Int), ?_⟩
  have h1 : B - A * 31129325362 = (A * 19327352832) * (t : Int) := by
    rw [← ht, hc, Int.mul_add, ← Int.mul_assoc]; omega
  rw [h1, hk, Int.mul_assoc]

/-- Double-contact form: if either arm's affine equation fails the gcd
test, there is no `t` at which both contacts hold simultaneously,
whatever the other arm's equation is. -/
theorem no_double_contact {A₁ B₁ A₂ B₂ g : Int}
    (hgA : g ∣ A₁ * 19327352832)
    (hB : ¬ g ∣ (B₁ - A₁ * 31129325362)) :
    ¬ ∃ t : Nat, A₁ * (c t : Int) = B₁ ∧ A₂ * (c t : Int) = B₂ := by
  rintro ⟨t, h1, -⟩
  exact no_affine_contact hgA hB ⟨t, h1⟩

end Row7Gate0Donor

#print axioms Row7Gate0Donor.c_mod288
#print axioms Row7Gate0Donor.vl_eq_c
#print axioms Row7Gate0Donor.no_double_contact
