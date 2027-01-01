import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314Floor127Class1CalledHelper

/-!
# The Floor127 class-1 helper is Floor only through `Called`

Part `lean-fbca64c923a5`. For the class-1 Floor127 helper
`e v = Row314Floor127Class1CalledHelper.helper v = e0 + 297·2^1154·v`, every
disjunct of `Row314StratifiedPrice.Floor LowDonors (e v)` except
`Row314FootCallerCheap.Called (e v)` is false, for every `v`:

* `e v` is in none of the three congruence-only donor families
  `Row314JointInterior.Donors` (71 path books), `Row314DirectSupport.Donors`
  (13 gates) and `Row314VirtualLocalRays.Donors` (7 used books);
* `e v` is not `parent (127+288t)` (the Floor127 ray) and not
  `parent (1007+1728t)` (the `Image` ray).

The single reason is one residue: `e v ≡ 1148596612484914 (mod 2^49·27)`
for every `v` (`helper_mod`), and every donor class `c mod m` has
`c ≢ 1148596612484914 (mod gcd(m, 2^49·27))`.

So `price (e v) = 1` at `Row314MiddleFootprints.weight L` holds only if
`Called (e v)`; the part's paper route through the other donor families,
the 127 ray or `Image` is closed.
-/

namespace CollatzConjecture.Row314Floor127HelperNotFloor
open Row314Floor127Class1CalledHelper (helper e0 C0)
open ThreeHeightSixGateCertificates (Form Gate value)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

/-- The obstruction modulus `2^49·27`. -/
def M : ℕ := 2 ^ 49 * 27

/-- The residue of every helper value modulo `M`. -/
def R : ℕ := 1148596612484914

theorem e0_mod : e0 % M = R := by
  unfold e0 C0 M R; norm_num

/-- **Helper residue.** `e v ≡ R (mod 2^49·27)` for every `v`. -/
theorem helper_mod (v : ℕ) : helper v % M = R := by
  have h : helper v = e0 + M * (11 * 2 ^ 1105 * v) := by
    unfold helper M; ring
  rw [h, Nat.add_mul_mod_self_left, e0_mod]

/-- A class `c mod s` whose residue disagrees with `R` modulo `gcd(s, M)` misses
every helper value. -/
theorem miss {b c s : ℕ} (hM : b % M = R) (hb : b % s = c % s)
    (hne : c % Nat.gcd s M ≠ R % Nat.gcd s M) : False := by
  apply hne
  rw [← Nat.mod_mod_of_dvd c (Nat.gcd_dvd_left s M), ← hb,
    Nat.mod_mod_of_dvd b (Nat.gcd_dvd_left s M), ← hM,
    Nat.mod_mod_of_dvd b (Nat.gcd_dvd_right s M)]

theorem not_ray (v t : ℕ) : helper v ≠ Row314StratifiedPrice.parent (127 + 288 * t) := by
  intro h
  have hm := helper_mod v
  rw [h] at hm
  simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, M, R] at hm
  omega

theorem not_image_ray (v t : ℕ) : helper v ≠ Row314StratifiedPrice.parent (1007 + 1728 * t) := by
  intro h
  have hm := helper_mod v
  rw [h] at hm
  simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent, M, R] at hm
  omega

theorem not_image (A : ℕ → Prop) (v : ℕ) : ¬ Row314StratifiedPrice.Image A (helper v) := by
  rintro ⟨t, h, -⟩
  exact not_image_ray v t h

theorem not_direct (v : ℕ) : ¬ Row314DirectSupport.Donors (helper v) := by
  intro hit
  have hm := helper_mod v
  generalize hb : helper v = b at hit hm
  cases hit <;> simp only [M, R] at hm <;> omega

theorem virtual_free {gs : List Gate} {a d : ℕ}
    (chk : ∀ g ∈ gs, (g.form.constant + g.form.slope * a) % Nat.gcd (g.form.slope * d) M ≠
      R % Nat.gcd (g.form.slope * d) M) (v : ℕ) :
    ¬ ∃ g ∈ gs, ∃ t, helper v = value g.form (a + d * t) := by
  rintro ⟨g, mem, t, h⟩
  refine miss (helper_mod v) (s := g.form.slope * d) (c := g.form.constant + g.form.slope * a) ?_ (chk g mem)
  rw [h]
  unfold value
  have : g.form.constant + g.form.slope * (a + d * t) =
      (g.form.constant + g.form.slope * a) + g.form.slope * d * t := by ring
  rw [this, Nat.add_mul_mod_self_left]

theorem not_virtual (v : ℕ) : ¬ Row314VirtualLocalRays.Donors (helper v) := by
  rintro ⟨gs, a, d, used, g, mem, t, h⟩
  cases used <;> exact virtual_free (by decide +kernel) v ⟨g, mem, t, h⟩

theorem interior_free {rs : List Row314FootInterior.Receipt}
    (chk : ∀ r ∈ rs, r.gate.form.constant % Nat.gcd r.gate.form.slope M ≠
      R % Nat.gcd r.gate.form.slope M) (v : ℕ) :
    ¬ ∃ r ∈ rs, helper v % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope := by
  rintro ⟨r, mem, h⟩
  exact miss (helper_mod v) h (chk r mem)

theorem not_interior (v : ℕ) : ¬ Row314JointInterior.Donors (helper v) := by
  rintro ⟨rs, tag, hit⟩
  cases tag <;> exact interior_free (by decide +kernel) v hit

/-- **No congruence-only low donor.** -/
theorem lowDonors_only_called (v : ℕ) (hit : Row314LocalizedFootprints.LowDonors (helper v)) :
    Row314FootCallerCheap.Called (helper v) := by
  rcases hit with called | inside | direct | virtual
  · exact called
  · exact (not_interior v inside).elim
  · exact (not_direct v direct).elim
  · exact (not_virtual v virtual).elim

/-- **Floor only through `Called`.** For every `v`, the class-1 Floor127 helper is
`Floor LowDonors` only if it is `Called`: the 127 ray, the `Image` ray and the three
congruence-only donor families all miss it. -/
theorem floor_only_called (v : ℕ)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (helper v)) :
    Row314FootCallerCheap.Called (helper v) := by
  rcases floor with low | ⟨t, h, -⟩ | image
  · exact lowDonors_only_called v low
  · exact (not_ray v t h).elim
  · exact (not_image _ v image).elim

#print axioms helper_mod
#print axioms not_ray
#print axioms not_image
#print axioms not_direct
#print axioms not_virtual
#print axioms not_interior
#print axioms lowDonors_only_called
#print axioms floor_only_called

end CollatzConjecture.Row314Floor127HelperNotFloor
