import Collatz.Community.Ledger.Row314Floor127HelperNotFloor
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314ExceptionalFloorHull

/-!
# The Floor127 class-1 helper is never Floor

Part `lean-fbca64c923a5`. `Row314Floor127HelperNotFloor.floor_only_called` reduced
`Row314StratifiedPrice.Floor LowDonors (e v)` for the class-1 Floor127 helper
`e v = Row314Floor127Class1CalledHelper.helper v = e0 + 297·2^1154·v` to
`Row314FootCallerCheap.Called (e v)`. This file closes the last disjunct:
`e v` is never `Called`, so `e v` is never `Floor LowDonors`, for every `v`.

`Called b` asks for a Paired caller form `f`, a gate `g` of its book and a
clock `t` with `Foot (value f t)` and `b = value g.form t`.

* Of the 485 gates in the 199 Paired books, 484 have a residue
  `c ≢ R (mod gcd(s, 2^49·27))`, so `e v = c + s·t` is impossible (`gate_scan`).
* The one survivor is `⟨24366898, 2^21·9⟩` of `book729_212`, with caller form
  `⟨542098, 419904⟩`. There `e v ≡ R (mod 2^50·27)` forces
  `t ≡ 60854837 (mod 2^29·3)`, hence
  `value f t ≡ 25553190017746 (mod 2^35·3^9)`. That residue lies in none of the
  10542 companion-six Foot gate classes (`foot_scan`), so `Foot (value f t)` fails.
-/

namespace CollatzConjecture.Row314Floor127HelperNeverFloor
open Row314Floor127Class1CalledHelper (helper e0 C0)
open Row314Floor127HelperNotFloor (M R helper_mod miss)
open ThreeHeightSixGateCertificates (Form Gate value)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- The finer helper modulus `2^50·27`. -/
def M2 : ℕ := 2 ^ 50 * 27

theorem e0_mod2 : e0 % M2 = R := by
  unfold e0 C0 M2 R; norm_num

/-- `e v ≡ R (mod 2^50·27)` for every `v`. -/
theorem helper_mod2 (v : ℕ) : helper v % M2 = R := by
  have h : helper v = e0 + M2 * (11 * 2 ^ 1104 * v) := by
    unfold helper M2; ring
  rw [h, Nat.add_mul_mod_self_left, e0_mod2]

/-- The caller form of the single surviving Paired gate. -/
def sf : Form := ⟨542098, 419904⟩

/-- The single surviving Paired gate form. -/
def sg : Form := ⟨24366898, 18874368⟩

/-- **Gate scan.** Every gate of every Paired book is the survivor or misses `R`
modulo `gcd(slope, 2^49·27)`. -/
theorem gate_scan : ∀ f gs, Row314FootCallerCheap.Paired f gs → ∀ g ∈ gs,
    (f = sf ∧ g.form = sg) ∨
      g.form.constant % Nat.gcd g.form.slope M ≠ R % Nat.gcd g.form.slope M := by
  intro f gs hp
  cases hp <;> decide +kernel

/-- The Foot scan modulus `2^35·3^9`. -/
def Mf : ℕ := 2 ^ 35 * 3 ^ 9

/-- The residue of the survivor's caller value modulo `Mf`. -/
def rf : ℕ := 25553190017746

theorem foot_scan : ∀ g ∈ Row314ExceptionalFloorHull.footGates,
    rf % Nat.gcd g.slope Mf ≠ g.constant % Nat.gcd g.slope Mf := by
  decide +kernel

theorem not_foot_rf (u : ℕ) : ¬ Row314FootRank.Foot (rf + Mf * u) := by
  intro hit
  obtain ⟨g, mem, cong⟩ := Row314ExceptionalFloorHull.foot_mem hit
  have hdvd : Nat.gcd g.slope Mf ∣ Nat.gcd Mf g.slope :=
    Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have bad : rf % Nat.gcd Mf g.slope ≠ g.constant % Nat.gcd Mf g.slope := by
    intro heq
    apply foot_scan g mem
    have e1 := Nat.mod_mod_of_dvd rf hdvd
    have e2 := Nat.mod_mod_of_dvd g.constant hdvd
    rw [heq, e2] at e1
    exact e1.symm
  exact Row314ExceptionalFloorHull.congr_obstruction cong bad

/-- The survivor gate never meets a Foot caller at a helper value. -/
theorem survivor_free (v t : ℕ) (heq : helper v = value sg t) :
    ¬ Row314FootRank.Foot (value sf t) := by
  have h2 := helper_mod2 v
  rw [heq] at h2
  simp only [value, sg, M2, R] at h2
  have ht : t % 1610612736 = 60854837 := by omega
  have hsplit : value sf t = rf + Mf * (t / 1610612736) := by
    have := Nat.div_add_mod t 1610612736
    simp only [value, sf, rf, Mf]
    omega
  rw [hsplit]
  exact not_foot_rf _

/-- **Never Called.** -/
theorem not_called (v : ℕ) : ¬ Row314FootCallerCheap.Called (helper v) := by
  rintro ⟨f, gs, hp, g, hg, t, hfoot, heq⟩
  rcases gate_scan f gs hp g hg with ⟨rfl, hgf⟩ | hne
  · rw [hgf] at heq
    exact survivor_free v t heq hfoot
  · refine miss (helper_mod v) (s := g.form.slope) (c := g.form.constant) ?_ hne
    rw [heq]
    unfold value
    exact Nat.add_mul_mod_self_left _ _ _

/-- **Never Floor.** For every `v`, the class-1 Floor127 helper `e v` is not
`Floor LowDonors`: no Paired call, no congruence-only donor family, not the 127 ray
and not the `Image` ray reaches it. -/
theorem not_floor (v : ℕ) :
    ¬ Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (helper v) :=
  fun floor => not_called v (Row314Floor127HelperNotFloor.floor_only_called v floor)

end CollatzConjecture.Row314Floor127HelperNeverFloor
