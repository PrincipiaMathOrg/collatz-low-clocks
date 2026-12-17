import Collatz.Community.Ledger.Row314H65SeedExclusion
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Row314TwoFamilyLower

namespace CollatzConjecture.Row314H65DonorExclusion

open ThreeHeightSixGateCertificates (Form value Gate)
open Row314Bridge65ShieldTables (forms value_mod)
open Row314H65SeedExclusion (pairData rays edge_pull transition_not direct_not)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

def h5 : Form := ⟨1199615579601535378,1297036692682702848⟩

def B0 (x : Form × Form × Form × ℕ × ℕ × ℕ) : ℕ :=
  x.2.2.1.constant + x.2.2.1.slope * x.2.2.2.1

def B1 (x : Form × Form × Form × ℕ × ℕ × ℕ) : ℕ :=
  x.2.2.1.slope * (x.2.1.slope / Nat.gcd x.2.1.slope x.1.slope)

theorem prog_congr {A B B0v B1v t2 k : ℕ} (hb : A + B * t2 = B0v + B1v * k)
    {g : ℕ} (hgB : g ∣ B) (hgB1 : g ∣ B1v) : A % g = B0v % g := by
  have e1 : (A + B * t2) % g = A % g := by
    simpa [value] using value_mod ⟨A, B⟩ hgB t2
  have e2 : (B0v + B1v * k) % g = B0v % g := by
    simpa [value] using value_mod ⟨B0v, B1v⟩ hgB1 k
  rw [← e1, hb, e2]

theorem donor_cert {rs : List Row314FootOne.Ticket}
    (h : Row314TwoFamilyIndependentOne.Used rs) :
    ∀ r ∈ rs, ∀ x ∈ pairData,
      B0 x % Nat.gcd r.gate.form.slope (B1 x) ≠
          r.gate.form.constant % Nat.gcd r.gate.form.slope (B1 x) ∨
        (x.2.2.2.2.1 = 177147 ∧ x.2.2.2.2.2 = 4956 ∧ x.2.1 = h5 ∧
          r.gate.form = ⟨298912690,150994944⟩) := by
  cases h <;> decide +kernel

theorem wing_cert {f' : Form} {gs : List Gate} (hbook : Row314CarrySix.Book f' gs) :
    ∀ x ∈ pairData, ∀ g ∈ gs,
      B0 x % Nat.gcd g.form.slope (B1 x) ≠
          g.form.constant % Nat.gcd g.form.slope (B1 x) ∨
        B0 x % Nat.gcd (B1 x) 4608 ≠ 946 % Nat.gcd (B1 x) 4608 := by
  cases hbook <;> decide +kernel

theorem siximages_cert : ∀ x ∈ pairData, ∀ p ∈ rays,
    B0 x % Nat.gcd p.2 (B1 x) ≠ p.1 % Nat.gcd p.2 (B1 x) ∨
    B0 x % Nat.gcd (B1 x) 4608 ≠ 946 % Nat.gcd (B1 x) 4608 ∨
    p.1 % Nat.gcd p.2 4608 ≠ 946 % Nat.gcd p.2 4608 := by
  decide +kernel

theorem six_not {b : ℕ} {x : Form × Form × Form × ℕ × ℕ × ℕ} (hx : x ∈ pairData)
    {k : ℕ} (hb : b = B0 x + B1 x * k) (h : Row314TwoFamilyLower.SixImages b) : False := by
  induction h with
  | ray0 t2 hsix =>
    rcases siximages_cert x hx (123919282,63700992) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (123919282 + 63700992 * t2) % Nat.gcd 63700992 4608 = 123919282 % Nat.gcd 63700992 4608 := by
        simpa [value] using value_mod ⟨123919282, 63700992⟩ (d := Nat.gcd 63700992 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (123919282 + 63700992 * t2) % Nat.gcd 63700992 4608 = 946 % Nat.gcd 63700992 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 63700992 4608), hsix]
      exact e1.symm.trans e2
  | ray1 t2 hsix =>
    rcases siximages_cert x hx (146867122,75497472) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (146867122 + 75497472 * t2) % Nat.gcd 75497472 4608 = 146867122 % Nat.gcd 75497472 4608 := by
        simpa [value] using value_mod ⟨146867122, 75497472⟩ (d := Nat.gcd 75497472 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (146867122 + 75497472 * t2) % Nat.gcd 75497472 4608 = 946 % Nat.gcd 75497472 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 75497472 4608), hsix]
      exact e1.symm.trans e2
  | ray2 t2 hsix =>
    rcases siximages_cert x hx (363106738,339738624) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (363106738 + 339738624 * t2) % Nat.gcd 339738624 4608 = 363106738 % Nat.gcd 339738624 4608 := by
        simpa [value] using value_mod ⟨363106738, 339738624⟩ (d := Nat.gcd 339738624 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (363106738 + 339738624 * t2) % Nat.gcd 339738624 4608 = 946 % Nat.gcd 339738624 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 339738624 4608), hsix]
      exact e1.symm.trans e2
  | ray3 t2 hsix =>
    rcases siximages_cert x hx (610846642,362797056) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (610846642 + 362797056 * t2) % Nat.gcd 362797056 4608 = 610846642 % Nat.gcd 362797056 4608 := by
        simpa [value] using value_mod ⟨610846642, 362797056⟩ (d := Nat.gcd 362797056 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (610846642 + 362797056 * t2) % Nat.gcd 362797056 4608 = 946 % Nat.gcd 362797056 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 362797056 4608), hsix]
      exact e1.symm.trans e2
  | ray4 t2 hsix =>
    rcases siximages_cert x hx (1601921458,1207959552) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (1601921458 + 1207959552 * t2) % Nat.gcd 1207959552 4608 = 1601921458 % Nat.gcd 1207959552 4608 := by
        simpa [value] using value_mod ⟨1601921458, 1207959552⟩ (d := Nat.gcd 1207959552 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (1601921458 + 1207959552 * t2) % Nat.gcd 1207959552 4608 = 946 % Nat.gcd 1207959552 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 1207959552 4608), hsix]
      exact e1.symm.trans e2
  | ray5 t2 hsix =>
    rcases siximages_cert x hx (2316852658,1811939328) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (2316852658 + 1811939328 * t2) % Nat.gcd 1811939328 4608 = 2316852658 % Nat.gcd 1811939328 4608 := by
        simpa [value] using value_mod ⟨2316852658, 1811939328⟩ (d := Nat.gcd 1811939328 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (2316852658 + 1811939328 * t2) % Nat.gcd 1811939328 4608 = 946 % Nat.gcd 1811939328 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 1811939328 4608), hsix]
      exact e1.symm.trans e2
  | ray6 t2 hsix =>
    rcases siximages_cert x hx (3604323250,2717908992) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (3604323250 + 2717908992 * t2) % Nat.gcd 2717908992 4608 = 3604323250 % Nat.gcd 2717908992 4608 := by
        simpa [value] using value_mod ⟨3604323250, 2717908992⟩ (d := Nat.gcd 2717908992 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (3604323250 + 2717908992 * t2) % Nat.gcd 2717908992 4608 = 946 % Nat.gcd 2717908992 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 2717908992 4608), hsix]
      exact e1.symm.trans e2
  | ray7 t2 hsix =>
    rcases siximages_cert x hx (3672876466,2717908992) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (3672876466 + 2717908992 * t2) % Nat.gcd 2717908992 4608 = 3672876466 % Nat.gcd 2717908992 4608 := by
        simpa [value] using value_mod ⟨3672876466, 2717908992⟩ (d := Nat.gcd 2717908992 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (3672876466 + 2717908992 * t2) % Nat.gcd 2717908992 4608 = 946 % Nat.gcd 2717908992 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 2717908992 4608), hsix]
      exact e1.symm.trans e2
  | ray8 t2 hsix =>
    rcases siximages_cert x hx (4593941938,3623878656) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (4593941938 + 3623878656 * t2) % Nat.gcd 3623878656 4608 = 4593941938 % Nat.gcd 3623878656 4608 := by
        simpa [value] using value_mod ⟨4593941938, 3623878656⟩ (d := Nat.gcd 3623878656 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (4593941938 + 3623878656 * t2) % Nat.gcd 3623878656 4608 = 946 % Nat.gcd 3623878656 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 3623878656 4608), hsix]
      exact e1.symm.trans e2
  | ray9 t2 hsix =>
    rcases siximages_cert x hx (6107508658,3057647616) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (6107508658 + 3057647616 * t2) % Nat.gcd 3057647616 4608 = 6107508658 % Nat.gcd 3057647616 4608 := by
        simpa [value] using value_mod ⟨6107508658, 3057647616⟩ (d := Nat.gcd 3057647616 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (6107508658 + 3057647616 * t2) % Nat.gcd 3057647616 4608 = 946 % Nat.gcd 3057647616 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 3057647616 4608), hsix]
      exact e1.symm.trans e2
  | ray10 t2 hsix =>
    rcases siximages_cert x hx (6436764082,4831838208) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (6436764082 + 4831838208 * t2) % Nat.gcd 4831838208 4608 = 6436764082 % Nat.gcd 4831838208 4608 := by
        simpa [value] using value_mod ⟨6436764082, 4831838208⟩ (d := Nat.gcd 4831838208 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (6436764082 + 4831838208 * t2) % Nat.gcd 4831838208 4608 = 946 % Nat.gcd 4831838208 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 4831838208 4608), hsix]
      exact e1.symm.trans e2
  | ray11 t2 hsix =>
    rcases siximages_cert x hx (7422300082,5804752896) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (7422300082 + 5804752896 * t2) % Nat.gcd 5804752896 4608 = 7422300082 % Nat.gcd 5804752896 4608 := by
        simpa [value] using value_mod ⟨7422300082, 5804752896⟩ (d := Nat.gcd 5804752896 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (7422300082 + 5804752896 * t2) % Nat.gcd 5804752896 4608 = 946 % Nat.gcd 5804752896 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 5804752896 4608), hsix]
      exact e1.symm.trans e2
  | ray12 t2 hsix =>
    rcases siximages_cert x hx (10042519474,6879707136) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (10042519474 + 6879707136 * t2) % Nat.gcd 6879707136 4608 = 10042519474 % Nat.gcd 6879707136 4608 := by
        simpa [value] using value_mod ⟨10042519474, 6879707136⟩ (d := Nat.gcd 6879707136 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (10042519474 + 6879707136 * t2) % Nat.gcd 6879707136 4608 = 946 % Nat.gcd 6879707136 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 6879707136 4608), hsix]
      exact e1.symm.trans e2
  | ray13 t2 hsix =>
    rcases siximages_cert x hx (14119604146,9663676416) (by decide) with h1 | h2 | h3
    · exact h1 (prog_congr hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
    · apply h2
      have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = B0 x % Nat.gcd (B1 x) 4608 := by
        simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
      have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 = 946 % Nat.gcd (B1 x) 4608 := by
        rw [← hb, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), hsix]
      exact e1.symm.trans e2
    · apply h3
      have e1 : (14119604146 + 9663676416 * t2) % Nat.gcd 9663676416 4608 = 14119604146 % Nat.gcd 9663676416 4608 := by
        simpa [value] using value_mod ⟨14119604146, 9663676416⟩ (d := Nat.gcd 9663676416 4608) (Nat.gcd_dvd_left _ _) t2
      have e2 : (14119604146 + 9663676416 * t2) % Nat.gcd 9663676416 4608 = 946 % Nat.gcd 9663676416 4608 := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 9663676416 4608), hsix]
      exact e1.symm.trans e2

theorem shield_iff {f : Form} (hf : f ∈ forms) (t : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (value f t) ↔
      (f = h5 ∧ t % 177147 = 4956) := by
  constructor
  · have key : ∀ {c}, Row314TwoFamilyIndependentFootprints.Shield c →
        c = value f t → (f = h5 ∧ t % 177147 = 4956) := by
      intro c hit
      induction hit with
      | seed hreb hsecond =>
        intro hct
        subst hct
        rcases hsecond with hd | ⟨b, hcheap, hedge⟩
        · exact absurd hd (direct_not hf t)
        · obtain ⟨x, hx, hfx, hclass, k, hprog⟩ := edge_pull hf t hedge
          unfold Row314TwoFamilyIndependentFootprints.CheapSix at hcheap
          rcases hcheap with hdonor | hwing | hsix
          · obtain ⟨-, rs, hused, r, hr, σ, hb⟩ := hdonor
            rcases donor_cert hused r hr x hx with hne | ⟨hm, ht0, hh5, -⟩
            · exfalso
              apply hne
              have heq : r.gate.form.constant + r.gate.form.slope * σ = B0 x + B1 x * k := by
                have step : B0 x + B1 x * k = b := hprog.symm
                rw [step]; simpa [value] using hb.symm
              exact (prog_congr heq (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
            · exact ⟨hfx.symm.trans hh5, by rwa [hm, ht0] at hclass⟩
          · obtain ⟨h946, a, hedge2⟩ := hwing
            obtain ⟨f'', gs'', hbook2, g', hg', τ2, -, hb2⟩ := hedge2
            rcases wing_cert hbook2 x hx g' hg' with hne1 | hne2
            · exfalso
              apply hne1
              have heq : g'.form.constant + g'.form.slope * τ2 = B0 x + B1 x * k := by
                have step : B0 x + B1 x * k = b := hprog.symm
                rw [step]; simpa [value] using hb2.symm
              exact (prog_congr heq (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm
            · exfalso
              apply hne2
              have e1 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 =
                  B0 x % Nat.gcd (B1 x) 4608 := by
                simpa [value] using value_mod ⟨B0 x, B1 x⟩ (Nat.gcd_dvd_left _ _) k
              have e2 : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 =
                  946 % Nat.gcd (B1 x) 4608 := by
                have step : (B0 x + B1 x * k) % Nat.gcd (B1 x) 4608 =
                    b % Nat.gcd (B1 x) 4608 :=
                  congrArg (· % Nat.gcd (B1 x) 4608) hprog.symm
                rw [step, ← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (B1 x) 4608), h946]
              exact e1.symm.trans e2
          · exact (six_not hx hprog hsix).elim
      | next hprev htrans ih =>
        intro hct
        subst hct
        exact absurd htrans (transition_not hf t)
    exact fun hit => key hit rfl
  · rintro ⟨rfl, ht⟩
    obtain ⟨k, rfl⟩ : ∃ k, t = 4956 + 177147 * k := ⟨t / 177147, by omega⟩
    have hval : value h5 (4956 + 177147 * k) =
        value (⟨82680807826,52242776064⟩ : Form) (123066076285 + 4398046511104 * k) := by
      simp only [value, h5]; ring
    apply Row314CarrySixShield.Shield.seed
    · apply Row314RebookedFootprints.Shield.seed
      refine Or.inl ⟨?_, Row314FootRank.b2187_1274,
        Row314FootRank.CompanionBook.of2187_1274, by decide +kernel,
        Row314FootRank.b2187_1274[10], List.getElem_mem _, ?_⟩
      · have h1 := value_mod h5 (by decide : (576 : ℕ) ∣ h5.slope) (4956 + 177147 * k)
        rw [h1]; decide
      · show (value h5 (4956 + 177147 * k)) % 52242776064 = 82680807826 % 52242776064
        rw [hval]; exact value_mod _ (Nat.dvd_refl _) _
    · refine Or.inr ⟨value ⟨15949234,10077696⟩ (123066076285 + 4398046511104 * k), ?_, ?_⟩
      · obtain ⟨q2, hq2⟩ : (150994944 : ℕ) ∣ (10077696 * 4398046511104) := by decide
        obtain ⟨q0, hq0⟩ : (150994944 : ℕ) ∣
            (15949234 + 10077696 * 123066076285) - 298912690 := by decide
        refine Or.inl ⟨?_, Row314IndependentOwnOne.replace729_714,
          Row314TwoFamilyIndependentOne.Used.breplace729_714,
          Row314IndependentOwnOne.replace729_714[0], List.getElem_mem _,
          (q0 + q2 * k), ?_⟩
        · have h1 := value_mod (⟨15949234,10077696⟩ : Form)
            (show (4608 : ℕ) ∣ (⟨15949234,10077696⟩ : Form).slope from by decide)
            (123066076285 + 4398046511104 * k)
          rw [h1]; decide
        · have hB0 : 15949234 + 10077696 * 123066076285 =
              298912690 + 150994944 * q0 := by omega
          show value ⟨15949234,10077696⟩ (123066076285 + 4398046511104 * k) =
            value ⟨298912690,150994944⟩ (q0 + q2 * k)
          simp only [value]
          calc 15949234 + 10077696 * (123066076285 + 4398046511104 * k)
              = (15949234 + 10077696 * 123066076285) + (10077696 * 4398046511104) * k := by ring
            _ = (298912690 + 150994944 * q0) + (150994944 * q2) * k := by rw [hB0, hq2]
            _ = 298912690 + 150994944 * (q0 + q2 * k) := by ring
      · refine ⟨⟨15949234,10077696⟩, Row314FootRank.b2187_1274,
          Row314CarrySix.Book.b2187_1274, Row314FootRank.b2187_1274[10],
          List.getElem_mem _, (123066076285 + 4398046511104 * k), rfl, ?_⟩
        show value h5 (4956 + 177147 * k) =
          value (⟨82680807826,52242776064⟩ : Form) (123066076285 + 4398046511104 * k)
        exact hval

#print axioms donor_cert
#print axioms wing_cert
#print axioms six_not
#print axioms shield_iff

end CollatzConjecture.Row314H65DonorExclusion
