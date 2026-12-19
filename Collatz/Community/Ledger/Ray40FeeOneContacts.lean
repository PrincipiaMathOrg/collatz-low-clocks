import Collatz.Community.Ledger.Row314RayWord

namespace CollatzConjecture.Ray40FeeOneContacts

open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

theorem normalize (q : ℕ) (odd : q%2 = 1) :
    shortcutStep (q+1) = (q+1)/2 ∧
    shortcutStep (3*(q+1)-1) = 9*((q+1)/2)-1 := by
  have lo : Even (q+1) := Nat.even_iff.mpr (by omega)
  have hi : ¬Even (3*(q+1)-1) := by rw [Nat.even_iff]; omega
  constructor
  · change (if Even (q+1) then (q+1)/2 else (3*(q+1)+1)/2) = _
    exact ite_eq_left lo
  · change (if Even (3*(q+1)-1) then (3*(q+1)-1)/2 else (3*(3*(q+1)-1)+1)/2) = _
    rw [ite_eq_right hi]
    omega

private theorem straight (f g : Form) (j : ℕ)
    (start : 0 < f.constant) (precise : 2^j ∣ f.slope)
    (lo : endpoint f j = g) (hi : endpoint (upper f) j = upper g) (u : ℕ) :
    shortcutStep^[j] (value f u) = value g u ∧
      shortcutStep^[j] (9*value f u-1) = value (upper g) u := by
  have fit : 2^j ∣ (upper f).slope := by
    change 2^j ∣ 9*f.slope
    exact dvd_mul_of_dvd_right precise _
  rw [endpoint_value f j u precise, lo, ←upper_value f u start,
    endpoint_value _ j u fit, hi]
  exact ⟨rfl, rfl⟩

private theorem crossed (f g : Form) (j : ℕ)
    (start : 0 < f.constant) (precise : 2^j ∣ f.slope)
    (lo : endpoint f j = upper g) (hi : endpoint (upper f) j = g) (u : ℕ) :
    shortcutStep^[j] (value f u) = value (upper g) u ∧
      shortcutStep^[j] (9*value f u-1) = value g u := by
  have fit : 2^j ∣ (upper f).slope := by
    change 2^j ∣ 9*f.slope
    exact dvd_mul_of_dvd_right precise _
  rw [endpoint_value f j u precise, lo, ←upper_value f u start,
    endpoint_value _ j u fit, hi]
  exact ⟨rfl, rfl⟩

theorem chart11 (u : ℕ) :
    let p := (11+128*u+1)/2
    let D := 1+9*u
    shortcutStep^[6] p = D ∧ shortcutStep^[6] (9*p-1) = 9*D-1 ∧
      0<D ∧ D%9=1 := by
  have hp : (11+128*u+1)/2 = 6+64*u := by omega
  dsimp only
  rw [hp]
  obtain ⟨lo, hi⟩ := Row314Word.G_arms u
  exact ⟨lo, hi, by omega, by omega⟩

theorem chart185 (u : ℕ) :
    let p := (185+512*u+1)/2
    let D := 10+27*u
    shortcutStep^[8] p = D ∧ shortcutStep^[8] (9*p-1) = 9*D-1 ∧
      0<D ∧ D%9=1 := by
  have hp : (185+512*u+1)/2 = 93+256*u := by omega
  dsimp only
  rw [hp]
  have checked := straight ⟨93,256⟩ ⟨10,27⟩ 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u
  rw [upper_value ⟨10,27⟩ u (by decide)] at checked
  exact ⟨checked.1, checked.2, by omega, by omega⟩

theorem chart369 (u : ℕ) :
    let p := (369+1024*u+1)/2
    let D := 10+27*u
    shortcutStep^[9] p = 9*D-1 ∧ shortcutStep^[9] (9*p-1) = D ∧
      0<D ∧ D%9=1 := by
  have hp : (369+1024*u+1)/2 = 185+512*u := by omega
  dsimp only
  rw [hp]
  have checked := crossed ⟨185,512⟩ ⟨10,27⟩ 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u
  rw [upper_value ⟨10,27⟩ u (by decide)] at checked
  exact ⟨checked.1, checked.2, by omega, by omega⟩

theorem chart1857 (u : ℕ) :
    let p := (1857+4096*u+1)/2
    let D := 37+81*u
    shortcutStep^[11] p = 9*D-1 ∧ shortcutStep^[11] (9*p-1) = D ∧
      0<D ∧ D%9=1 := by
  have hp : (1857+4096*u+1)/2 = 929+2048*u := by omega
  dsimp only
  rw [hp]
  have checked := crossed ⟨929,2048⟩ ⟨37,81⟩ 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u
  rw [upper_value ⟨37,81⟩ u (by decide)] at checked
  exact ⟨checked.1, checked.2, by omega, by omega⟩

theorem chart17 (u : ℕ) :
    let p := (17+2048*u+1)/2
    let D := 1+81*u
    shortcutStep^[10] p = 9*D-1 ∧ shortcutStep^[10] (9*p-1) = D ∧
      0<D ∧ D%9=1 := by
  have hp : (17+2048*u+1)/2 = 9+1024*u := by omega
  dsimp only
  rw [hp]
  have checked := crossed ⟨9,1024⟩ ⟨1,81⟩ 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u
  rw [upper_value ⟨1,81⟩ u (by decide)] at checked
  exact ⟨checked.1, checked.2, by omega, by omega⟩

end CollatzConjecture.Ray40FeeOneContacts
