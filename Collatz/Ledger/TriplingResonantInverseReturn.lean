import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

private theorem resonantInverseLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x z n : ℕ} (h : shortcutStep^[n] x = z) : P x ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem resonantInverseAffine (clock seed stride k : ℕ) (hstride : 2 ^ clock ∣ stride) :
    shortcutStep^[clock] (seed + stride * k) =
      shortcutStep^[clock] seed + shortcutSlope clock seed * (stride / 2 ^ clock) * k := by
  obtain ⟨q, rfl⟩ := hstride
  rw [mul_assoc ((2 : ℕ) ^ clock), shortcutIterate_add_pow,
    Nat.mul_div_cancel_left q (by positivity : 0 < (2 : ℕ) ^ clock), mul_assoc]

private theorem resonantInverseMod (seed stride k mod : ℕ) (hstride : mod ∣ stride) :
    (seed + stride * k) % mod = seed % mod := by
  have hs : (stride * k) % mod = 0 := Nat.mod_eq_zero_of_dvd (hstride.trans (dvd_mul_right _ _))
  rw [Nat.add_mod, hs, add_zero, Nat.mod_mod]

private theorem resonantInverseUpperAffine {a s k : ℕ} (ha : 0 < a) :
    9 * (a + s * k) - 1 = (9 * a - 1) + (9 * s) * k := by
  rw [mul_add, ← mul_assoc]
  omega

private theorem resonantInverseAvoid {c m r : ℕ} (hm : 32 ∣ m)
    (h : c % 32 ≠ r % 32) : c % m ≠ r := by
  intro he
  apply h
  rw [← Nat.mod_mod_of_dvd c hm, he]

private theorem resonantInverseLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h32 : c % 32 = 2 ∨ c % 32 = 3 ∨ c % 32 = 4)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : W c = c := by
  have havoid (m r : ℕ) (hm : 32 ∣ m)
      (h2 : r % 32 ≠ 2) (h3 : r % 32 ≠ 3) (h4 : r % 32 ≠ 4) : c % m ≠ r :=
    resonantInverseAvoid hm (by
      rcases h32 with he | he | he
      · rw [he]; exact h2.symm
      · rw [he]; exact h3.symm
      · rw [he]; exact h4.symm)
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 32)]
    rcases h32 with he | he | he <;> rw [he] <;> decide
  have h16 : c % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 32)]
    rcases h32 with he | he | he <;> rw [he] <;> decide
  have hl : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h16, h1, h17, ite_false, one_mul,
      havoid 8192 2031 (by decide) (by decide) (by decide) (by decide),
      havoid 1099511627776 1099511627759 (by decide) (by decide) (by decide) (by decide),
      havoid 1099511627776 1099511627768 (by decide) (by decide) (by decide) (by decide),
      havoid 1099511627776 1099511627775 (by decide) (by decide) (by decide) (by decide),
      havoid 1099511627776 0 (by decide) (by decide) (by decide) (by decide)]
  exact le_antisymm (hW.2.2 c hl (Or.inl h4)
    (havoid 262144 194543 (by decide) (by decide) (by decide) (by decide)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

/-- An inverse comparison at phase exponent six, with the target's lower and
upper clocks fixed at seven and fourteen. -/
structure TriplingResonantInverseProfile where
  depth : ℕ
  uSeed : ℕ
  uStride : ℕ
  vSeed : ℕ
  vStride : ℕ
  helperSeed : ℕ
  helperStride : ℕ
  lowerClock : ℕ
  upperClock : ℕ

namespace TriplingResonantInverseProfile

def u (p : TriplingResonantInverseProfile) (k : ℕ) : ℕ := p.uSeed + p.uStride * k
def v (p : TriplingResonantInverseProfile) (k : ℕ) : ℕ := p.vSeed + p.vStride * k
def helper (p : TriplingResonantInverseProfile) (k : ℕ) : ℕ := p.helperSeed + p.helperStride * k
def base (p : TriplingResonantInverseProfile) (k : ℕ) : ℕ := 2 ^ p.depth * p.u k

def Valid (p : TriplingResonantInverseProfile) : Prop :=
  (p.depth = 3 ∨ p.depth = 4) ∧ 0 < p.uSeed ∧ 0 < p.helperSeed ∧
  729 * p.uSeed = 1 + 8 * p.vSeed ∧ 729 * p.uStride = 8 * p.vStride ∧
  p.uSeed % 32 = 17 ∧ 32 ∣ p.uStride ∧ p.vSeed % 8 = 1 ∧ 8 ∣ p.vStride ∧
  2 ^ 7 ∣ p.uStride ∧ 2 ^ p.lowerClock ∣ p.helperStride ∧
  shortcutStep^[7] p.uSeed = shortcutStep^[p.lowerClock] p.helperSeed ∧
  shortcutSlope 7 p.uSeed * (p.uStride / 2 ^ 7) =
    shortcutSlope p.lowerClock p.helperSeed * (p.helperStride / 2 ^ p.lowerClock) ∧
  2 ^ 14 ∣ p.vStride ∧ 2 ^ p.upperClock ∣ 9 * p.helperStride ∧
  shortcutStep^[14] p.vSeed = shortcutStep^[p.upperClock] (9 * p.helperSeed - 1) ∧
  shortcutSlope 14 p.vSeed * (p.vStride / 2 ^ 14) =
    shortcutSlope p.upperClock (9 * p.helperSeed - 1) * (9 * p.helperStride / 2 ^ p.upperClock) ∧
  (p.helperSeed % 32 = 2 ∨ p.helperSeed % 32 = 3 ∨ p.helperSeed % 32 = 4) ∧ 32 ∣ p.helperStride ∧
  p.helperSeed < 2 ^ p.depth * p.uSeed ∧ p.helperStride ≤ 2 ^ p.depth * p.uStride

end TriplingResonantInverseProfile

/-- An exact inverse label comparison for any positive affine row with valid clocks
and strict weight at the single helper. -/
theorem triplingAgreement_of_resonantInverseWithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (p : TriplingResonantInverseProfile) (hv : p.Valid)
    (k : ℕ) (hmod : p.helper k % 9 = 1) (hprice : W (p.helper k) < W (p.base k))
    (hbelow : TriplingAgreementBelowWith W P (p.base k)) :
    P (p.base k) ↔ P (9 * p.base k - 1) := by
  obtain ⟨hd, hu, hc, hV, hVS, _, _, _, _, hL, hHL, heL, hsL, hU, hHU, heU, hsU, _, _, _, _⟩ := hv
  have hleft : shortcutStep^[7] (p.u k) = shortcutStep^[p.lowerClock] (p.helper k) := by
    dsimp only [TriplingResonantInverseProfile.u, TriplingResonantInverseProfile.helper]
    rw [resonantInverseAffine _ _ _ _ hL, resonantInverseAffine _ _ _ _ hHL, heL, hsL]
  have hqu : 9 * p.helper k - 1 = (9 * p.helperSeed - 1) + (9 * p.helperStride) * k :=
    resonantInverseUpperAffine hc
  have hright : shortcutStep^[14] (p.v k) = shortcutStep^[p.upperClock] (9 * p.helper k - 1) := by
    dsimp only [TriplingResonantInverseProfile.v]
    rw [hqu, resonantInverseAffine _ _ _ _ hU, resonantInverseAffine _ _ _ _ hHU, heU, hsU]
  have hposition : 3 ^ 6 * p.u k = 1 + 2 ^ 3 * p.v k := by
    change 729 * (p.uSeed + p.uStride * k) = 1 + 8 * (p.vSeed + p.vStride * k)
    rw [mul_add, ← mul_assoc, hV, hVS, mul_add, ← mul_assoc]
    ring
  have hUPos : 0 < p.u k := hu.trans_le (Nat.le_add_right _ _)
  have hCPos : 0 < p.helper k := hc.trans_le (Nat.le_add_right _ _)
  have hphase : 6 = p.depth + 2 ∨ 6 = p.depth + 3 :=
    hd.elim (fun he => Or.inr (by rw [he])) (fun he => Or.inl (by rw [he]))
  have hULabel := triplingUpperHalving_upperLabel hp hUPos (by decide : 2 ≤ 3) hphase hposition
  have hlow := (resonantInverseLabel hp (shortcutFork_halvings p.depth (p.u k))).trans
    ((resonantInverseLabel hp hleft).trans (resonantInverseLabel hp (rfl :
      shortcutStep^[p.lowerClock] (p.helper k) = shortcutStep^[p.lowerClock] (p.helper k))).symm)
  have hhigh := (resonantInverseLabel hp hright).trans
    (resonantInverseLabel hp (rfl :
      shortcutStep^[p.upperClock] (9 * p.helper k - 1) = shortcutStep^[p.upperClock] (9 * p.helper k - 1))).symm
  exact hlow.trans ((hbelow _ hCPos hmod hprice).trans ((hULabel.trans hhigh).symm))

/-- The light helper is strictly cheaper throughout its affine progression. -/
theorem triplingAgreement_of_resonantInverseWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    (p : TriplingResonantInverseProfile) (hv : p.Valid) (k : ℕ)
    (hmod : p.helper k % 9 = 1) (h1 : p.helper k % 4782969 ≠ 1) (h17 : p.helper k % 4782969 ≠ 4782952)
    (hbelow : TriplingAgreementBelowWith W P (p.base k)) :
    P (p.base k) ↔ P (9 * p.base k - 1) := by
  have hv' := hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h32, hdvd, hbase, hstride⟩ := hv'
  have hres : p.helper k % 32 = p.helperSeed % 32 := resonantInverseMod _ _ _ _ hdvd
  have hlight := resonantInverseLight hW (hres.symm ▸ h32) h1 h17
  have hcheap : p.helper k < p.base k := by
    dsimp [TriplingResonantInverseProfile.helper, TriplingResonantInverseProfile.base,
      TriplingResonantInverseProfile.u]
    rw [mul_add, ← mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le hbase (Nat.mul_le_mul_right _ hstride)
  exact triplingAgreement_of_resonantInverseWithPrice hp p hv k hmod
    (hlight.symm ▸ hcheap.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))) hbelow

/-- One depth-four inverse and two depth-three four-odd inverses. -/
def triplingResonantInverseProfiles : List TriplingResonantInverseProfile :=
  [⟨4, 72817, 32 * 4096, 6635449, 2916 * 4096, 2275, 4096, 2, 12⟩,
   ⟨3, 334961, 288 * 4096, 30523321, 2916 * 9 * 4096, 148866, 128 * 4096, 9, 19⟩,
   ⟨3, 334961, 288 * 4096, 30523321, 2916 * 9 * 4096, 297732, 256 * 4096, 10, 20⟩]

private theorem resonantInverseProfiles_valid (p : TriplingResonantInverseProfile)
    (hm : p ∈ triplingResonantInverseProfiles) : p.Valid := by
  simp only [triplingResonantInverseProfiles, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> unfold TriplingResonantInverseProfile.Valid <;> decide

def TriplingResonantInverseCovered (b : ℕ) : Prop :=
  ∃ p ∈ triplingResonantInverseProfiles, ∃ k : ℕ,
    b = p.base k ∧ p.helper k % 9 = 1 ∧ p.helper k % 4782969 ≠ 1 ∧ p.helper k % 4782969 ≠ 4782952

/-- This comparison is on the resonant branch and the secondary upper valuation is two. -/
theorem triplingResonantInverse_coordinates {b : ℕ} (hcovered : TriplingResonantInverseCovered b) :
    ∃ d u v : ℕ, (d = 3 ∨ d = 4) ∧ b = 2 ^ d * u ∧ u % 32 = 17 ∧
      3 ^ 6 * u = 1 + 2 ^ 3 * v ∧ v % 8 = 1 := by
  obtain ⟨p, hm, k, rfl, _, _, _⟩ := hcovered
  obtain ⟨hd, _, _, hV, hVS, hU, hUD, hV8, hVD, _⟩ := resonantInverseProfiles_valid p hm
  refine ⟨p.depth, p.u k, p.v k, hd, rfl, ?_, ?_, ?_⟩
  · exact (resonantInverseMod _ _ _ _ hUD).trans hU
  · change 729 * (p.uSeed + p.uStride * k) = 1 + 8 * (p.vSeed + p.vStride * k)
    rw [mul_add, ← mul_assoc, hV, hVS, mul_add, ← mul_assoc]
    ring
  · exact (resonantInverseMod _ _ _ _ hVD).trans hV8

theorem triplingAgreement_of_resonantInverseCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hcovered : TriplingResonantInverseCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨p, hm, k, rfl, hmod, h1, h17⟩ := hcovered
  exact triplingAgreement_of_resonantInverseWith hp hW p (resonantInverseProfiles_valid p hm)
    k hmod h1 h17 hbelow

#print axioms triplingAgreement_of_resonantInverseWithPrice
#print axioms triplingAgreement_of_resonantInverseCovered
#print axioms triplingResonantInverse_coordinates

end CollatzConjecture
