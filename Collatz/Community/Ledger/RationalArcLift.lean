import Collatz.Ledger.CycleRealization

/-!
# Local rational reference arcs realized by integer paths

The exact reference equation and a linear congruence supply integrality.
The existing affine-word theorem constructs every intermediate division.
-/

namespace CollatzConjecture.RationalArcLift

/-- Cancel the common denominator to construct an integer endpoint, then
cancel the dyadic multiplier to preserve the endpoint residue. -/
theorem endpoint_lift {A T b Y Z n c N : ℕ}
    (hA : 0 < A)
    (href : A * Z = T * Y + b * N)
    (hcop : Nat.Coprime b A)
    (hstart : b * n ≡ Y [MOD c * A]) :
    ∃ z : ℕ, A * z = T * n + N ∧ b * z ≡ Z [MOD c] := by
  have hscaled : b * (T * n + N) ≡ A * Z [MOD c * A] := by
    have he : b * (T * n + N) = T * (b * n) + b * N := by ring
    rw [he, href]
    exact Nat.ModEq.add_right (b * N) (Nat.ModEq.mul_left T hstart)
  have hzero : A * Z ≡ 0 [MOD A] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right A Z)
  have hdiv : A ∣ b * (T * n + N) :=
    Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.of_mul_left c hscaled).trans hzero)
  obtain ⟨z, hz⟩ := hcop.symm.dvd_of_dvd_mul_left hdiv
  refine ⟨z, hz.symm, ?_⟩
  apply Nat.ModEq.mul_left_cancel' hA.ne'
  have he : A * (b * z) = b * (T * n + N) := by
    rw [hz]
    ring
  change (A * (b * z)) % (A * c) = (A * Z) % (A * c)
  rw [show A * c = c * A from Nat.mul_comm A c, he]
  exact hscaled


/-- An invertible linear congruence has natural solutions above every bound. -/
theorem exists_large_congruent_start {M b Y : ℕ} (hM : 0 < M)
    (hcop : Nat.Coprime b M) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ b * n ≡ Y [MOD M] := by
  let : NeZero M := ⟨hM.ne'⟩
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime b hcop
  let n0 : ℕ := ((((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (Y : ZMod M))).val
  have hn0 : b * n0 ≡ Y [MOD M] := by
    have hz : ((b * n0 : ℕ) : ZMod M) = (Y : ZMod M) := by
      push_cast
      dsimp [n0]
      rw [ZMod.natCast_zmod_val]
      have hu : (u : ZMod M) = (b : ZMod M) := ZMod.coe_unitOfCoprime b hcop
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    exact (ZMod.natCast_eq_natCast_iff (b * n0) Y M).mp hz
  refine ⟨n0 + M * (K + 1), ?_, ?_⟩
  · have hle : K + 1 ≤ M * (K + 1) := by
      simpa using Nat.mul_le_mul_right (K + 1) (show 1 ≤ M by omega)
    omega
  · have hh : b * (n0 + M * (K + 1)) ≡ b * n0 [MOD M] := by
      unfold Nat.ModEq
      simp [Nat.mul_add, Nat.add_mod, Nat.mul_mod]
    exact hh.trans hn0



theorem odd_of_modEq_twenty_four {b n Y : ℕ}
    (hmod : b * n ≡ Y [MOD 24]) (hY : Odd Y) : Odd n := by
  have htwo : (b * n) % 2 = Y % 2 :=
    hmod.of_dvd (by decide : 2 ∣ 24)
  have hp : Odd (b * n) :=
    Nat.odd_iff.mpr (htwo.trans (Nat.odd_iff.mp hY))
  exact (Nat.odd_mul.mp hp).2

theorem endpoint_pos {A T n N z : ℕ}
    (hT : 0 < T) (hn : 0 < n) (heq : A * z = T * n + N) : 0 < z := by
  have hprod := Nat.mul_pos hT hn
  by_contra! hz
  have hz0 : z = 0 := by omega
  rw [hz0, Nat.mul_zero] at heq
  omega

theorem coprime_modulus_of_coprime_six {b S : ℕ}
    (h6 : Nat.Coprime b 6) : Nat.Coprime b (24 * 2 ^ S) := by
  have hb2 : Nat.Coprime b 2 := h6.coprime_dvd_right (by decide : 2 ∣ 6)
  have hb3 : Nat.Coprime b 3 := h6.coprime_dvd_right (by decide : 3 ∣ 6)
  have h24 : Nat.Coprime b 24 := by
    exact (hb2.pow_right 3).mul_right hb3
  exact h24.mul_right (hb2.pow_right S)



/-- A cleared rational reference and sufficient initial precision give
an actual integer affine word. -/
theorem affineWord_of_reference_congruence {w : List ℕ} {b Y Z n c : ℕ}
    (href : 2 ^ w.sum * Z = 3 ^ w.length * Y + b * wordNumerator w)
    (hcop : Nat.Coprime b (2 ^ w.sum))
    (hstart : b * n ≡ Y [MOD c * 2 ^ w.sum]) :
    ∃ z : ℕ, 2 ^ w.sum * z = 3 ^ w.length * n + wordNumerator w ∧
      AffineWord w n z ∧ b * z ≡ Z [MOD c] := by
  obtain ⟨z, hz, hres⟩ := endpoint_lift (A := 2 ^ w.sum) (by positivity) href hcop hstart
  exact ⟨z, hz, affineWord_of_formula hz, hres⟩

/-- The exact ordinary clock is inherited from the existing realization theorem. -/
theorem iterate_of_reference_congruence {w : List ℕ} {b Y Z n c : ℕ}
    (ha : ∀ a ∈ w, 0 < a)
    (href : 2 ^ w.sum * Z = 3 ^ w.length * Y + b * wordNumerator w)
    (hcop : Nat.Coprime b (2 ^ w.sum))
    (hstart : b * n ≡ Y [MOD c * 2 ^ w.sum]) :
    ∃ z : ℕ, collatzStep^[w.length + w.sum] n = z ∧ b * z ≡ Z [MOD c] := by
  obtain ⟨z, hz, _, hres⟩ := affineWord_of_reference_congruence href hcop hstart
  exact ⟨z, iterate_of_affine_formula ha hz, hres⟩

/-- No boundedness assumption on the new source is required. -/
theorem exists_large_word_lift {w : List ℕ} {b Y Z c : ℕ} (hc : 0 < c)
    (href : 2 ^ w.sum * Z = 3 ^ w.length * Y + b * wordNumerator w)
    (hcop : Nat.Coprime b (c * 2 ^ w.sum)) (K : ℕ) :
    ∃ n z : ℕ, K < n ∧ b * n ≡ Y [MOD c * 2 ^ w.sum] ∧
      2 ^ w.sum * z = 3 ^ w.length * n + wordNumerator w ∧
      AffineWord w n z ∧ b * z ≡ Z [MOD c] := by
  obtain ⟨n, hn, hstart⟩ := exists_large_congruent_start
    (Y := Y) (Nat.mul_pos hc (by positivity : 0 < 2 ^ w.sum)) hcop K
  have hcopA : Nat.Coprime b (2 ^ w.sum) :=
    hcop.coprime_dvd_right (dvd_mul_left (2 ^ w.sum) c)
  obtain ⟨z, hz, hword, hres⟩ := affineWord_of_reference_congruence href hcopA hstart
  exact ⟨n, z, hn, hstart, hz, hword, hres⟩

/-- The local integer-reference arc required for residue tests at modulus24.
The original rational reference need not be integral. -/
theorem exists_large_odd_ordinary_lift {w : List ℕ} {b Y Z : ℕ}
    (ha : ∀ a ∈ w, 0 < a)
    (href : 2 ^ w.sum * Z = 3 ^ w.length * Y + b * wordNumerator w)
    (hb : Nat.Coprime b 6) (hY : Odd Y) (hZ : Odd Z) (K : ℕ) :
    ∃ n z : ℕ, K < n ∧ 0 < n ∧ 0 < z ∧ Odd n ∧ Odd z ∧
      b * n ≡ Y [MOD 24 * 2 ^ w.sum] ∧ b * z ≡ Z [MOD 24] ∧
      AffineWord w n z ∧ collatzStep^[w.length + w.sum] n = z := by
  obtain ⟨n, z, hn, hstart, hz, hword, hres⟩ :=
    exists_large_word_lift (by decide : 0 < 24) href
      (coprime_modulus_of_coprime_six (S := w.sum) hb) K
  have hnpos : 0 < n := by omega
  have hstart24 : b * n ≡ Y [MOD 24] := hstart.of_dvd (dvd_mul_right 24 (2 ^ w.sum))
  exact ⟨n, z, hn, hnpos, endpoint_pos (T := 3 ^ w.length) (by positivity) hnpos hz,
    odd_of_modEq_twenty_four hstart24 hY, odd_of_modEq_twenty_four hres hZ,
    hstart, hres, hword, iterate_of_affine_formula ha hz⟩

#print axioms endpoint_lift
#print axioms exists_large_congruent_start
#print axioms odd_of_modEq_twenty_four
#print axioms endpoint_pos
#print axioms coprime_modulus_of_coprime_six
#print axioms affineWord_of_reference_congruence
#print axioms iterate_of_reference_congruence
#print axioms exists_large_word_lift
#print axioms exists_large_odd_ordinary_lift

end CollatzConjecture.RationalArcLift
