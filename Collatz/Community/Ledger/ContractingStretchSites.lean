import Mathlib
import Collatz.Community.Ledger.StretchSiteBound

/-!
# Site bounds inside a contracting repeated stretch

Opus 5.5 via Claude Code, for the Cycle arithmetic route (task lean-3f32567674fc).
Companion of `expanding_stretch_sites` (StretchSiteBound). For a contracting template
(`3^r < 2^B`) in the non-vacuous range `2^B 3^r ≤ 2^r (3^r)^m`, every site `z` of the stretch
satisfies `2^r (3^r)^m < 2^B 3^r (z + 1)`, i.e. `log₂(z+1) > (m−1)γr − B + r`.
Proof: `P^m ∣ Δ(x_m) ≠ 0` and `C < P^m` force `Δ(x_m) ≥ P^m` (`contracting_exit`); the defect
keeps its sign along the copies, so the entrances decrease; interior sites are bounded from the
next entrance by `suffix_gain`. Checked by hand and tested in critique n-9afe9c27e8.
-/

namespace CollatzConjecture.RepeatedStretchSites

open Function CollatzConjecture.SignedPrefixGate

theorem two_pow_mul_le_three_pow_mul {r c X Z : ℕ} (hc : c ≤ r)
    (h : 2 ^ c * (X + 1) ≤ 3 ^ c * (Z + 1)) : 2 ^ r * (X + 1) ≤ 3 ^ r * (Z + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
  calc 2 ^ (c + d) * (X + 1) = 2 ^ d * (2 ^ c * (X + 1)) := by ring
    _ ≤ 2 ^ d * (3 ^ c * (Z + 1)) := Nat.mul_le_mul_left _ h
    _ ≤ 3 ^ d * (3 ^ c * (Z + 1)) := Nat.mul_le_mul_right _ h23
    _ = 3 ^ (c + d) * (Z + 1) := by ring

theorem contracting_stretch_sites {x B r m C : ℕ} (h : Stretch x B r m C) (hm : 1 ≤ m)
    (hcon : 3 ^ r < 2 ^ B) (hbig : 2 ^ B * 3 ^ r ≤ 2 ^ r * (3 ^ r) ^ m)
    (hne : ((2 : ℤ) ^ B - 3 ^ r) * (x : ℤ) - C ≠ 0) :
    ∀ n ≤ m * B, 2 ^ r * (3 ^ r) ^ m < 2 ^ B * 3 ^ r * (shortcutStep^[n] x + 1) := by
  have hX : ∀ i < m, (2 : ℤ) ^ B * siteZ x B (i + 1) = 3 ^ r * siteZ x B i + C := h.relZ
  have hX0 : siteZ x B 0 = x := by simp [siteZ]
  have hcarry := h.carry hm
  have hconZ : (3 : ℤ) ^ r < 2 ^ B := by exact_mod_cast hcon
  have hnn : ∀ i, 0 ≤ siteZ x B i := fun i => by unfold siteZ; positivity
  -- the exit defect
  have hid := defect_iterate (3 ^ r) (2 ^ B) C (siteZ x B) m hX
  rw [hX0] at hid
  have hdm := (dvd_defect r B m C (siteZ x B) hX).2
  have hnem : ((2 : ℤ) ^ B - 3 ^ r) * siteZ x B m - C ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    exact hne ((mul_eq_zero.mp hid.symm).resolve_left (by positivity))
  have hCP : (C : ℤ) < ((3 : ℤ) ^ r) ^ m := by
    have : 2 ^ r * C < 2 ^ r * (3 ^ r) ^ m := lt_of_lt_of_le hcarry hbig
    exact_mod_cast Nat.lt_of_mul_lt_mul_left this
  have hexit := contracting_exit (3 ^ r) (2 ^ B) C (siteZ x B m) (((3 : ℤ) ^ r) ^ m) hconZ
    (hnn m) (by positivity) hCP (by positivity) hdm hnem
  -- the defect is positive at every entrance
  have hpos : ∀ i ≤ m, 0 < ((2 : ℤ) ^ B - 3 ^ r) * siteZ x B i - C := by
    intro i hi
    have hs := defect_iterate (3 ^ r) (2 ^ B) C (fun k => siteZ x B (i + k)) (m - i)
      (fun k hk => by
        have := hX (i + k) (by omega)
        simpa [Nat.add_assoc] using this)
    simp only [Nat.add_zero, show i + (m - i) = m by omega] at hs
    have hDm : 0 < ((2 : ℤ) ^ B - 3 ^ r) * siteZ x B m - C := by
      have : (0 : ℤ) < ((3 : ℤ) ^ r) ^ m := by positivity
      linarith
    have hQ : (0 : ℤ) < ((2 : ℤ) ^ B) ^ (m - i) := by positivity
    have hP : (0 : ℤ) < ((3 : ℤ) ^ r) ^ (m - i) := by positivity
    by_contra hle
    push_neg at hle
    have : ((3 : ℤ) ^ r) ^ (m - i) * (((2 : ℤ) ^ B - 3 ^ r) * siteZ x B i - C) ≤ 0 :=
      by nlinarith
    have : 0 < ((2 : ℤ) ^ B) ^ (m - i) * (((2 : ℤ) ^ B - 3 ^ r) * siteZ x B m - C) :=
      mul_pos hQ hDm
    linarith
  -- entrances decrease towards the exit
  have hstep : ∀ i < m, siteZ x B (i + 1) ≤ siteZ x B i := by
    intro i hi
    have h1 := hX i hi
    have h2 := hpos i hi.le
    have hB0 : (0 : ℤ) < 2 ^ B := by positivity
    have : (2 : ℤ) ^ B * siteZ x B (i + 1) ≤ 2 ^ B * siteZ x B i := by nlinarith
    exact le_of_mul_le_mul_left this hB0
  have hmono : ∀ d ≤ m, siteZ x B m ≤ siteZ x B (m - d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hstep (m - (d + 1)) (by omega)
      rw [show m - (d + 1) + 1 = m - d by omega] at h2
      linarith
  have hexit' : ((3 : ℤ) ^ r) ^ m < 2 ^ B * (siteZ x B m + 1) := by
    have h3 : (0 : ℤ) ≤ 3 ^ r * siteZ x B m := mul_nonneg (by positivity) (hnn m)
    have hC0 : (0 : ℤ) ≤ C := by positivity
    have hB0 : (0 : ℤ) < 2 ^ B := by positivity
    nlinarith
  have key : ∀ z : ℕ, ∀ i ≤ m,
      2 ^ r * ((shortcutStep^[B * i] x : ℕ) + 1) ≤ 3 ^ r * (z + 1) →
      2 ^ r * (3 ^ r) ^ m < 2 ^ B * 3 ^ r * (z + 1) := by
    intro z i hi hz
    have hmi : siteZ x B m ≤ siteZ x B i := by
      have := hmono (m - i) (by omega); rwa [show m - (m - i) = i by omega] at this
    have hzZ : (2 : ℤ) ^ r * (siteZ x B i + 1) ≤ 3 ^ r * ((z : ℤ) + 1) := by
      unfold siteZ; exact_mod_cast hz
    have h2r : (0 : ℤ) < 2 ^ r := by positivity
    have hQ : (0 : ℤ) < 2 ^ B := by positivity
    have a1 : (2 : ℤ) ^ r * ((3 : ℤ) ^ r) ^ m < 2 ^ r * (2 ^ B * (siteZ x B m + 1)) :=
      mul_lt_mul_of_pos_left hexit' h2r
    have a2' : (2 : ℤ) ^ r * 2 ^ B * (siteZ x B m + 1) ≤ 2 ^ r * 2 ^ B * (siteZ x B i + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : (2 : ℤ) ^ r * (2 ^ B * (siteZ x B m + 1)) ≤ 2 ^ B * (2 ^ r * (siteZ x B i + 1)) := by
      linarith [a2']
    have a3 : (2 : ℤ) ^ B * (2 ^ r * (siteZ x B i + 1)) ≤ 2 ^ B * (3 ^ r * ((z : ℤ) + 1)) :=
      mul_le_mul_of_nonneg_left hzZ hQ.le
    have : ((2 ^ r * (3 ^ r) ^ m : ℕ) : ℤ) < ((2 ^ B * 3 ^ r * (z + 1) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  intro n hn
  rcases site_split h.hB hn with ⟨i, j, hi, hj, rfl⟩ | rfl
  · apply key _ (i + 1) (by omega)
    have hnext : shortcutStep^[B * (i + 1)] x =
        shortcutStep^[B - j] (shortcutStep^[j + B * i] x) := by
      rw [← iterate_add_apply, show B - j + (j + B * i) = B * (i + 1) by
        rw [Nat.mul_succ]; omega]
    have hsg := suffix_gain (B - j) (shortcutStep^[j + B * i] x)
    have hadd := oddCount_add j (B - j) (shortcutStep^[B * i] x)
    rw [show j + (B - j) = B by omega, h.odd i hi, ← iterate_add_apply] at hadd
    rw [hnext]
    exact two_pow_mul_le_three_pow_mul (by omega) hsg
  · apply key _ m le_rfl
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) r)

#print axioms contracting_stretch_sites

end CollatzConjecture.RepeatedStretchSites
