import Collatz.Community.Ledger.R2LeastShiftedSeeds

/-!
# Exact finite modular tests for the smallest dyadic clock

All clocks below count shortcut steps. A shifted seed z corresponds to z-1.
The congruence is written with a positive numerator to avoid natural subtraction.
-/

namespace CollatzConjecture.LeastShifted.R2

def Shape (d p : ℕ) : Prop :=
  (d = 4 ∧ (p = 2 ∨ p = 3)) ∨ (d = 5 ∧ (p = 3 ∨ p = 4))

theorem Allowed.localShape {θ u : ℝ} {d p : ℕ} (h : Allowed θ u d p) : Shape d p := by
  rcases h.2.2 with h | h | h
  · exact Or.inl ⟨h.2.1, h.2.2⟩
  · exact Or.inl ⟨h.2.2.1, Or.inr h.2.2.2⟩
  · exact Or.inr ⟨h.2.1, h.2.2⟩

def ModularTest (d p z : ℕ) : Prop :=
  (3 ^ p * z + 2 ^ p) % 2 ^ (d + 2) = 0

def seedResidue (d p : ℕ) : ℕ :=
  if d = 4 then (if p = 2 then 28 else 40) else (if p = 3 then 104 else 112)

def ParityBlock (d p x : ℕ) : Prop :=
  (∀ j < d, Even (shortcutStep^[j] x) ↔ j = p) ∧
    ¬Even (shortcutStep^[d] x) ∧ ¬Even (shortcutStep^[d + 1] x)

theorem even_iterate_add_dyadic {k j n t : ℕ} (hj : j < k) :
    Even (shortcutStep^[j] (n + 2 ^ k * t)) ↔ Even (shortcutStep^[j] n) := by
  have hp : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add]
    congr 1
    omega
  have hq : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
    calc
      2 ^ (k - j) = 2 ^ ((k - j - 1) + 1) := by congr 1 <;> omega
      _ = 2 * 2 ^ (k - j - 1) := by rw [pow_succ]; ring
  have ht : 2 ^ k * t = 2 ^ j * (2 * (2 ^ (k - j - 1) * t)) := by
    rw [hp, hq]
    ring
  rw [ht, shortcutIterate_add_pow]
  rw [show shortcutSlope j n * (2 * (2 ^ (k - j - 1) * t)) =
    2 * (shortcutSlope j n * (2 ^ (k - j - 1) * t)) by ring]
  simp only [Nat.even_iff]
  omega

theorem even_iterate_mod_dyadic {k j x : ℕ} (hj : j < k) :
    Even (shortcutStep^[j] x) ↔ Even (shortcutStep^[j] (x % 2 ^ k)) := by
  have h := even_iterate_add_dyadic (n := x % 2 ^ k) (t := x / 2 ^ k) hj
  simpa only [Nat.mod_add_div] using h

theorem parityBlock_mod (d p x : ℕ) :
    ParityBlock d p x ↔ ParityBlock d p (x % 2 ^ (d + 2)) := by
  have he (j : ℕ) (hj : j < d + 2) :=
    even_iterate_mod_dyadic (x := x) hj
  constructor
  · rintro ⟨hb, ho, ho'⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact (he j (by omega)).symm.trans (hb j hj)
    · intro h
      exact ho ((he d (by omega)).mpr h)
    · intro h
      exact ho' ((he (d + 1) (by omega)).mpr h)
  · rintro ⟨hb, ho, ho'⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact (he j (by omega)).trans (hb j hj)
    · intro h
      exact ho ((he d (by omega)).mp h)
    · intro h
      exact ho' ((he (d + 1) (by omega)).mp h)

private theorem finite_4_2 :
    ∀ r : Fin 64, ParityBlock 4 2 r.val ↔ (r.val + 1) % 64 = 28 := by
  unfold ParityBlock
  decide
private theorem finite_4_3 :
    ∀ r : Fin 64, ParityBlock 4 3 r.val ↔ (r.val + 1) % 64 = 40 := by
  unfold ParityBlock
  decide
private theorem finite_5_3 :
    ∀ r : Fin 128, ParityBlock 5 3 r.val ↔ (r.val + 1) % 128 = 104 := by
  unfold ParityBlock
  decide
private theorem finite_5_4 :
    ∀ r : Fin 128, ParityBlock 5 4 r.val ↔ (r.val + 1) % 128 = 112 := by
  unfold ParityBlock
  decide

theorem parityBlock_4_2_iff (x : ℕ) :
    ParityBlock 4 2 x ↔ (x + 1) % 64 = 28 := by
  rw [parityBlock_mod]
  simpa [Nat.add_mod] using finite_4_2 ⟨x % 64, Nat.mod_lt x (by decide)⟩
theorem parityBlock_4_3_iff (x : ℕ) :
    ParityBlock 4 3 x ↔ (x + 1) % 64 = 40 := by
  rw [parityBlock_mod]
  simpa [Nat.add_mod] using finite_4_3 ⟨x % 64, Nat.mod_lt x (by decide)⟩
theorem parityBlock_5_3_iff (x : ℕ) :
    ParityBlock 5 3 x ↔ (x + 1) % 128 = 104 := by
  rw [parityBlock_mod]
  simpa [Nat.add_mod] using finite_5_3 ⟨x % 128, Nat.mod_lt x (by decide)⟩
theorem parityBlock_5_4_iff (x : ℕ) :
    ParityBlock 5 4 x ↔ (x + 1) % 128 = 112 := by
  rw [parityBlock_mod]
  simpa [Nat.add_mod] using finite_5_4 ⟨x % 128, Nat.mod_lt x (by decide)⟩

theorem modularTest_iff_residue {d p z : ℕ} (hs : Shape d p) :
    ModularTest d p z ↔ z % 2 ^ (d + 2) = seedResidue d p := by
  rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl <;>
    norm_num [ModularTest, seedResidue] <;> omega

theorem parityBlock_iff_residue {d p x : ℕ} (hs : Shape d p) :
    ParityBlock d p x ↔ (x + 1) % 2 ^ (d + 2) = seedResidue d p := by
  rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl
  · simpa [seedResidue] using parityBlock_4_2_iff x
  · simpa [seedResidue] using parityBlock_4_3_iff x
  · simpa [seedResidue] using parityBlock_5_3_iff x
  · simpa [seedResidue] using parityBlock_5_4_iff x

theorem modularTest_iff_parityBlock {d p z : ℕ} (hs : Shape d p) (hz : 0 < z) :
    ModularTest d p z ↔ ParityBlock d p (z - 1) := by
  rw [modularTest_iff_residue hs, parityBlock_iff_residue hs]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ z)]

theorem endpoint_lift {d r a b z : ℕ} (hr : 0 < r)
    (hm : z % 2 ^ (d + 2) = r)
    (hb : shortcutStep^[d] (r - 1) + 1 = b) (ha : shortcutSlope d (r - 1) = a) :
    shortcutStep^[d] (z - 1) + 1 = b + 4 * a * (z / 2 ^ (d + 2)) := by
  have hpow : 2 ^ (d + 2) = 2 ^ d * 4 := by rw [pow_add]; norm_num
  have hrep : z = r + 2 ^ d * (4 * (z / 2 ^ (d + 2))) := by
    calc
      z = r + 2 ^ (d + 2) * (z / 2 ^ (d + 2)) := by
        simpa only [hm] using (Nat.mod_add_div z (2 ^ (d + 2))).symm
      _ = _ := by rw [hpow]; ring
  have hx : z - 1 = r - 1 + 2 ^ d * (4 * (z / 2 ^ (d + 2))) := by omega
  rw [hx, shortcutIterate_add_pow, ha]
  calc
    shortcutStep^[d] (r - 1) + a * (4 * (z / 2 ^ (d + 2))) + 1 =
      (shortcutStep^[d] (r - 1) + 1) + 4 * a * (z / 2 ^ (d + 2)) := by ring
    _ = _ := by rw [hb]

theorem endpoint_4_2 {z : ℕ} (hm : z % 64 = 28) :
    shortcutStep^[4] (z - 1) + 1 = 48 + 108 * (z / 64) := by
  simpa using endpoint_lift (d := 4) (r := 28) (a := 27) (b := 48)
    (by decide) hm (by decide) (by decide)
theorem endpoint_4_3 {z : ℕ} (hm : z % 64 = 40) :
    shortcutStep^[4] (z - 1) + 1 = 68 + 108 * (z / 64) := by
  simpa using endpoint_lift (d := 4) (r := 40) (a := 27) (b := 68)
    (by decide) hm (by decide) (by decide)
theorem endpoint_5_3 {z : ℕ} (hm : z % 128 = 104) :
    shortcutStep^[5] (z - 1) + 1 = 264 + 324 * (z / 128) := by
  simpa using endpoint_lift (d := 5) (r := 104) (a := 81) (b := 264)
    (by decide) hm (by decide) (by decide)
theorem endpoint_5_4 {z : ℕ} (hm : z % 128 = 112) :
    shortcutStep^[5] (z - 1) + 1 = 284 + 324 * (z / 128) := by
  simpa using endpoint_lift (d := 5) (r := 112) (a := 81) (b := 284)
    (by decide) hm (by decide) (by decide)

theorem shifted_endpoint_equation {d p z : ℕ} (hs : Shape d p) (hm : ModularTest d p z) :
    2 ^ d * (shortcutStep^[d] (z - 1) + 1) =
      3 ^ (d - 1) * z + 3 ^ (d - p - 1) * 2 ^ p := by
  have hr := (modularTest_iff_residue hs).mp hm
  rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl
  · norm_num [seedResidue] at hr
    have he := endpoint_4_2 hr
    have hrep := Nat.mod_add_div z 64
    rw [hr] at hrep
    norm_num at he ⊢
    omega
  · norm_num [seedResidue] at hr
    have he := endpoint_4_3 hr
    have hrep := Nat.mod_add_div z 64
    rw [hr] at hrep
    norm_num at he ⊢
    omega
  · norm_num [seedResidue] at hr
    have he := endpoint_5_3 hr
    have hrep := Nat.mod_add_div z 128
    rw [hr] at hrep
    norm_num at he ⊢
    omega
  · norm_num [seedResidue] at hr
    have he := endpoint_5_4 hr
    have hrep := Nat.mod_add_div z 128
    rw [hr] at hrep
    norm_num at he ⊢
    omega

theorem four_dvd_shift_of_two_odd {x : ℕ}
    (h0 : ¬Even x) (h1 : ¬Even (shortcutStep x)) : 4 ∣ x + 1 := by
  have hx : x % 2 ≠ 0 := fun h => h0 (Nat.even_iff.mpr h)
  have hy : shortcutStep x % 2 ≠ 0 := fun h => h1 (Nat.even_iff.mpr h)
  simp only [shortcutStep, ite_eq_right h0] at hy
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem modular_endpoint_dvd_four {d p z : ℕ}
    (hs : Shape d p) (hz : 0 < z) (hm : ModularTest d p z) :
    4 ∣ shortcutStep^[d] (z - 1) + 1 := by
  have hb := (modularTest_iff_parityBlock hs hz).mp hm
  apply four_dvd_shift_of_two_odd hb.2.1
  simpa only [Function.iterate_succ_apply'] using hb.2.2

theorem modular_seed_dvd_four {d p z : ℕ} (hs : Shape d p) (hm : ModularTest d p z) :
    4 ∣ z := by
  have hr := (modularTest_iff_residue hs).mp hm
  rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl <;>
    norm_num [seedResidue] at hr <;> apply Nat.dvd_of_mod_eq_zero <;> omega

theorem modular_seed_not_dvd_32 {d p z : ℕ} (hs : Shape d p) (hm : ModularTest d p z) :
    ¬ 32 ∣ z := by
  have hr := (modularTest_iff_residue hs).mp hm
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl <;>
    norm_num [seedResidue] at hr <;> omega

#print axioms even_iterate_mod_dyadic
#print axioms modularTest_iff_residue
#print axioms modularTest_iff_parityBlock
#print axioms shifted_endpoint_equation
#print axioms modular_endpoint_dvd_four
#print axioms modular_seed_not_dvd_32

end CollatzConjecture.LeastShifted.R2
