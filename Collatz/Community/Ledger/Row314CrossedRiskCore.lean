import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314CrossedRiskCore

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix)

abbrev srcConst : ℕ := 837776818
abbrev srcSlope : ℕ := 859963392
abbrev srcVal (z : ℕ) : ℕ := srcConst + srcSlope * z

def riskClasses : List (ℕ × ℕ) :=
  [(3,4),(204,256),(226,2048),(404,2048),(665,2048),(1913,4096),(7404,8192),
   (8257,262144),(11816,16384),(15452,65536),(18912,32768),(47205,65536),
   (50324,262144),(62732,131072),(68224,131072),(77489,262144),(97108,131072),
   (101812,131072),(123348,131072),(133332,262144),(203220,262144)]

def InRiskClasses (z : ℕ) : Prop :=
  ∃ c ∈ riskClasses, z % c.2 = c.1

instance (z : ℕ) : Decidable (InRiskClasses z) := by
  unfold InRiskClasses
  infer_instance

private def classesValidBool : Bool :=
  riskClasses.all fun c => decide (c.1 < c.2 ∧ 0 < c.2 ∧ 262144 % c.2 = 0)

private theorem classesValid_eq : classesValidBool = true := by
  decide +kernel

private theorem class_valid {c : ℕ × ℕ} (hc : c ∈ riskClasses) :
    c.1 < c.2 ∧ 0 < c.2 ∧ c.2 ∣ 262144 := by
  have h := of_decide_eq_true (List.all_eq_true.mp classesValid_eq c hc)
  exact ⟨h.1, h.2.1, Nat.dvd_of_mod_eq_zero h.2.2⟩

private theorem pairs_disjoint_fin :
    ∀ a b : Fin riskClasses.length, a ≠ b →
      (riskClasses[a]).1 % Nat.gcd (riskClasses[a]).2 (riskClasses[b]).2 ≠
      (riskClasses[b]).1 % Nat.gcd (riskClasses[a]).2 (riskClasses[b]).2 := by
  decide +kernel

theorem classes_disjoint {i j : ℕ} (hi : i < riskClasses.length) (hj : j < riskClasses.length)
    (hij : i ≠ j) (z : ℕ) :
    ¬ (z % (riskClasses[i]'hi).2 = (riskClasses[i]'hi).1 ∧
       z % (riskClasses[j]'hj).2 = (riskClasses[j]'hj).1) := by
  intro ⟨h1, h2⟩
  have neq : (riskClasses[i]'hi).1 % Nat.gcd (riskClasses[i]'hi).2 (riskClasses[j]'hj).2 ≠
             (riskClasses[j]'hj).1 % Nat.gcd (riskClasses[i]'hi).2 (riskClasses[j]'hj).2 :=
    pairs_disjoint_fin ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))
  let g := Nat.gcd (riskClasses[i]'hi).2 (riskClasses[j]'hj).2
  have dg1 : g ∣ (riskClasses[i]'hi).2 := Nat.gcd_dvd_left _ _
  have dg2 : g ∣ (riskClasses[j]'hj).2 := Nat.gcd_dvd_right _ _
  have m1 : z % g = (riskClasses[i]'hi).1 % g := by
    rw [← h1, Nat.mod_mod_of_dvd z dg1]
  have m2 : z % g = (riskClasses[j]'hj).1 % g := by
    rw [← h2, Nat.mod_mod_of_dvd z dg2]
  exact neq (m1.symm.trans m2)

theorem classes_measure :
    (riskClasses.map fun c => 262144 / c.2).sum = 67087 := by
  decide +kernel

def missForm (f : Form) : Bool :=
  let g := Nat.gcd srcSlope f.slope
  decide (srcConst % g ≠ f.constant % g)

def formOK (f : Form) : Bool :=
  let g := Nat.gcd srcSlope f.slope
  if srcConst % g != f.constant % g then true
  else riskClasses.any fun c =>
    let mg := c.2 * g
    f.slope % mg == 0 && (srcConst + srcSlope * c.1) % mg == f.constant % mg

private theorem mod_linear (a d t m : ℕ) (hm : m ∣ d) : (a + d * t) % m = a % m := by
  obtain ⟨k, hk⟩ := hm
  rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem missForm_sound {f : Form} (ok : missForm f = true) {z t : ℕ}
    (eq : srcVal z = value f t) : False := by
  let g := Nat.gcd srcSlope f.slope
  have neq : srcConst % g ≠ f.constant % g := of_decide_eq_true ok
  have lhs := mod_linear srcConst srcSlope z g (Nat.gcd_dvd_left _ _)
  have rhs := mod_linear f.constant f.slope t g (Nat.gcd_dvd_right _ _)
  exact neq (lhs.symm.trans ((congrArg (· % g) eq).trans rhs))

theorem formOK_sound {f : Form} (ok : formOK f = true) {z t : ℕ}
    (eq : srcVal z = value f t) : InRiskClasses z := by
  unfold formOK at ok
  dsimp only at ok
  split at ok
  · rename_i hne
    have neq : srcConst % Nat.gcd srcSlope f.slope ≠ f.constant % Nat.gcd srcSlope f.slope := by
      simpa using hne
    exact (missForm_sound (decide_eq_true neq) eq).elim
  · obtain ⟨c, hc, hcond⟩ := List.any_eq_true.mp ok
    obtain ⟨hdvd, hcong⟩ := Bool.and_eq_true_iff.mp hcond
    have hslope_mod : f.slope % (c.2 * Nat.gcd srcSlope f.slope) = 0 := by simpa using hdvd
    have hconst_mod : (srcConst + srcSlope * c.1) % (c.2 * Nat.gcd srcSlope f.slope) =
        f.constant % (c.2 * Nat.gcd srcSlope f.slope) := by simpa using hcong
    let g := Nat.gcd srcSlope f.slope
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
    have ⟨hc1, hc2, _⟩ := class_valid hc
    have hdvd_slope : c.2 * g ∣ f.slope := Nat.dvd_of_mod_eq_zero hslope_mod
    have rhs := mod_linear f.constant f.slope t (c.2 * g) hdvd_slope
    have hmod_prod : (srcConst + srcSlope * z) % (c.2 * g) =
        (srcConst + srcSlope * c.1) % (c.2 * g) := by
      calc (srcConst + srcSlope * z) % (c.2 * g)
          = (value f t) % (c.2 * g) := congrArg (· % (c.2 * g)) eq
        _ = f.constant % (c.2 * g) := rhs
        _ = (srcConst + srcSlope * c.1) % (c.2 * g) := hconst_mod.symm
    have hmodeq_prod : Nat.ModEq (c.2 * g) (srcConst + srcSlope * z) (srcConst + srcSlope * c.1) :=
      hmod_prod
    have hsrc_fac : srcSlope = (srcSlope / g) * g :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left srcSlope f.slope)).symm
    have hcop_div : Nat.Coprime (srcSlope / g) (f.slope / g) :=
      Nat.coprime_div_gcd_div_gcd hg
    have hdvd_div : c.2 ∣ f.slope / g := by
      obtain ⟨q, hq⟩ := hdvd_slope
      have hf_fac : f.slope = (f.slope / g) * g :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_right srcSlope f.slope)).symm
      have : (f.slope / g) * g = (c.2 * q) * g := by
        calc (f.slope / g) * g = f.slope := hf_fac.symm
          _ = (c.2 * g) * q := hq
          _ = (c.2 * q) * g := by ring
      exact ⟨q, Nat.eq_of_mul_eq_mul_right hg this⟩
    have hcop_c2 : Nat.Coprime (srcSlope / g) c.2 := hcop_div.coprime_dvd_right hdvd_div
    rcases le_total c.1 z with hle | hle
    · have hle_prod : srcConst + srcSlope * c.1 ≤ srcConst + srcSlope * z := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
      have hdvd_diff : c.2 * g ∣ (srcConst + srcSlope * z) - (srcConst + srcSlope * c.1) :=
        (Nat.modEq_iff_dvd' hle_prod).mp hmodeq_prod.symm
      have hdiff_eq : (srcConst + srcSlope * z) - (srcConst + srcSlope * c.1) =
          ((srcSlope / g) * (z - c.1)) * g := by
        have h1 : (srcConst + srcSlope * z) - (srcConst + srcSlope * c.1) = srcSlope * (z - c.1) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [h1]
        conv_lhs => rw [hsrc_fac]
        exact Nat.mul_right_comm (srcSlope / g) g (z - c.1)
      rw [hdiff_eq] at hdvd_diff
      have hdvd_mul : c.2 ∣ (srcSlope / g) * (z - c.1) :=
        Nat.dvd_of_mul_dvd_mul_right hg hdvd_diff
      have hdvd_sub : c.2 ∣ z - c.1 := hcop_c2.symm.dvd_of_dvd_mul_left hdvd_mul
      obtain ⟨k, hk⟩ := hdvd_sub
      have hz : z = c.1 + c.2 * k := by omega
      refine ⟨c, hc, ?_⟩
      rw [hz, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    · have hle_prod : srcConst + srcSlope * z ≤ srcConst + srcSlope * c.1 := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
      have hdvd_diff : c.2 * g ∣ (srcConst + srcSlope * c.1) - (srcConst + srcSlope * z) :=
        (Nat.modEq_iff_dvd' hle_prod).mp hmodeq_prod
      have hdiff_eq : (srcConst + srcSlope * c.1) - (srcConst + srcSlope * z) =
          ((srcSlope / g) * (c.1 - z)) * g := by
        have h1 : (srcConst + srcSlope * c.1) - (srcConst + srcSlope * z) = srcSlope * (c.1 - z) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [h1]
        conv_lhs => rw [hsrc_fac]
        exact Nat.mul_right_comm (srcSlope / g) g (c.1 - z)
      rw [hdiff_eq] at hdvd_diff
      have hdvd_mul : c.2 ∣ (srcSlope / g) * (c.1 - z) :=
        Nat.dvd_of_mul_dvd_mul_right hg hdvd_diff
      have hdvd_sub : c.2 ∣ c.1 - z := hcop_c2.symm.dvd_of_dvd_mul_left hdvd_mul
      have hsub_zero : c.1 - z = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub (by omega)
      have hz : z = c.1 := by omega
      exact ⟨c, hc, by rw [hz, Nat.mod_eq_of_lt hc1]⟩

theorem sixImages_miss (z : ℕ) : ¬ Row314TwoFamilyLower.SixImages (srcVal z) := by
  intro h
  generalize heq : srcVal z = x at h
  cases h <;> dsimp [srcVal, srcConst, srcSlope] at heq <;> omega

#print axioms classes_disjoint
#print axioms classes_measure
#print axioms missForm_sound
#print axioms formOK_sound
#print axioms sixImages_miss

end CollatzConjecture.Row314CrossedRiskCore
