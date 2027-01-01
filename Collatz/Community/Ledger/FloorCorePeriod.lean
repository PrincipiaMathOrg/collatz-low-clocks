import Collatz.Community.Ledger.NegativeFloorBinarySection
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin

namespace CollatzConjecture.FloorCorePeriod

open NegativeFloorBinarySection (Floor)
open private halves minus_run from Collatz.Community.Ledger.TriplingBareNegativeOne48

/-- The label of the grade-`G` floor, with zero assigned false. -/
def coreLabel (P : ℕ → Prop) (G n : ℕ) : Prop :=
  0 < n ∧ P (3^G*n-1)

theorem coreLabel_plateau {P : ℕ → Prop} {G : ℕ} (floor : Floor P G)
    (s n : ℕ) (hn : 0 < n) : P (3^(G+s)*n-1) ↔ coreLabel P G n := by
  have finite : FiniteMultiplicity (3 : ℕ) n :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, hn⟩
  obtain ⟨u, factor, unit⟩ := finite.exists_eq_pow_mul_and_not_dvd
  let d := multiplicity (3 : ℕ) n
  change n = 3^d*u at factor
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h => unit (by simp [h]))
  simp only [coreLabel, hn, true_and]
  rw [factor, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  simpa only [Nat.add_assoc] using (floor (s+d) u hu unit).trans (floor d u hu unit).symm

theorem coreLabel_of_unit {P : ℕ → Prop} {G : ℕ} (floor : Floor P G)
    {n : ℕ} (hn : 0 < n) (hu : ¬ 3 ∣ n) : coreLabel P G n ↔ P n := by
  simpa [coreLabel, hn] using floor 0 n hn hu

theorem coreLabel_mul_three {P : ℕ → Prop} {G : ℕ} (floor : Floor P G)
    (n : ℕ) : coreLabel P G (3*n) ↔ coreLabel P G n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coreLabel]
  have h : 0 < 3*n := by omega
  simp only [coreLabel, h, true_and]
  rw [← mul_assoc, ← pow_succ]
  exact coreLabel_plateau floor 1 n hn

theorem coreLabel_mul_two {P : ℕ → Prop} {G : ℕ}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) (floor : Floor P G)
    (n : ℕ) : coreLabel P G (2*n) ↔ coreLabel P G n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coreLabel]
  have inv (x : ℕ) : P x ↔ P (shortcutStep x) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [shortcutStep]
    · exact hp x hx
  have left : coreLabel P G (2*n) ↔ P (2^(G+1)*n-1) := by
    have positive : 0 < 2*n := by omega
    simp only [coreLabel, positive, true_and]
    rw [pow_succ, mul_assoc]
    exact (minus_run inv G (2*n) positive).symm
  exact left.trans ((minus_run inv (G+1) n hn).trans (coreLabel_plateau floor 1 n hn))

theorem coreLabel_floor {P : ℕ → Prop} {G : ℕ} (floor : Floor P G)
    (hG : 1 ≤ G) {n : ℕ} (hn : 0 < n) :
    coreLabel P G (3^G*n-1) ↔ coreLabel P G n := by
  have large : 3 ≤ 3^G*n :=
    (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hG).trans
      (Nat.le_mul_of_pos_right _ hn)
  have divides : 3 ∣ 3^G*n := by
    obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : G ≠ 0)
    exact dvd_mul_of_dvd_left (by rw [pow_succ]; exact dvd_mul_left _ _) _
  have unit : ¬ 3 ∣ 3^G*n-1 := by
    intro h
    obtain ⟨a, ha⟩ := divides
    obtain ⟨b, hb⟩ := h
    omega
  exact (coreLabel_of_unit floor (by omega) unit).trans (by
    simpa using coreLabel_plateau floor 0 n hn)

private theorem period_iter {H : ℕ → Prop} {cutoff p : ℕ}
    (period : ∀ n, cutoff ≤ n → (H (n+p) ↔ H n))
    {n : ℕ} (hn : cutoff ≤ n) (k : ℕ) : H (n+p*k) ↔ H n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (period _ (by omega)).trans ih

private theorem dilation_iter {H : ℕ → Prop}
    (dilate : ∀ n, H (3*n) ↔ H n) (s n : ℕ) : H (3^s*n) ↔ H n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc]
    exact (dilate _).trans ih

private theorem positive_period_of_tail {H : ℕ → Prop}
    (dilate : ∀ n, H (3*n) ↔ H n) {cutoff p : ℕ} (hp : 0 < p)
    (period : ∀ n, cutoff ≤ n → (H (n+p) ↔ H n)) :
    ∃ m : ℕ, 0 < m ∧ ¬ 3 ∣ m ∧ ∀ n, 0 < n → (H (n+m) ↔ H n) := by
  have finite : FiniteMultiplicity (3 : ℕ) p :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, hp⟩
  obtain ⟨m, factor, unit⟩ := finite.exists_eq_pow_mul_and_not_dvd
  let s := multiplicity (3 : ℕ) p
  change p = 3^s*m at factor
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => unit (by simp [h]))
  refine ⟨m, hm, unit, fun n hn => ?_⟩
  have large : cutoff ≤ 3^(s+cutoff)*n := by
    have powers : (2:ℕ)^cutoff ≤ 3^(s+cutoff) :=
      (Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact cutoff.lt_two_pow_self.le.trans (powers.trans (Nat.le_mul_of_pos_right _ hn))
  have identity : 3^(s+cutoff)*(n+m) = 3^(s+cutoff)*n+p*3^cutoff := by
    rw [factor, pow_add]
    ring
  exact (dilation_iter dilate (s+cutoff) (n+m)).symm.trans
    ((identity ▸ period_iter period large (3^cutoff)).trans (dilation_iter dilate _ _))

private theorem label_of_modEq {H : ℕ → Prop} {m : ℕ}
    (hm : 0 < m) (period : ∀ n, 0 < n → (H (n+m) ↔ H n))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (congruent : a ≡ b [MOD m]) : H a ↔ H b := by
  have split (n : ℕ) (hn : 0 < n) : H n ↔ H (m+n%m) := by
    have identity : n+m = (m+n%m)+m*(n/m) := by
      have h := Nat.mod_add_div n m
      omega
    have hiter := period_iter (cutoff := 1) (p := m) period
      (n := m+n%m) (by omega) (n/m)
    exact (period n hn).symm.trans (identity.symm ▸ hiter)
  exact (split a ha).trans (congruent ▸ (split b hb).symm)

/-- Eventual periodicity of the core label makes it constant on all positive indices. -/
theorem coreLabel_constant_of_eventually_periodic {P : ℕ → Prop} {G : ℕ}
    (floor : Floor P G) (hG : 1 ≤ G) {cutoff p : ℕ} (hp : 0 < p)
    (period : ∀ n, cutoff ≤ n → (coreLabel P G (n+p) ↔ coreLabel P G n)) :
    ∀ n, 0 < n → (coreLabel P G n ↔ coreLabel P G 1) := by
  obtain ⟨m, hm, unit, global⟩ :=
    positive_period_of_tail (coreLabel_mul_three floor) hp period
  have coprime : m.Coprime (3^G) :=
    (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr unit).pow_left G).symm
  let scale (x : Fin m) : Fin m :=
    ⟨(3^G*x.val)%m, Nat.mod_lt _ hm⟩
  have injective : Function.Injective scale := by
    intro x y h
    apply Fin.ext
    have hmod : 3^G*x.val ≡ 3^G*y.val [MOD m] := congrArg Fin.val h
    have congruent := Nat.ModEq.cancel_left_of_coprime coprime hmod
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using congruent
  have adjacent (n : ℕ) (hn : 0 < n) : coreLabel P G (n+1) ↔ coreLabel P G n := by
    let residue : Fin m := ⟨(n+1)%m,Nat.mod_lt _ hm⟩
    obtain ⟨x, hscale⟩ := (Finite.injective_iff_surjective.mp injective) residue
    let y := x.val+m
    have hy : 0 < y := by dsimp [y]; omega
    have original : 3^G*x.val ≡ n+1 [MOD m] := congrArg Fin.val hscale
    have congruent : 3^G*y ≡ n+1 [MOD m] := by
      rw [show y=x.val+m from rfl, mul_add, Nat.add_mul_modulus_modEq_iff]
      exact original
    have large : 3 ≤ 3^G*y :=
      (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hG).trans
        (Nat.le_mul_of_pos_right _ hy)
    have predecessor : 3^G*y-1 ≡ n [MOD m] := by
      simpa using congruent.sub (by omega : 1 ≤ 3^G*y) (by omega : 1 ≤ n+1) (Nat.ModEq.refl 1)
    exact (label_of_modEq hm global (by omega) (by omega) congruent.symm).trans
      ((dilation_iter (coreLabel_mul_three floor) G y).trans
        ((coreLabel_floor floor hG hy).symm.trans
          (label_of_modEq hm global (by omega) hn predecessor)))
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => rfl
  | succ k ih => exact (adjacent (k+1) (by omega)).trans (ih (by omega))

/-- Under the floor, eventual periodicity of its core label forces every positive label to equal
the label at one. -/
theorem positive_constant_of_eventually_periodic {P : ℕ → Prop} {G : ℕ}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n)))
    (floor : Floor P G) (hG : 1 ≤ G) {cutoff period : ℕ} (hperiod : 0 < period)
    (periodic : ∀ n, cutoff ≤ n → (coreLabel P G (n+period) ↔ coreLabel P G n)) :
    ∀ n, 0 < n → (P n ↔ P 1) := by
  have constant := coreLabel_constant_of_eventually_periodic floor hG hperiod periodic
  intro n hn
  obtain ⟨d, _, ⟨t, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have inv (x : ℕ) : P x ↔ P (shortcutStep x) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [shortcutStep]
    · exact hp x hx
  have step : shortcutStep (2*t+1) = 3*t+2 := by
    simp [shortcutStep]
    omega
  have unit : ¬ 3 ∣ 3*t+2 := by
    rintro ⟨k, hk⟩
    omega
  have oddlabel := inv (2*t+1)
  rw [step] at oddlabel
  exact (halves inv d _).trans (oddlabel.trans
    ((coreLabel_of_unit floor (by omega) unit).symm.trans
      ((constant _ (by omega)).trans (coreLabel_of_unit floor (by decide) (by decide)))))

end CollatzConjecture.FloorCorePeriod

#print axioms CollatzConjecture.FloorCorePeriod.coreLabel_mul_two
#print axioms CollatzConjecture.FloorCorePeriod.positive_constant_of_eventually_periodic
