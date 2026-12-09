import Mathlib
import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.CycleRealization

/-!
# Initial sibling switches: an all-clock obstruction and matching depth scale
This module addresses one concrete method within mixed descent.
It neither assumes nor proves the universal remaining-mergers theorem.
-/

set_option maxHeartbeats 2000000


/-!
# An all-clock barrier for initial sibling switches

The hypotheses encode the exact integer data of the initial sibling method.
The conclusion is about that method, not about all smaller-start mergers.
-/

namespace CollatzConjecture.InitialSiblingBarrier

private theorem four_pow_gt_one {s : ℕ} (hs : 0 < s) : 1 < (4 : ℕ) ^ s := by
  have h4 : 4 ≤ (4 : ℕ) ^ s := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hs
  omega

/-- LTE for the exact constant in the initial sibling construction. -/
theorem sibling_constant_multiplicity (s : ℕ) (hs : 0 < s) :
    multiplicity 3 (4 ^ s - 1) = 1 + multiplicity 3 s := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : multiplicity 3 (3 : ℕ) = 1 := Nat.multiplicity_self (by decide)
  simpa only [one_pow, h3] using
    (Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1) (n := s)
      (by decide : Odd (3 : ℕ)) (by decide : (1 : ℕ) < 4)
      (by decide : (3 : ℕ) ∣ 4 - 1) (by decide : ¬(3 : ℕ) ∣ 4)
      (Nat.ne_of_gt hs))

/-- Exact power-divisibility form of LTE, with no valuation in the interface. -/
theorem three_pow_dvd_sibling_constant (J s : ℕ) (hs : 0 < s) :
    3 ^ (J + 1) ∣ 4 ^ s - 1 ↔ 3 ^ J ∣ s := by
  have hne : 4 ^ s - 1 ≠ 0 := by have := four_pow_gt_one hs; omega
  rw [Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1) hne,
    Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1) (Nat.ne_of_gt hs),
    sibling_constant_multiplicity s hs]
  omega

private theorem nat_lt_three_pow (a : ℕ) : a < (3 : ℕ) ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ]
    have hp : 0 < (3 : ℕ) ^ a := by positivity
    omega

/-- Strict descent forces a strict homogeneous power inequality. -/
theorem successful_switch_power_gap {n s t q : ℕ} (hs : 0 < s)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ t * q + 1)
    (hsmall : 2 ^ (t - 2) * q ≤ n) :
    3 * 4 ^ s * 2 ^ (t - 2) < 3 ^ t := by
  by_contra h
  have hle : 3 ^ t ≤ 3 * 4 ^ s * 2 ^ (t - 2) := by omega
  have hupper : 3 ^ t * q + 1 ≤ 3 * 4 ^ s * n + 1 := by
    calc
      _ ≤ (3 * 4 ^ s * 2 ^ (t - 2)) * q + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right q hle) 1
      _ = 3 * 4 ^ s * (2 ^ (t - 2) * q) + 1 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hsmall) 1
  have heq : 3 ^ t * q + 1 = 3 * 4 ^ s * n + 4 ^ s := by
    rw [← hV]
    ring
  rw [heq] at hupper
  have := four_pow_gt_one hs
  omega

private theorem strict_geometric_gap (s : ℕ) (hs : 2 ≤ s) :
    (4 : ℚ) * 27 ^ s < 3 * 32 ^ s := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hpow : (27 : ℚ) ^ r ≤ 32 ^ r :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) r
  have hpos : (0 : ℚ) < 27 ^ r := by positivity
  rw [pow_add, pow_add]
  norm_num
  nlinarith only [hpow, hpos]

private theorem small_oddCount_power_bound {s t : ℕ}
    (hs : 2 ≤ s) (ht : 3 ≤ t) (hts : t ≤ 3 * s) :
    (3 : ℕ) ^ t < 3 * 4 ^ s * 2 ^ (t - 2) := by
  have hgap := strict_geometric_gap s hs
  have h32 : (32 : ℚ) ^ s = (4 : ℚ) ^ s * 8 ^ s := by
    rw [← mul_pow]
    norm_num
  have hratio : (27 / 8 : ℚ) ^ s < (3 / 4 : ℚ) * 4 ^ s := by
    rw [div_pow]
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 8 ^ s)).2
    rw [h32] at hgap
    nlinarith only [hgap]
  have hcost : (3 / 2 : ℚ) ^ t < (3 / 4 : ℚ) * 4 ^ s := by
    calc
      _ ≤ (3 / 2 : ℚ) ^ (3 * s) := pow_le_pow_right₀ (by norm_num) hts
      _ = (27 / 8 : ℚ) ^ s := by rw [pow_mul]; norm_num
      _ < _ := hratio
  have hcost' : (3 : ℚ) ^ t / (2 : ℚ) ^ t < (3 / 4 : ℚ) * 4 ^ s := by
    simpa only [div_pow] using hcost
  have hmul := (div_lt_iff₀ (by positivity : (0 : ℚ) < 2 ^ t)).mp hcost'
  have hpow : (2 : ℚ) ^ t = 4 * (2 : ℚ) ^ (t - 2) := by
    calc
      (2 : ℚ) ^ t = 2 ^ ((t - 2) + 2) :=
        congrArg (fun z : ℕ => (2 : ℚ) ^ z) (by omega)
      _ = _ := by rw [pow_add]; norm_num; ring
  rw [hpow] at hmul
  have hfinal : (3 : ℚ) ^ t < 3 * (4 : ℚ) ^ s * (2 : ℚ) ^ (t - 2) := by
    nlinarith only [hmul]
  exact_mod_cast hfinal

/-- Apart from the single sibling s=1, a descending visitor needs more than 3s odd steps. -/
theorem successful_switch_count_gap {n s t q : ℕ} (hs : 0 < s) (ht : 3 ≤ t)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ t * q + 1)
    (hsmall : 2 ^ (t - 2) * q ≤ n) : s = 1 ∨ 3 * s < t := by
  by_cases hs1 : s = 1
  · exact Or.inl hs1
  · right
    by_contra h
    have hst : t ≤ 3 * s := by omega
    have hlow := small_oddCount_power_bound (by omega : 2 ≤ s) ht hst
    have hhigh := successful_switch_power_gap hs hV hsmall
    omega

/-- The initial ternary depth forces an exponentially late sibling index. -/
theorem successful_switch_sibling_resonance {n J s t q : ℕ} (hs : 0 < s)
    (hdiv : 3 ^ J ∣ n) (hts : s < t)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ t * q + 1) : 3 ^ J ∣ s := by
  let k := min t (J + 1)
  have hkt : k ≤ t := min_le_left _ _
  have hkJ : k ≤ J + 1 := min_le_right _ _
  have hkV : 3 ^ k ∣ 3 ^ t * q :=
    (pow_dvd_pow (3 : ℕ) hkt).trans (dvd_mul_right _ _)
  have hJn : 3 ^ (J + 1) ∣ 3 * n * 4 ^ s := by
    obtain ⟨a, ha⟩ := hdiv
    refine ⟨a * 4 ^ s, ?_⟩
    rw [ha, pow_succ]
    ring
  have hkN : 3 ^ k ∣ 3 * n * 4 ^ s := (pow_dvd_pow (3 : ℕ) hkJ).trans hJn
  have hVeq : 3 ^ t * q = 3 * n * 4 ^ s + (4 ^ s - 1) := by
    have h4 := four_pow_gt_one hs
    have hsub : (4 ^ s - 1) + 1 = 4 ^ s := by omega
    nlinarith only [hV, hsub]
  have hconst : 3 ^ k ∣ 4 ^ s - 1 := by
    have hsub := Nat.dvd_sub hkV hkN
    simpa only [hVeq, Nat.add_sub_cancel_left] using hsub
  have hne : 4 ^ s - 1 ≠ 0 := by have := four_pow_gt_one hs; omega
  have hkval : k ≤ 1 + multiplicity 3 s := by
    have hbound := (Nat.pow_dvd_iff_le_multiplicity
      (by decide : (3 : ℕ) ≠ 1) hne).mp hconst
    rwa [sibling_constant_multiplicity s hs] at hbound
  have haDiv : 3 ^ multiplicity 3 s ∣ s :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1)
      (Nat.ne_of_gt hs)).mpr le_rfl
  have haLt : multiplicity 3 s < s :=
    (nat_lt_three_pow _).trans_le (Nat.le_of_dvd hs haDiv)
  have hJval : J ≤ multiplicity 3 s := by
    dsimp only [k] at hkval
    omega
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1)
    (Nat.ne_of_gt hs)).mpr hJval

/-- Every successful initial sibling switch has double-exponential height in its
initial ternary depth. No bound on the sibling search clock is imposed. -/
theorem initial_sibling_barrier {n J s t q : ℕ}
    (hJ : 0 < J) (hs : 0 < s) (ht : 3 ≤ t) (hq : 0 < q)
    (hdiv : 3 ^ J ∣ n)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ t * q + 1)
    (hsmall : 2 ^ (t - 2) * q ≤ n) :
    3 ^ J ∣ s ∧ 3 * s < t ∧ 2 ^ (3 * 3 ^ J - 1) ≤ n := by
  have hgap := successful_switch_count_gap hs ht hV hsmall
  have hts : s < t := by rcases hgap with h | h <;> omega
  have hres := successful_switch_sibling_resonance hs hdiv hts hV
  have hlo : 3 ^ J ≤ s := Nat.le_of_dvd hs hres
  have hthree : 3 ≤ (3 : ℕ) ^ J := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hJ
  have hstrong : 3 * s < t := by rcases hgap with h | h <;> omega
  have hexp : 3 * 3 ^ J - 1 ≤ t - 2 := by omega
  have hpow : 2 ^ (3 * 3 ^ J - 1) ≤ (2 : ℕ) ^ (t - 2) :=
    Nat.pow_le_pow_right (by decide) hexp
  exact ⟨hres, hstrong, hpow.trans ((Nat.le_mul_of_pos_right _ hq).trans hsmall)⟩

/-- In particular every multiple of 3^J below the protected CRT height scale is
immune to every initial sibling switch, however long its visitor word is. -/
theorem no_initial_switch_below_six_pow {n J s t q : ℕ}
    (hJ : 0 < J) (hs : 0 < s) (ht : 3 ≤ t) (hq : 0 < q)
    (hdiv : 3 ^ J ∣ n) (hn : n < 6 ^ J)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ t * q + 1) :
    ¬ 2 ^ (t - 2) * q ≤ n := by
  intro hsmall
  have hbound := (initial_sibling_barrier hJ hs ht hq hdiv hV hsmall).2.2
  have hexp : 3 * J ≤ 3 * 3 ^ J - 1 := by
    have h := nat_lt_three_pow J
    omega
  have h6 : (6 : ℕ) ^ J ≤ 2 ^ (3 * J) := by
    calc
      _ ≤ (8 : ℕ) ^ J := Nat.pow_le_pow_left (by decide) J
      _ = 2 ^ (3 * J) := by rw [pow_mul]; rfl
  have h2 : (2 : ℕ) ^ (3 * J) ≤ 2 ^ (3 * 3 ^ J - 1) :=
    Nat.pow_le_pow_right (by decide) hexp
  exact (not_lt_of_ge ((h6.trans h2).trans hbound)) hn

end CollatzConjecture.InitialSiblingBarrier


/-! Exact power-cost arithmetic for the initial sibling switch.
No Collatz dynamics or ternary valuation result is used here. -/

namespace CollatzConjecture.SiblingFourCost

theorem sixtyfour_pow_add_four_pow_le_eightyone_pow_succ (r : ℕ) :
    (64 : ℕ) ^ (r + 1) + 4 ^ (r + 1) ≤ 81 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ (64 : ℕ) (r + 1), pow_succ (4 : ℕ) (r + 1),
      pow_succ (81 : ℕ) (r + 1)]
    calc
      (64 : ℕ) ^ (r + 1) * 64 + 4 ^ (r + 1) * 4 ≤
          64 ^ (r + 1) * 81 + 4 ^ (r + 1) * 81 :=
        Nat.add_le_add
          (Nat.mul_le_mul_left _ (by decide : (64 : ℕ) ≤ 81))
          (Nat.mul_le_mul_left _ (by decide : (4 : ℕ) ≤ 81))
      _ = (64 ^ (r + 1) + 4 ^ (r + 1)) * 81 := by ring
      _ ≤ 81 ^ (r + 1) * 81 := Nat.mul_le_mul_right 81 ih

theorem sixtyfour_pow_add_four_pow_le_eightyone_pow {s : ℕ} (hs : 1 ≤ s) :
    (64 : ℕ) ^ s + 4 ^ s ≤ 81 ^ s := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hs
  have hsr : s = r + 1 := by omega
  rw [hsr]
  exact sixtyfour_pow_add_four_pow_le_eightyone_pow_succ r

theorem four_times_cost_eq {s : ℕ} (hs : 1 ≤ s) :
    4 * (4 ^ s * 2 ^ (4 * s - 2)) = (64 : ℕ) ^ s := by
  have he : 4 * s - 2 + 2 = 4 * s := by omega
  calc
    4 * (4 ^ s * 2 ^ (4 * s - 2)) =
        4 ^ s * (2 ^ (4 * s - 2) * 2 ^ (2 : ℕ)) := by ring
    _ = 4 ^ s * 2 ^ (4 * s) := by rw [← pow_add, he]
    _ = (4 : ℕ) ^ s * 16 ^ s := by rw [pow_mul]; norm_num
    _ = 64 ^ s := by rw [← mul_pow]; norm_num

theorem four_clock_cost_bound {s : ℕ} (hs : 1 ≤ s) :
    3 * 4 ^ s * 2 ^ (4 * s - 2) + 4 ^ s ≤ (3 : ℕ) ^ (4 * s) := by
  calc
    3 * 4 ^ s * 2 ^ (4 * s - 2) + 4 ^ s ≤
        4 * (4 ^ s * 2 ^ (4 * s - 2)) + 4 ^ s := by
      calc
        3 * 4 ^ s * 2 ^ (4 * s - 2) + 4 ^ s =
            3 * (4 ^ s * 2 ^ (4 * s - 2)) + 4 ^ s := by ring
        _ ≤ 4 * (4 ^ s * 2 ^ (4 * s - 2)) + 4 ^ s :=
          Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (by decide : (3 : ℕ) ≤ 4)) _
    _ = 64 ^ s + 4 ^ s := by rw [four_times_cost_eq hs]
    _ ≤ 81 ^ s := sixtyfour_pow_add_four_pow_le_eightyone_pow hs
    _ = (3 : ℕ) ^ (4 * s) := by rw [pow_mul]; norm_num

/-- At t=4s, every positive q satisfying the reference equation gives a
smaller initial visitor; no additional lower threshold on q is needed. -/
theorem four_clock_smallness {s n q : ℕ} (hs : 1 ≤ s) (hq : 0 < q)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ (4 * s) * q + 1) :
    2 ^ (4 * s - 2) * q ≤ n := by
  have hcost := four_clock_cost_bound hs
  have hcostq := Nat.mul_le_mul_right q hcost
  have hqmul : 4 ^ s ≤ 4 ^ s * q := Nat.le_mul_of_pos_right _ hq
  have hmul : (3 * 4 ^ s) * (2 ^ (4 * s - 2) * q) ≤ (3 * 4 ^ s) * n := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (by positivity : 0 < 3 * (4 : ℕ) ^ s)

theorem four_clock_visitor_lt {s n q : ℕ} (hs : 1 ≤ s) (hq : 0 < q)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ (4 * s) * q + 1) :
    2 ^ (4 * s - 2) * q - 1 < n := by
  have hsmall := four_clock_smallness hs hq hV
  have hpositive : 0 < 2 ^ (4 * s - 2) * q := by positivity
  omega

end CollatzConjecture.SiblingFourCost

namespace CollatzConjecture.InitialSiblingDepth

set_option maxHeartbeats 2000000

/-- Every binary class supports an integral initial sibling certificate.
The bounds are on an actual positive representative, not a 3-adic point. -/
theorem exists_sibling_equation (s t F rho : ℕ) (_hs : 0 < s)
    (ht : 0 < t) (hrho : rho < 2 ^ F) :
    ∃ n q : ℕ, 0 < n ∧ 0 < q ∧ n % 2 ^ F = rho ∧
      n < 2 * 3 ^ (t - 1) * 2 ^ F ∧ q < 2 * 4 ^ s * 2 ^ F ∧
      4 ^ s * (3 * n + 1) = 3 ^ t * q + 1 := by
  let B := (4 : ℕ) ^ s
  let D := (2 : ℕ) ^ F
  let N := (3 : ℕ) ^ (t - 1)
  let C := (B - 1) / 3
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hBmod : B % 3 = 1 := by simp [B, Nat.pow_mod]
  have hBC : B = 3 * C + 1 := by dsimp [C]; omega
  have hCB : C < B := by omega
  have hcop : Nat.Coprime N (B * D) :=
    (((show Nat.Coprime 3 4 by decide).pow_left (t - 1)).pow_right s).mul_right
      (((show Nat.Coprime 3 2 by decide).pow_left (t - 1)).pow_right F)
  let r := Nat.chineseRemainder hcop 0 (C + B * rho)
  let A := (r : ℕ) + N * (B * D)
  have hrlt : (r : ℕ) < N * (B * D) :=
    Nat.chineseRemainder_lt_mul hcop _ _ (by positivity) (by positivity)
  have hElt : C + B * rho < B * D := by
    have hmul := Nat.mul_le_mul_left B (show rho + 1 ≤ D by exact hrho)
    nlinarith
  have hNdiv : N ∣ A := by
    exact dvd_add (Nat.modEq_zero_iff_dvd.mp r.property.1) ⟨B * D, rfl⟩
  obtain ⟨q, hq⟩ := hNdiv
  have hAmod : A % (B * D) = C + B * rho := by
    have hrmod : (r : ℕ) % (B * D) = C + B * rho := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hElt] using r.property.2
    dsimp [A]
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero,
      Nat.zero_mod, add_zero, Nat.mod_mod] using hrmod
  have hArep : A = C + B * rho + (B * D) * (A / (B * D)) := by
    rw [← hAmod]
    exact (Nat.mod_add_div A (B * D)).symm
  let n := rho + D * (A / (B * D))
  have hAn : A = C + B * n := by dsimp [n]; nlinarith [hArep]
  have hAlo : N * (B * D) ≤ A := by dsimp [A]; omega
  have hAhi : A < 2 * N * (B * D) := by dsimp [A]; nlinarith
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hAlo
  have hqpos : 0 < q := by nlinarith [hq]
  have hnpos : 0 < n := by
    have hBD : B ≤ B * D := by nlinarith
    have hBA : B ≤ A := le_trans (le_trans hBD
      (Nat.le_mul_of_pos_left (B * D) hNpos)) hAlo
    nlinarith
  have hnmod : n % 2 ^ F = rho := by
    change (rho + D * (A / (B * D))) % D = rho
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul,
      Nat.zero_mod, add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hrho
  have hnhi : n < 2 * N * D := by nlinarith
  have hqhi : q < 2 * B * D := by nlinarith [hq]
  have hpow : (3 : ℕ) ^ t = 3 * N := by
    dsimp [N]
    calc
      (3 : ℕ) ^ t = 3 ^ ((t - 1) + 1) := congrArg (fun a : ℕ => 3 ^ a) (by omega)
      _ = _ := by rw [pow_succ]; ring
  refine ⟨n, q, hnpos, hqpos, hnmod, hnhi, hqhi, ?_⟩
  change B * (3 * n + 1) = 3 ^ t * q + 1
  calc
    B * (3 * n + 1) = 3 * (C + B * n) + 1 := by rw [hBC]; ring
    _ = 3 * A + 1 := by rw [hAn]
    _ = 3 ^ t * q + 1 := by rw [hq, hpow]; ring

#print axioms exists_sibling_equation

end CollatzConjecture.InitialSiblingDepth

/-!
# An exact unequal-depth initial-sibling merger
A single affine word formula certifies all intermediate integer divisions.
The exponents below are in forward order from the smaller visitor.
-/

namespace CollatzConjecture.InitialSiblingMerger

open Function

private theorem shortcut_double (v : ℕ) : shortcutStep (2 * v) = v := by
  rw [shortcutStep, ite_eq_left (even_two_mul v)]
  omega

private theorem shortcut_halving (k v : ℕ) :
    shortcutStep^[k] (2 ^ k * v) = v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ]
    rw [show 2 ^ k * 2 * v = 2 * (2 ^ k * v) by ring, shortcut_double, ih]

/-- Every positive affine division exponent is an actual shortcut clock. -/
theorem shortcut_of_affine_step {a x y : ℕ} (ha : 0 < a)
    (hstep : 2 ^ a * y = 3 * x + 1) :
    shortcutStep^[a] x = y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hpair : 2 * (2 ^ k * y) = 3 * x + 1 := by
    rw [← hstep, pow_succ]
    ring
  have hx : ¬Even x := by rw [Nat.even_iff]; omega
  have hfirst : shortcutStep x = 2 ^ k * y := by
    rw [shortcutStep, ite_eq_right hx]
    omega
  rw [iterate_succ_apply, hfirst, shortcut_halving]

/-- The sum of the division exponents is the exact shortcut clock of an affine word. -/
theorem shortcut_of_affineWord {w : List ℕ} {x y : ℕ} (h : AffineWord w x y)
    (hpos : ∀ a ∈ w, 0 < a) :
    shortcutStep^[w.sum] x = y := by
  induction h with
  | nil => simp
  | @cons a w x y z hstep _ ih =>
    have hfirst := shortcut_of_affine_step (hpos a (by simp)) hstep
    simp only [List.sum_cons]
    rw [Nat.add_comm a w.sum, iterate_add_apply, hfirst]
    exact ih (fun b hb => hpos b (List.mem_cons_of_mem a hb))

def siblingWord (s t : ℕ) : List ℕ :=
  List.replicate (t - 3) 1 ++ [2, 1, 2 * s - 1]

theorem siblingWord_length (s t : ℕ) (ht : 3 ≤ t) :
    (siblingWord s t).length = t := by
  simp [siblingWord]; omega

theorem siblingWord_sum (s t : ℕ) (hs : 1 ≤ s) (ht : 3 ≤ t) :
    (siblingWord s t).sum = t + 2 * s - 1 := by
  simp [siblingWord]
  omega

theorem siblingWord_positive (s t : ℕ) (hs : 1 ≤ s) :
    ∀ a ∈ siblingWord s t, 0 < a := by
  intro a ha
  simp [siblingWord] at ha
  omega

private theorem numerator_ones (r : ℕ) :
    wordNumerator (List.replicate r 1) + 2 ^ r = 3 ^ r := by
  induction r with
  | zero => simp [wordNumerator]
  | succ r ih =>
    simp only [List.replicate_succ, wordNumerator, List.length_replicate, pow_one]
    rw [pow_succ, pow_succ]
    nlinarith

private theorem siblingWord_numerator_raw (s r : ℕ) :
    wordNumerator (List.replicate r 1 ++ [2, 1, 2 * s - 1]) =
      3 ^ (r + 3) + 2 ^ (r + 1) := by
  have htail : wordNumerator [2, 1, 2 * s - 1] = 29 := by
    norm_num [wordNumerator]
  have hlen : ([2, 1, 2 * s - 1] : List ℕ).length = 3 := rfl
  have hsum : (List.replicate r (1 : ℕ)).sum = r := by simp
  have h3 : (3 : ℕ) ^ (r + 3) = 27 * 3 ^ r := by
    rw [pow_add]
    norm_num; ring
  have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  rw [wordNumerator_append, htail, hlen, hsum, h3, h2]
  norm_num
  nlinarith [numerator_ones r]

theorem siblingWord_numerator (s t : ℕ) (ht : 3 ≤ t) :
    wordNumerator (siblingWord s t) = 3 ^ t + 2 ^ (t - 2) := by
  have heq : t = (t - 3) + 3 := by omega
  have hpred : (t - 3) + 1 = t - 2 := by omega
  simpa only [siblingWord, ← heq, hpred] using siblingWord_numerator_raw s (t - 3)

private theorem ordinary_odd_pair {n : ℕ} (hn : ¬Even n) :
    2 * shortcutStep n = 3 * n + 1 := by
  rw [shortcutStep, ite_eq_right hn]
  rw [Nat.even_iff] at hn
  omega

private theorem clock_power (s t : ℕ) (ht : 3 ≤ t) :
    2 ^ (t + 2 * s - 1) = 2 ^ (t - 2) * 4 ^ s * 2 := by
  have heq : t + 2 * s - 1 = (t - 2) + (2 * s + 1) := by omega
  rw [heq, pow_add, pow_succ, pow_mul]
  norm_num; ring

/-- The exact word realizes the actual merger. No extra divisibility hypotheses
are hidden: the ledger's affine formula theorem supplies every intermediate state. -/
theorem initial_sibling_affineWord {s t q n z : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t)
    (hn : ¬Even n) (hshape : z + 1 = 2 ^ (t - 2) * q)
    (hidentity : 3 ^ t * q + 1 = 4 ^ s * (3 * n + 1)) :
    AffineWord (siblingWord s t) z (shortcutStep n) := by
  apply affineWord_of_formula
  rw [siblingWord_sum s t hs ht, siblingWord_length s t ht,
    siblingWord_numerator s t ht, clock_power s t ht]
  calc
    (2 ^ (t - 2) * 4 ^ s * 2) * shortcutStep n =
        2 ^ (t - 2) * 4 ^ s * (3 * n + 1) := by rw [← ordinary_odd_pair hn]; ring
    _ = 2 ^ (t - 2) * (3 ^ t * q + 1) := by rw [hidentity]; ring
    _ = 3 ^ t * (z + 1) + 2 ^ (t - 2) := by rw [hshape]; ring
    _ = 3 ^ t * z + (3 ^ t + 2 ^ (t - 2)) := by ring

theorem initial_sibling_shortcut {s t q n z : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t)
    (hn : ¬Even n) (hshape : z + 1 = 2 ^ (t - 2) * q)
    (hidentity : 3 ^ t * q + 1 = 4 ^ s * (3 * n + 1)) :
    shortcutStep^[t + 2 * s - 1] z = shortcutStep n := by
  simpa only [siblingWord_sum s t hs ht] using
    shortcut_of_affineWord (initial_sibling_affineWord hs ht hn hshape hidentity)
      (siblingWord_positive s t hs)

theorem initial_sibling_ordinary {s t q n z : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t)
    (hn : ¬Even n) (hshape : z + 1 = 2 ^ (t - 2) * q)
    (hidentity : 3 ^ t * q + 1 = 4 ^ s * (3 * n + 1)) :
    collatzStep^[2 * t + 2 * s - 1] z = collatzStep^[2] n := by
  have hword := iterate_of_affineWord (initial_sibling_affineWord hs ht hn hshape hidentity)
    (siblingWord_positive s t hs)
  have hclock : t + (t + 2 * s - 1) = 2 * t + 2 * s - 1 := by omega
  rw [siblingWord_length s t ht, siblingWord_sum s t hs ht, hclock] at hword
  have htarget : collatzStep^[2] n = shortcutStep n :=
    iterate_collatzStep_of_odd_affine (k := 1) hn (by
      simpa using (ordinary_odd_pair hn).symm)
  exact hword.trans htarget.symm

theorem sibling_start_positive_odd {t q z : ℕ} (ht : 3 ≤ t) (hq : 0 < q)
    (hshape : z + 1 = 2 ^ (t - 2) * q) :
    0 < z ∧ ¬Even z := by
  have hpower : t - 2 = (t - 3) + 1 := by omega
  have hz : z + 1 = 2 * (2 ^ (t - 3) * q) := by
    rw [hshape, hpower, pow_succ]
    ring
  have hp : 0 < 2 ^ (t - 3) * q := by positivity
  constructor
  · omega
  · rw [Nat.even_iff]
    omega

theorem target_odd_of_mod_four {n : ℕ} (hn : n % 4 = 3) :
    ¬Even (shortcutStep n) := by
  have hodd : ¬Even n := by rw [Nat.even_iff]; omega
  rw [shortcutStep, ite_eq_right hodd, Nat.even_iff]
  omega

end CollatzConjecture.InitialSiblingMerger


/-!
# Integration of the initial-sibling barrier and first-step merger family
The combined module supplies InitialSiblingBarrier, InitialSiblingDepth's CRT
construction, SiblingFourCost and InitialSiblingMerger before this body.
-/

namespace CollatzConjecture.InitialSiblingDepth

open Function

private theorem succ_le_three_pow (J : ℕ) : J + 1 ≤ (3 : ℕ) ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [pow_succ]
    nlinarith

/-- The resonant sibling index imposes the same ternary depth on its actual start. -/
theorem ternary_start_divisibility {J s t n q : ℕ}
    (hs : 0 < s) (hres : 3 ^ J ∣ s) (hJt : J + 1 ≤ t)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ t * q + 1) : 3 ^ J ∣ n := by
  have hconst := (InitialSiblingBarrier.three_pow_dvd_sibling_constant J s hs).mpr hres
  obtain ⟨c, hc⟩ := hconst
  have h4pos : 0 < (4 : ℕ) ^ s := by positivity
  have hfour : 4 ^ s = 3 ^ (J + 1) * c + 1 := by omega
  have hsum : 3 ^ t * q = 3 ^ (J + 1) * (c * (3 * n + 1)) + 3 * n := by
    rw [hfour] at hV
    nlinarith only [hV]
  have htotal : 3 ^ (J + 1) ∣ 3 ^ t * q :=
    (pow_dvd_pow (3 : ℕ) hJt).trans (dvd_mul_right _ _)
  rw [hsum] at htotal
  have hleft : 3 ^ (J + 1) ∣ 3 ^ (J + 1) * (c * (3 * n + 1)) :=
    dvd_mul_right _ _
  have hn : 3 ^ (J + 1) ∣ 3 * n := (Nat.dvd_add_iff_right hleft).mpr htotal
  obtain ⟨a, ha⟩ := hn
  refine ⟨a, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (3 : ℕ))
  rw [ha, pow_succ]
  ring

/-- The actual word clock of every descending initial sibling switch is at
least five times its initial ternary power. This is not a bound on all mergers. -/
theorem initial_sibling_clock_lower_bound {n J s t q : ℕ}
    (hJ : 0 < J) (hs : 0 < s) (ht : 3 ≤ t) (hq : 0 < q)
    (hdiv : 3 ^ J ∣ n)
    (hV : 4 ^ s * (3 * n + 1) = 3 ^ t * q + 1)
    (hsmall : 2 ^ (t - 2) * q ≤ n) :
    5 * 3 ^ J ≤ t + 2 * s - 1 := by
  have hbarrier := InitialSiblingBarrier.initial_sibling_barrier hJ hs ht hq hdiv hV hsmall
  have hlow : 3 ^ J ≤ s := Nat.le_of_dvd hs hbarrier.1
  have hcount := hbarrier.2.1
  omega

/-- A remaining-candidate family with target shortcut clock one and exponentially
growing visitor clock. Both exact ordinary clocks are supplied as well. -/
theorem exists_residual_first_step_merger (J F : ℕ) (hJ : 7 ≤ J) (hF : 12 ≤ F) :
    ∃ n z : ℕ, 1 < n ∧ 2 ^ (3 * 3 ^ J - 1) ≤ n ∧
      n < 2 * 3 ^ (4 * 3 ^ J - 1) * 2 ^ F ∧
      n % 2 ^ F = 2 ^ F - 1 ∧ 3 ^ J ∣ n ∧ MixedShortcutCandidate n ∧
      0 < z ∧ z < n ∧
      shortcutStep^[1] n = shortcutStep^[6 * 3 ^ J - 1] z ∧
      collatzStep^[2] n = collatzStep^[10 * 3 ^ J - 1] z ∧ MeetsSmaller n := by
  let s := (3 : ℕ) ^ J
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : 1 ≤ s := hs
  have ht : 3 ≤ 4 * s := by omega
  have hrho : 2 ^ F - 1 < (2 : ℕ) ^ F := by
    have hp : 0 < (2 : ℕ) ^ F := by positivity
    omega
  obtain ⟨n, q, hn, hq, hnmod, hnhi, _, hV⟩ :=
    exists_sibling_equation s (4 * s) F (2 ^ F - 1) hs (by omega) hrho
  have hJs : J + 1 ≤ s := succ_le_three_pow J
  have hJt : J + 1 ≤ 4 * s := by omega
  have hn3 : 3 ^ J ∣ n :=
    ternary_start_divisibility hs (dvd_refl (3 ^ J)) hJt hV
  have hn2 : 2 ^ F ∣ n + 1 := by
    have hrep := Nat.mod_add_div n (2 ^ F)
    rw [hnmod] at hrep
    have hp : 0 < (2 : ℕ) ^ F := by positivity
    have hsub : (2 ^ F - 1) + 1 = (2 : ℕ) ^ F := by omega
    refine ⟨n / 2 ^ F + 1, ?_⟩
    nlinarith only [hrep, hsub]
  have h4096 : 4096 ∣ n + 1 := (pow_dvd_pow (2 : ℕ) hF).trans hn2
  have h2187 : 2187 ∣ n := (pow_dvd_pow (3 : ℕ) hJ).trans hn3
  have hlarge : 2187 ≤ n := Nat.le_of_dvd hn h2187
  have hcandidate : MixedShortcutCandidate n := mixedShortcutCandidate_of_dvd h4096 h2187
  have hnOdd : ¬Even n := by
    rw [Nat.even_iff]
    obtain ⟨a, ha⟩ := h4096
    omega
  let z := 2 ^ (4 * s - 2) * q - 1
  have hprod : 0 < 2 ^ (4 * s - 2) * q := by positivity
  have hshape : z + 1 = 2 ^ (4 * s - 2) * q :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt hprod)
  obtain ⟨hz, _⟩ := InitialSiblingMerger.sibling_start_positive_odd ht hq hshape
  have hsmall := SiblingFourCost.four_clock_smallness hs1 hq hV
  have hzlt : z < n := by omega
  have hheight := (InitialSiblingBarrier.initial_sibling_barrier
    (by omega : 0 < J) hs ht hq hn3 hV hsmall).2.2
  have hshortcut := InitialSiblingMerger.initial_sibling_shortcut hs1 ht hnOdd hshape hV.symm
  have hord := InitialSiblingMerger.initial_sibling_ordinary hs1 ht hnOdd hshape hV.symm
  have hclock : 4 * s + 2 * s - 1 = 6 * s - 1 := by omega
  have hordclock : 2 * (4 * s) + 2 * s - 1 = 10 * s - 1 := by omega
  have hshortcut' : shortcutStep^[1] n = shortcutStep^[6 * s - 1] z := by
    simpa only [iterate_one, hclock] using hshortcut.symm
  have hord' : collatzStep^[2] n = collatzStep^[10 * s - 1] z := by
    simpa only [hordclock] using hord.symm
  exact ⟨n, z, by omega, hheight, hnhi, hnmod, hn3, hcandidate, hz, hzlt,
    hshortcut', hord', ⟨z, 2, 10 * s - 1, hz, hzlt, hord'⟩⟩

end CollatzConjecture.InitialSiblingDepth


namespace CollatzConjecture.InitialSiblingDepth

/-- Actual residual candidates can defeat every initial sibling switch at once.
The quantifiers allow arbitrarily long words, not only a bounded search. -/
theorem protected_candidates_without_initial_switch (J : ℕ) (hJ : 12 ≤ J) :
    ∃ n : ℕ, 3 ^ J ≤ n ∧ n < 6 ^ J ∧ MixedShortcutCandidate n ∧
      ShortcutClockProtected J J n ∧
      ¬ ∃ s t q : ℕ, 0 < s ∧ 3 ≤ t ∧ 0 < q ∧
        4 ^ s * (3 * n + 1) = 3 ^ t * q + 1 ∧
        2 ^ (t - 2) * q ≤ n := by
  obtain ⟨n, hn, hlt, htwo, hthree⟩ :=
    exists_dyadic_ternary_class J J (by omega)
  have hproduct : (2 : ℕ) ^ J * 3 ^ J = 6 ^ J := by rw [← mul_pow]; rfl
  have hnupper : n < 6 ^ J := by simpa only [hproduct] using hlt
  have h4096 : 4096 ∣ n + 1 := (pow_dvd_pow (2 : ℕ) hJ).trans htwo
  have h2187 : 2187 ∣ n :=
    (pow_dvd_pow (3 : ℕ) (by omega : 7 ≤ J)).trans hthree
  refine ⟨n, Nat.le_of_dvd hn hthree, hnupper,
    mixedShortcutCandidate_of_dvd h4096 h2187,
    shortcutClockProtected_of_dvd hn htwo hthree, ?_⟩
  rintro ⟨s, t, q, hs, ht, hq, hV, hsmall⟩
  exact (InitialSiblingBarrier.no_initial_switch_below_six_pow
    (by omega : 0 < J) hs ht hq hthree hnupper hV) hsmall

end CollatzConjecture.InitialSiblingDepth

#print axioms CollatzConjecture.InitialSiblingBarrier.initial_sibling_barrier

#print axioms CollatzConjecture.InitialSiblingDepth.initial_sibling_clock_lower_bound

#print axioms CollatzConjecture.InitialSiblingDepth.protected_candidates_without_initial_switch

#print axioms CollatzConjecture.InitialSiblingDepth.exists_residual_first_step_merger
