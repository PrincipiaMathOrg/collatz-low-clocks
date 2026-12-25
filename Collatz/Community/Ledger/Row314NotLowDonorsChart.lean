import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314VirtualLocalRays
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Offset24210Muse
import Collatz.Community.Ledger.Row314InitialArmTransfer

namespace CollatzConjecture.Row314NotLowDonorsChart
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314JointInterior
open Row314FootInterior (Receipt)

set_option maxRecDepth 40000
set_option maxHeartbeats 80000000

/-- Chart-compatible parameters for the offset-24210 Mark chart (n-1ba7e990f4,
n-612a82073a): `t = 11117 + 32768*u`, `C = 9450802 + 254803968*t`. -/
def B0 : ℕ := 9450802 + 254803968 * 11117
def dB : ℕ := 254803968 * 32768
def chartC (u : ℕ) : ℕ := B0 + dB * u

theorem chartC_eq (u : ℕ) :
    chartC u = Offset24210Muse.CC (11117 + 32768 * u) := by
  simp only [chartC, B0, dB, Offset24210Muse.CC]
  ring

/-- Ray exclusion from the landed `gcd_excl`: if the chart base `B0` and the
ray intercept `A` already differ modulo `gcd dB B`, no chart point `B0+dB*u`
equals a ray point `A+B*s`. -/
theorem ray_ne {A B : ℕ}
    (h : B0 % Nat.gcd dB B ≠ A % Nat.gcd dB B) {u s : ℕ}
    (eq : B0 + dB * u = A + B * s) : False := by
  have h1 := Row314InitialArmTransfer.gcd_excl (q := B) (x := A) (w := u) h
  apply h1
  rw [eq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]

/-- DirectSupport exclusion on the chart line: each of the 13 catalogue rays
is gcd-incompatible with `chartC u` for every `u`. -/
theorem not_directSupport (u : ℕ) :
    ¬ Row314DirectSupport.Donors (chartC u) := by
  intro h
  generalize hb : chartC u = b at h
  cases h with
  | gate0 s => simp only [chartC, B0, dB] at hb; omega
  | gate1 s => simp only [chartC, B0, dB] at hb; omega
  | gate2 s => simp only [chartC, B0, dB] at hb; omega
  | gate3 s => simp only [chartC, B0, dB] at hb; omega
  | gate4 s => simp only [chartC, B0, dB] at hb; omega
  | gate5 s => simp only [chartC, B0, dB] at hb; omega
  | gate6 s => simp only [chartC, B0, dB] at hb; omega
  | gate7 s => simp only [chartC, B0, dB] at hb; omega
  | gate8 s => simp only [chartC, B0, dB] at hb; omega
  | gate9 s => simp only [chartC, B0, dB] at hb; omega
  | gate10 s => simp only [chartC, B0, dB] at hb; omega
  | gate11 s => simp only [chartC, B0, dB] at hb; omega
  | gate12 s => simp only [chartC, B0, dB] at hb; omega

/-- The 76 VirtualLocalRays rays (7 `Used` offsets over the five
`Row314JointCheap` books), as intercept/slope pairs. -/
def vrays : List (ℕ × ℕ) :=
  (Row314JointCheap.book729_212.map fun g =>
    (g.form.constant + g.form.slope * 18236, g.form.slope * 16384)) ++
  (Row314JointCheap.book729_131.map fun g =>
    (g.form.constant + g.form.slope * 21877, g.form.slope * 16384)) ++
  (Row314JointCheap.book729_218.map fun g =>
    (g.form.constant + g.form.slope * 22214, g.form.slope * 16384)) ++
  (Row314JointCheap.book729_653.map fun g =>
    (g.form.constant + g.form.slope * 23899, g.form.slope * 16384)) ++
  (Row314JointCheap.book729_653.map fun g =>
    (g.form.constant + g.form.slope * 3011, g.form.slope * 2048)) ++
  (Row314JointCheap.book729_131.map fun g =>
    (g.form.constant + g.form.slope * 3037, g.form.slope * 2048)) ++
  (Row314JointCheap.book729_185.map fun g =>
    (g.form.constant + g.form.slope * 24911, g.form.slope * 16384))

theorem vrays_ok :
    vrays.all (fun p => decide (B0 % Nat.gcd dB p.2 ≠ p.1 % Nat.gcd dB p.2)) = true := by
  decide +kernel

/-- VirtualLocalRays exclusion on the chart line. -/
theorem not_virtualLocal (u : ℕ) :
    ¬ Row314VirtualLocalRays.Donors (chartC u) := by
  rintro ⟨gs, a, d, used, g, hg, s, heq⟩
  cases used with
  | u23748 =>
    have hmem : (g.form.constant + g.form.slope * 18236, g.form.slope * 16384) ∈ vrays := by
      unfold vrays
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    have hgcd := of_decide_eq_true (List.all_eq_true.mp vrays_ok _ hmem)
    have hv : value g.form (18236 + 16384 * s)
        = g.form.constant + g.form.slope * (18236 + 16384 * s) := rfl
    rw [hv] at heq
    refine ray_ne (u := u) (s := s) hgcd ?_
    have h2 := heq
    simp only [chartC] at h2
    linear_combination h2
  | u70404 =>
    have hmem : (g.form.constant + g.form.slope * 21877, g.form.slope * 16384) ∈ vrays := by
      unfold vrays
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    have hgcd := of_decide_eq_true (List.all_eq_true.mp vrays_ok _ hmem)
    have hv : value g.form (21877 + 16384 * s)
        = g.form.constant + g.form.slope * (21877 + 16384 * s) := rfl
    rw [hv] at heq
    refine ray_ne (u := u) (s := s) hgcd ?_
    have h2 := heq
    simp only [chartC] at h2
    linear_combination h2
  | u74724 =>
    have hmem : (g.form.constant + g.form.slope * 22214, g.form.slope * 16384) ∈ vrays := by
      unfold vrays
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    have hgcd := of_decide_eq_true (List.all_eq_true.mp vrays_ok _ hmem)
    have hv : value g.form (22214 + 16384 * s)
        = g.form.constant + g.form.slope * (22214 + 16384 * s) := rfl
    rw [hv] at heq
    refine ray_ne (u := u) (s := s) hgcd ?_
    have h2 := heq
    simp only [chartC] at h2
    linear_combination h2
  | u96324 =>
    have hmem : (g.form.constant + g.form.slope * 23899, g.form.slope * 16384) ∈ vrays := by
      unfold vrays
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    have hgcd := of_decide_eq_true (List.all_eq_true.mp vrays_ok _ hmem)
    have hv : value g.form (23899 + 16384 * s)
        = g.form.constant + g.form.slope * (23899 + 16384 * s) := rfl
    rw [hv] at heq
    refine ray_ne (u := u) (s := s) hgcd ?_
    have h2 := heq
    simp only [chartC] at h2
    linear_combination h2
  | u98916 =>
    have hmem : (g.form.constant + g.form.slope * 3011, g.form.slope * 2048) ∈ vrays := by
      unfold vrays
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    have hgcd := of_decide_eq_true (List.all_eq_true.mp vrays_ok _ hmem)
    have hv : value g.form (3011 + 2048 * s)
        = g.form.constant + g.form.slope * (3011 + 2048 * s) := rfl
    rw [hv] at heq
    refine ray_ne (u := u) (s := s) hgcd ?_
    have h2 := heq
    simp only [chartC] at h2
    linear_combination h2
  | u101508 =>
    have hmem : (g.form.constant + g.form.slope * 3037, g.form.slope * 2048) ∈ vrays := by
      unfold vrays
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    have hgcd := of_decide_eq_true (List.all_eq_true.mp vrays_ok _ hmem)
    have hv : value g.form (3037 + 2048 * s)
        = g.form.constant + g.form.slope * (3037 + 2048 * s) := rfl
    rw [hv] at heq
    refine ray_ne (u := u) (s := s) hgcd ?_
    have h2 := heq
    simp only [chartC] at h2
    linear_combination h2
  | u109284 =>
    have hmem : (g.form.constant + g.form.slope * 24911, g.form.slope * 16384) ∈ vrays := by
      unfold vrays
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    have hgcd := of_decide_eq_true (List.all_eq_true.mp vrays_ok _ hmem)
    have hv : value g.form (24911 + 16384 * s)
        = g.form.constant + g.form.slope * (24911 + 16384 * s) := rfl
    rw [hv] at heq
    refine ray_ne (u := u) (s := s) hgcd ?_
    have h2 := heq
    simp only [chartC] at h2
    linear_combination h2

/-- All 56 `PathData` receipt books of `Row314JointInterior`. -/
def interiorBooks : List (List Receipt) :=
  [b4608_1202, b4608_2738, b13824_178, b13824_10930, b13824_12466,
    b13824_11442, b13824_12978, b13824_4274, b13824_8882, b41472_18610,
    b41472_9394, b41472_23218, b41472_37042, b41472_1714, b41472_15538,
    b41472_17074, b41472_7858, b41472_21682, b41472_35506, b41472_28338,
    b41472_16050, b41472_29874, b41472_6834, b41472_3762, b41472_17586,
    b41472_22194, b41472_13490, b41472_41138, b41472_100, b41472_9316,
    b41472_23140, b41472_2404, b41472_30052, b41472_34660, b41472_19684,
    b41472_33508, b41472_10468, b41472_31204, b41472_12772, b41472_26596,
    b41472_40420, b124416_46258, b124416_73906, b124416_115378, b124416_6322,
    b124416_89266, b124416_20146, b124416_103090, b124416_33970, b124416_44722,
    b124416_86194, b124416_113842, b124416_42162, b124416_60594, b124416_32946,
    b124416_9906, b124416_51378, b124416_23730, b124416_65202, b124416_106674,
    b124416_37554, b124416_79026, b124416_20658, b124416_103602, b124416_75954,
    b124416_31410, b124416_114354, b124416_8370, b124416_49842, b124416_77490,
    b124416_27314]

theorem pathData_mem {rs : List Receipt} (h : PathData rs) : rs ∈ interiorBooks := by
  cases h <;> simp [interiorBooks]

/-- The 576 JointInterior receipt gate forms, flattened. -/
def interiorForms : List Form := interiorBooks.flatten.map (fun r => r.gate.form)

theorem interior_ok :
    interiorForms.all
      (fun F => decide (B0 % Nat.gcd dB F.slope ≠ F.constant % Nat.gcd dB F.slope))
      = true := by
  decide +kernel

/-- JointInterior exclusion on the chart line: every receipt congruence
`b % slope = constant % slope` is gcd-incompatible with `chartC u`. -/
theorem not_jointInterior (u : ℕ) :
    ¬ Row314JointInterior.Donors (chartC u) := by
  rintro ⟨rs, path, r, mem, eq⟩
  have hmem : r.gate.form ∈ interiorForms := by
    apply List.mem_map.mpr
    exact ⟨r, List.mem_flatten.mpr ⟨rs, pathData_mem path, mem⟩, rfl⟩
  have hgcd := of_decide_eq_true (List.all_eq_true.mp interior_ok _ hmem)
  exact Row314InitialArmTransfer.gcd_excl hgcd eq

/-- `¬LowDonors (chartC u)` from the three unconditional component exclusions
and the remaining `Called` exclusion, kept as an explicit hypothesis.
`Row314LocalizedFootprints.LowDonors` is the four-way disjunction
`Called ∨ JointInterior.Donors ∨ DirectSupport.Donors ∨ VirtualLocalRays.Donors`. -/
theorem not_lowDonors (u : ℕ)
    (hcalled : ¬ Row314FootCallerCheap.Called (chartC u)) :
    ¬ Row314LocalizedFootprints.LowDonors (chartC u) := by
  intro h
  unfold Row314LocalizedFootprints.LowDonors at h
  rcases h with c | i | d | v
  · exact hcalled c
  · exact not_jointInterior u i
  · exact not_directSupport u d
  · exact not_virtualLocal u v

/-- On the chart line, `Keep` at `C` collapses to `Foot C` once the `Called`
exclusion is supplied (via the landed `Offset24210Muse.keep_iff_cc`). -/
theorem keep_iff_foot (u : ℕ)
    (hcalled : ¬ Row314FootCallerCheap.Called (chartC u)) :
    Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors
        (Offset24210Muse.CC (11117 + 32768 * u))
      ↔ Row314FootRank.Foot (Offset24210Muse.CC (11117 + 32768 * u)) := by
  have hnl : ¬ Row314LocalizedFootprints.LowDonors
      (Offset24210Muse.CC (11117 + 32768 * u)) := by
    rw [← chartC_eq u]
    exact not_lowDonors u hcalled
  rw [Offset24210Muse.keep_iff_cc]
  simp [hnl]

#print axioms not_directSupport
#print axioms not_virtualLocal
#print axioms not_jointInterior
#print axioms not_lowDonors
#print axioms keep_iff_foot
end CollatzConjecture.Row314NotLowDonorsChart
