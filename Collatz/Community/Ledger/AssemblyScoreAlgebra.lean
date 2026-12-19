import Mathlib

/-!
# Assembly score algebra

Abstract finite lemmas (thinking-g 631e slices 1-2, n-509452c4f2 /
n-d96089f96b; part lean-e09d10846c20). No census or kernel data;
persistence is NOT established.

For row-stochastic kernels on `Fin n`, a donor family `Pk`, and an
assembly `R` taking each state's row from the donor chosen for its group:
(1) `R` is row-stochastic;
(2) refinement monotonicity: if the `Q` grouping refines the `P` grouping
    (via `φ`) and the `Q` donor choice minimises the `mu`-weighted group
    score over all donors, then the `Q` score is at most the `P` score;
(3) TV-osc: `|(Pb g - R g) s| ≤ TV_s * osc g`, with `mu`-weighted
    corollary;
(4) telescoping split and bound for
    `sum_{k<m} law_{m-1-k} . ((Pb - R) R^k f)`.
-/

namespace AssemblyScore

open Finset

variable {n : ℕ} [NeZero n]

/-- Row-stochastic kernel: nonnegative entries, row sums one. -/
def RowStochastic (K : Fin n → Fin n → ℝ) : Prop :=
  (∀ s t, 0 ≤ K s t) ∧ ∀ s, ∑ t, K s t = 1

/-- Action of a kernel on functions. -/
def act (K : Fin n → Fin n → ℝ) (h : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, K i j * h j

/-- Iterated kernel action `K^m h`. -/
def actIter (K : Fin n → Fin n → ℝ) (m : ℕ) (h : Fin n → ℝ) : Fin n → ℝ :=
  (act K)^[m] h

/-- Oscillation `max h - min h`. -/
noncomputable def osc (h : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h -
    Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h

/-- Half-L1 total variation between rows `Pb s` and `R s`. -/
noncomputable def tv (Pb R : Fin n → Fin n → ℝ) (s : Fin n) : ℝ :=
  (1 / 2) * ∑ t, |Pb s t - R s t|

/-- Assembly: state `s` takes its row from donor `choice (group s)`. -/
def assemble {ι κ : Type*} (group : Fin n → ι) (choice : ι → κ)
    (Pk : κ → Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun s t => Pk (choice (group s)) s t

/-- `mu`-weighted assembly score against reference kernel `Pb`. -/
def score {ι κ : Type*} (mu : Fin n → ℝ) (Pb : Fin n → Fin n → ℝ)
    (Pk : κ → Fin n → Fin n → ℝ) (group : Fin n → ι) (choice : ι → κ)
    (f : Fin n → ℝ) : ℝ :=
  ∑ s, mu s * |act Pb f s - act (Pk (choice (group s))) f s|

lemma osc_nonneg (h : Fin n → ℝ) : 0 ≤ osc h := by
  unfold osc
  have h1 : Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h ≤ h 0 :=
    Finset.inf'_le h (Finset.mem_univ 0)
  have h2 : h 0 ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h :=
    Finset.le_sup' h (Finset.mem_univ 0)
  linarith

lemma abs_sub_mid_le (h : Fin n → ℝ) (i : Fin n) :
    |h i - (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h +
      Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h) / 2| ≤ osc h / 2 := by
  have h1 : h i ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h :=
    Finset.le_sup' h (Finset.mem_univ i)
  have h2 : Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h ≤ h i :=
    Finset.inf'_le h (Finset.mem_univ i)
  unfold osc
  rw [abs_le]
  constructor <;> linarith

/-- (1) An assembly of row-stochastic donors is row-stochastic. -/
theorem assemble_rowStochastic {ι κ : Type*} (group : Fin n → ι)
    (choice : ι → κ) (Pk : κ → Fin n → Fin n → ℝ)
    (hPk : ∀ k, RowStochastic (Pk k)) :
    RowStochastic (assemble group choice Pk) := by
  constructor
  · intro s t
    exact (hPk (choice (group s))).1 s t
  · intro s
    exact (hPk (choice (group s))).2 s

/-- (2) Refinement monotonicity. The `Q` grouping refines the `P` grouping
via `φ` (`groupP = φ ∘ groupQ`), and `choiceQ` minimises each `Q`-group's
`mu`-weighted score over all donors. Then `Q`-score ≤ `P`-score for any
`choiceP`. -/
theorem refinement_score_le {ιQ ιP κ : Type*} [Fintype ιQ] [DecidableEq ιQ]
    (mu : Fin n → ℝ) (Pb : Fin n → Fin n → ℝ)
    (Pk : κ → Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (groupQ : Fin n → ιQ) (groupP : Fin n → ιP) (φ : ιQ → ιP)
    (hgroup : ∀ s, groupP s = φ (groupQ s))
    (choiceQ : ιQ → κ) (choiceP : ιP → κ)
    (hargmin : ∀ (g : ιQ) (k : κ),
      ∑ s ∈ Finset.univ.filter (fun s => groupQ s = g),
          mu s * |act Pb f s - act (Pk (choiceQ g)) f s|
        ≤ ∑ s ∈ Finset.univ.filter (fun s => groupQ s = g),
          mu s * |act Pb f s - act (Pk k) f s|) :
    score mu Pb Pk groupQ choiceQ f ≤ score mu Pb Pk groupP choiceP f := by
  have hfiber : ∀ F : Fin n → ℝ,
      ∑ s, F s = ∑ g : ιQ,
        ∑ s ∈ Finset.univ.filter (fun s => groupQ s = g), F s := by
    intro F
    exact (Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (g := groupQ)
      (fun s _ => Finset.mem_univ (groupQ s)) F).symm
  unfold score
  rw [hfiber]
  calc ∑ g : ιQ, ∑ s ∈ Finset.univ.filter (fun s => groupQ s = g),
          mu s * |act Pb f s - act (Pk (choiceQ (groupQ s))) f s|
      = ∑ g : ιQ, ∑ s ∈ Finset.univ.filter (fun s => groupQ s = g),
          mu s * |act Pb f s - act (Pk (choiceQ g)) f s| := by
        apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro s hs
        have hsg : groupQ s = g := by
          simpa using (Finset.mem_filter.mp hs).2
        rw [hsg]
    _ ≤ ∑ g : ιQ, ∑ s ∈ Finset.univ.filter (fun s => groupQ s = g),
          mu s * |act Pb f s - act (Pk (choiceP (φ g))) f s| :=
        Finset.sum_le_sum fun g _ => hargmin g (choiceP (φ g))
    _ = ∑ g : ιQ, ∑ s ∈ Finset.univ.filter (fun s => groupQ s = g),
          mu s * |act Pb f s - act (Pk (choiceP (φ (groupQ s)))) f s| := by
        apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro s hs
        have hsg : groupQ s = g := by
          simpa using (Finset.mem_filter.mp hs).2
        rw [hsg]
    _ = ∑ s, mu s * |act Pb f s - act (Pk (choiceP (groupP s))) f s| := by
        rw [← hfiber]
        apply Finset.sum_congr rfl
        intro s _
        rw [hgroup s]

/-- (3) TV-osc bound, pointwise. -/
theorem tv_osc (Pb R : Fin n → Fin n → ℝ)
    (hPb : RowStochastic Pb) (hR : RowStochastic R)
    (g : Fin n → ℝ) (s : Fin n) :
    |act Pb g s - act R g s| ≤ tv Pb R s * osc g := by
  set c := (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ g +
    Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ g) / 2 with hc
  have hsum : ∑ t, (Pb s t - R s t) = 0 := by
    rw [Finset.sum_sub_distrib, hPb.2 s, hR.2 s, sub_self]
  have hdiff : act Pb g s - act R g s
      = ∑ t, (Pb s t - R s t) * (g t - c) := by
    have hexp : ∑ t, (Pb s t - R s t) * (g t - c)
        = (∑ t, (Pb s t - R s t) * g t) - (∑ t, (Pb s t - R s t)) * c := by
      rw [Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [hexp, hsum, zero_mul, sub_zero]
    unfold act
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hdiff]
  calc |∑ t, (Pb s t - R s t) * (g t - c)|
      ≤ ∑ t, |(Pb s t - R s t) * (g t - c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t, |Pb s t - R s t| * |g t - c| := by
        apply Finset.sum_congr rfl
        intro t _
        rw [abs_mul]
    _ ≤ ∑ t, |Pb s t - R s t| * (osc g / 2) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (abs_sub_mid_le g t) (abs_nonneg _)
    _ = tv Pb R s * osc g := by
        unfold tv
        rw [← Finset.sum_mul]
        ring

/-- (3') `mu`-weighted TV-osc corollary. -/
theorem mu_tv_osc (mu : Fin n → ℝ) (hmu : ∀ s, 0 ≤ mu s)
    (Pb R : Fin n → Fin n → ℝ)
    (hPb : RowStochastic Pb) (hR : RowStochastic R) (g : Fin n → ℝ) :
    ∑ s, mu s * |act Pb g s - act R g s|
      ≤ (∑ s, mu s * tv Pb R s) * osc g := by
  calc ∑ s, mu s * |act Pb g s - act R g s|
      ≤ ∑ s, mu s * (tv Pb R s * osc g) :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (tv_osc Pb R hPb hR g s) (hmu s)
    _ = (∑ s, mu s * tv Pb R s) * osc g := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        ring

/-- Telescoping term: `law_{m-k} . ((Pb - R) R^k f)`. -/
def teleTerm (Pb R : Fin n → Fin n → ℝ) (law : ℕ → Fin n → ℝ)
    (m : ℕ) (f : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s, law (m - k) s *
    (act Pb (actIter R k f) s - act R (actIter R k f) s)

/-- (4a) Telescoping split: `k = 0` term plus `k ≥ 1` terms. -/
theorem tele_split (Pb R : Fin n → Fin n → ℝ) (law : ℕ → Fin n → ℝ)
    (m : ℕ) (f : Fin n → ℝ) :
    ∑ k ∈ Finset.range (m + 1), teleTerm Pb R law m f k
      = teleTerm Pb R law m f 0
        + ∑ k ∈ Finset.range m, teleTerm Pb R law m f (k + 1) :=
  by rw [Finset.sum_range_succ', add_comm]

/-- (4b) Per-term bound: if every law's `mu`-weighted TV is at most `B`,
each telescoping term is at most `B * osc (R^k f)` in absolute value.
Here `B` plays the role of `max_j sum_s law_j,s TV_s`. -/
theorem teleTerm_abs_le (Pb R : Fin n → Fin n → ℝ)
    (hPb : RowStochastic Pb) (hR : RowStochastic R)
    (law : ℕ → Fin n → ℝ) (hlaw : ∀ j s, 0 ≤ law j s)
    (B : ℝ) (hB : ∀ j, ∑ s, law j s * tv Pb R s ≤ B)
    (m : ℕ) (f : Fin n → ℝ) (k : ℕ) :
    |teleTerm Pb R law m f k| ≤ B * osc (actIter R k f) := by
  unfold teleTerm
  calc |∑ s, law (m - k) s *
          (act Pb (actIter R k f) s - act R (actIter R k f) s)|
      ≤ ∑ s, |law (m - k) s *
          (act Pb (actIter R k f) s - act R (actIter R k f) s)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, law (m - k) s *
          |act Pb (actIter R k f) s - act R (actIter R k f) s| := by
        apply Finset.sum_congr rfl
        intro s _
        rw [abs_mul, abs_of_nonneg (hlaw (m - k) s)]
    _ ≤ (∑ s, law (m - k) s * tv Pb R s) * osc (actIter R k f) :=
        mu_tv_osc (law (m - k)) (hlaw (m - k)) Pb R hPb hR (actIter R k f)
    _ ≤ B * osc (actIter R k f) :=
        mul_le_mul_of_nonneg_right (hB (m - k)) (osc_nonneg _)

/-- (4c) Telescoping bound:
`|sum_{k<m} law_{m-1-k} . ((Pb-R) R^k f)| ≤ sum_{k<m} B * osc (R^k f)`,
with `B` bounding every `sum_s law_j,s TV_s` (e.g. the max over `j`). -/
theorem tele_abs_le (Pb R : Fin n → Fin n → ℝ)
    (hPb : RowStochastic Pb) (hR : RowStochastic R)
    (law : ℕ → Fin n → ℝ) (hlaw : ∀ j s, 0 ≤ law j s)
    (B : ℝ) (hB : ∀ j, ∑ s, law j s * tv Pb R s ≤ B)
    (m : ℕ) (f : Fin n → ℝ) :
    |∑ k ∈ Finset.range m, teleTerm Pb R law (m - 1) f k|
      ≤ ∑ k ∈ Finset.range m, B * osc (actIter R k f) := by
  calc |∑ k ∈ Finset.range m, teleTerm Pb R law (m - 1) f k|
      ≤ ∑ k ∈ Finset.range m, |teleTerm Pb R law (m - 1) f k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, B * osc (actIter R k f) :=
        Finset.sum_le_sum fun k _ =>
          teleTerm_abs_le Pb R hPb hR law hlaw B hB (m - 1) f k

#print axioms assemble_rowStochastic
#print axioms refinement_score_le
#print axioms tv_osc
#print axioms mu_tv_osc
#print axioms tele_split
#print axioms teleTerm_abs_le
#print axioms tele_abs_le

end AssemblyScore
