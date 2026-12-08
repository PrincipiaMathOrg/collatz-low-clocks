import Collatz.Community.Ledger.PeriodicRankAvoidance
import Collatz.Community.Ledger.PeriodicRankGap

namespace CollatzConjecture.PeriodicRank

open RankLift
open Fin.CommRing

def StageLabels (ι : Type*) : ℕ → Type _
  | 0 => ι
  | r + 1 => StageLabels ι r ⊕ StageLabels ι r

instance stageLabelsFintype {ι : Type*} [Fintype ι] (r : ℕ) :
    Fintype (StageLabels ι r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype ι)
  | succ r ih => exact inferInstanceAs (Fintype (StageLabels ι r ⊕ StageLabels ι r))

theorem stageLabels_card (ι : Type*) [Fintype ι] (r : ℕ) :
    Fintype.card (StageLabels ι r) = Fintype.card ι * 2 ^ r := by
  induction r with
  | zero =>
      simp [StageLabels]
      exact Fintype.card_congr (Equiv.refl ι)
  | succ r ih =>
      change Fintype.card (StageLabels ι r ⊕ StageLabels ι r) = _
      rw [Fintype.card_sum, ih, pow_succ]
      ring

/-- Automatic disjoint stages with the exact uniform budget named in HV07.
The output retains a modular arc cover for the final support. -/
theorem automatic_stages {ι : Type*} [Fintype ι] {k d : ℕ}
    (hd : 0 < d) (hι : 0 < Fintype.card ι)
    (a : ι → Fin (k + 1)) (V : Fin (k + 1) → ℤ)
    (hcover : ArcCover k d a V) (r : ℕ)
    (hbudget : Fintype.card ι ^ 2 * 4 ^ r * d < k + 1) :
    ∃ us : List ℕ, ∃ a' : StageLabels ι r → Fin (k + 1),
      us.length = r ∧ (∀ u ∈ us, 0 < u) ∧ DisjointStages k us V ∧
      us.sum + d ≤ Fintype.card ι ^ 2 * 4 ^ r * d ∧
      ArcCover k d a' (stencil k us V) := by
  induction r with
  | zero =>
      refine ⟨[], a, rfl, by simp, trivial, ?_, hcover⟩
      simp only [List.sum_nil, zero_add, pow_zero, mul_one]
      have : 1 ≤ Fintype.card ι ^ 2 := by nlinarith
      nlinarith
  | succ r ih =>
      have hp : 0 < Fintype.card ι ^ 2 * 4 ^ r * d := by positivity
      have he : Fintype.card ι ^ 2 * 4 ^ (r + 1) * d =
          4 * (Fintype.card ι ^ 2 * 4 ^ r * d) := by rw [pow_succ]; ring
      have hb : Fintype.card ι ^ 2 * 4 ^ r * d < k + 1 := by
        rw [he] at hbudget
        omega
      obtain ⟨us, a', hlen, hus, hdis, hsum, hc⟩ := ih hb
      have he₂ : Fintype.card (StageLabels ι r) ^ 2 * d =
          Fintype.card ι ^ 2 * 4 ^ r * d := by
        rw [stageLabels_card, mul_pow, ← pow_mul, Nat.mul_comm r 2,
          pow_mul]
        norm_num
      have hL : 0 < Fintype.card (StageLabels ι r) := by
        rw [stageLabels_card]
        positivity
      have hsmall : Fintype.card (StageLabels ι r) ^ 2 * (2 * d - 1) + 1 ≤
          3 * (Fintype.card ι ^ 2 * 4 ^ r * d) := by
        rw [← he₂]
        have htwo : 2 * d - 1 ≤ 2 * d := Nat.sub_le _ _
        have hh := Nat.mul_le_mul_left (Fintype.card (StageLabels ι r) ^ 2) htwo
        have hone : 0 < Fintype.card (StageLabels ι r) ^ 2 * d := by positivity
        nlinarith
      have hchoose : Fintype.card (StageLabels ι r) ^ 2 * (2 * d - 1) + 1 < k + 1 := by
        rw [he] at hbudget
        omega
      obtain ⟨u, hu, hub, hud⟩ := exists_disjoint_shift a' (stencil k us V) hc hchoose
      refine ⟨u :: us, doubledStarts a' u, by simp [hlen], ?_, ⟨hdis, hud⟩, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hu
        · exact hus v hv
      · simp only [List.sum_cons]
        rw [he]
        omega
      · exact hc.shiftDifference u

def boundaryStarts {k q : ℕ} (lo hi : Fin q → ℕ) :
    Unit ⊕ (Fin q × Bool) → Fin (k + 1)
  | Sum.inl _ => 0
  | Sum.inr (j, false) => (lo j : Fin (k + 1))
  | Sum.inr (j, true) => (hi j + 1 : ℕ)

theorem first_difference_arcCover {k d q : ℕ} (hd : d < k + 1)
    (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hsupport : ∀ r, R r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (a b : Fin (k + 1)),
      lo j ≤ a.val → b.val ≤ hi j → a.val + d = b.val → R a = R b) :
    ArcCover k d (boundaryStarts lo hi) (shiftDifference k d (fun z => 1 + R z)) := by
  intro r hr
  have hb := first_difference_boundary_support hd lo hi R hsupport hperiod r hr
  rcases hb with hz | ⟨j, (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)⟩
  · refine ⟨Sum.inl (), ⟨r.val, hz⟩, ?_⟩
    simp [boundaryStarts]
  · refine ⟨Sum.inr (j, false), ⟨r.val - lo j, by omega⟩, ?_⟩
    simp only [boundaryStarts, ← Nat.cast_add, Nat.add_sub_of_le hlo, Fin.cast_val_eq_self]
  · refine ⟨Sum.inr (j, true), ⟨r.val - (hi j + 1), by omega⟩, ?_⟩
    simp only [boundaryStarts, ← Nat.cast_add, Nat.add_sub_of_le (by omega : hi j + 1 ≤ r.val),
      Fin.cast_val_eq_self]

/-- The complete automatic certificate for a genuine periodic binary rank forcing. -/
theorem automatic_periodic_certificate {k d q : ℕ} (hdpos : 0 < d)
    (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hbinary : ∀ r, R r = 0 ∨ R r = 1)
    (hupper : ∀ j, hi j + d < k + 1)
    (hsupport : ∀ r, R r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (a b : Fin (k + 1)),
      lo j ≤ a.val → b.val ≤ hi j → a.val + d = b.val → R a = R b)
    (r : ℕ) (hbudget : (2 * q + 1) ^ 2 * 4 ^ r * d < k + 1) :
    ∃ us : List ℕ, us.length = r ∧ (∀ u ∈ us, 0 < u) ∧
      DisjointStages k us (shiftDifference k d (fun z => 1 + R z)) ∧
      us.sum + d ≤ (2 * q + 1) ^ 2 * 4 ^ r * d ∧
      us.sum + d < k + 1 ∧
      (∀ z, |stencil k us (shiftDifference k d (fun v => 1 + R v)) z| ≤ 2) := by
  have hdle : d ≤ (2 * q + 1) ^ 2 * 4 ^ r * d := by
    have : 0 < (2 * q + 1) ^ 2 * 4 ^ r := by positivity
    nlinarith
  have hd : d < k + 1 := lt_of_le_of_lt hdle hbudget
  have hcard : Fintype.card (Unit ⊕ (Fin q × Bool)) = 2 * q + 1 := by simp; ring
  obtain ⟨us, a', hlen, hus, hdis, hsum, hc⟩ :=
    automatic_stages hdpos (by rw [hcard]; omega) (boundaryStarts lo hi)
      (shiftDifference k d (fun z => 1 + R z))
      (first_difference_arcCover hd lo hi R hsupport hperiod) r (by rwa [hcard])
  rw [hcard] at hsum
  have hsumlt : us.sum + d < k + 1 := lt_of_le_of_lt hsum hbudget
  refine ⟨us, hlen, hus, hdis, hsum, hsumlt, ?_⟩
  exact periodic_forcing_abs_le_two hd lo hi R hbinary hupper hsupport us hdis (by omega)

/-- Actual centered integral cycle data now supplies a gap with no assumed stencil. -/
theorem centered_cycle_automatic_gap {k d q s : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hdpos : 0 < d) (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hforcing : forcing C hcop 0 = fun z => 1 + R z)
    (hbinary : ∀ z, R z = 0 ∨ R z = 1)
    (hupper : ∀ j, hi j + d < k + 1)
    (hsupport : ∀ z, R z ≠ 0 → ∃ j, lo j ≤ z.val ∧ z.val ≤ hi j)
    (hperiod : ∀ j (a b : Fin (k + 1)),
      lo j ≤ a.val → b.val ≤ hi j → a.val + d = b.val → R a = R b)
    (r : ℕ) (hbudget : (2 * q + 1) ^ 2 * 4 ^ r * d < k + 1)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    ∃ us : List ℕ, us.length = r ∧ (∀ u ∈ us, 0 < u) ∧
      us.sum + d ≤ (2 * q + 1) ^ 2 * 4 ^ r * d ∧
      0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ 2 * (stencilFactor ω us * (ω ^ d - 1)) := by
  obtain ⟨us, hlen, hus, hdis, hsum, hlt, hforce⟩ :=
    automatic_periodic_certificate hdpos lo hi R hbinary hupper hsupport hperiod r hbudget
  obtain ⟨hgap, hbound⟩ := centered_cycle_periodic_stencil_gap C hcop hcenter hdpos
    (by omega) lo hi R hforcing hbinary hupper hsupport us hus hdis (by omega) hw hω
  exact ⟨us, hlen, hus, hsum, hgap, hbound⟩

#print axioms stageLabels_card
#print axioms automatic_stages
#print axioms first_difference_arcCover
#print axioms automatic_periodic_certificate
#print axioms centered_cycle_automatic_gap

end CollatzConjecture.PeriodicRank
