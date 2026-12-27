import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace CollatzConjecture.Row314BoardChargePartition

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The binary siblings, the first five levels of ternary siblings, and the
remaining ray-40 slice, in the order of the original parameter ledger. -/
structure Cell where
  residue : ℕ
  stride : ℕ

def cell : Fin 35 → Cell := ![
  ⟨0, 2⟩, ⟨1, 4⟩, ⟨7, 8⟩,
  ⟨11, 16⟩, ⟨19, 32⟩, ⟨3, 64⟩,
  ⟨99, 128⟩, ⟨35, 256⟩, ⟨419, 512⟩,
  ⟨675, 1024⟩, ⟨163, 2048⟩, ⟨1187, 4096⟩,
  ⟨7331, 8192⟩, ⟨3235, 16384⟩, ⟨11427, 32768⟩,
  ⟨60579, 65536⟩, ⟨27811, 131072⟩, ⟨224419, 262144⟩,
  ⟨93347, 524288⟩, ⟨355491, 1048576⟩, ⟨1928355, 2097152⟩,
  ⟨879779, 4194304⟩, ⟨2976931, 8388608⟩, ⟨15559843, 16777216⟩,
  ⟨23948451, 50331648⟩, ⟨40725667, 50331648⟩, ⟨7171235, 150994944⟩,
  ⟨57502883, 150994944⟩, ⟨409824419, 452984832⟩, ⟨107834531, 452984832⟩,
  ⟨1164799139, 1358954496⟩, ⟨258829475, 1358954496⟩, ⟨3429723299, 4076863488⟩,
  ⟨711814307, 4076863488⟩, ⟨2070768803, 4076863488⟩]

def period : ℕ := 4076863488

def Member (i : Fin 35) (u : ℕ) : Prop := u % (cell i).stride = (cell i).residue

instance (i : Fin 35) (u : ℕ) : Decidable (Member i u) :=
  inferInstanceAs (Decidable (u % (cell i).stride = (cell i).residue))

private theorem good : ∀ i, (cell i).residue < (cell i).stride ∧
    (cell i).stride ∣ period := by decide +kernel

private theorem separated : ∀ i j : Fin 35, i ≠ j →
    (cell i).residue % Nat.gcd (cell i).stride (cell j).stride ≠
    (cell j).residue % Nat.gcd (cell i).stride (cell j).stride := by decide +kernel

theorem unique {u : ℕ} {i j : Fin 35} (hi : Member i u) (hj : Member j u) : i = j := by
  by_contra h
  apply separated i j h
  change u % (cell i).stride = _ at hi
  change u % (cell j).stride = _ at hj
  rw [← hi, ← hj, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _),
    Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]

private abbrev Position := (i : Fin 35) × Fin (period / (cell i).stride)

private def index (p : Position) : Fin period :=
  ⟨(cell p.1).residue + (cell p.1).stride * p.2.val, by
    obtain ⟨hr, hd⟩ := good p.1
    calc
      _ < (cell p.1).stride * (p.2.val + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ (cell p.1).stride * (period / (cell p.1).stride) :=
        Nat.mul_le_mul_left _ p.2.isLt
      _ = period := Nat.mul_div_cancel' hd⟩

private theorem index_member (p : Position) : Member p.1 (index p).val := by
  change (_ + _ * _) % _ = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (good p.1).1]

private theorem index_injective : Function.Injective index := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have hb := index_member ⟨j,b⟩
  rw [← he] at hb
  have same : i=j := unique (index_member ⟨i,a⟩) hb
  subst j
  have hv := congrArg Fin.val he
  change (cell i).residue + (cell i).stride*a.val =
    (cell i).residue + (cell i).stride*b.val at hv
  have hs : 0 < (cell i).stride := Nat.zero_lt_of_lt (good i).1
  exact congrArg (Sigma.mk i) (Fin.ext (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel hv)))

theorem total (u : ℕ) : ∃! i : Fin 35, Member i u := by
  have card : Fintype.card Position = Fintype.card (Fin period) := by
    simp only [Position, Fintype.card_sigma, Fintype.card_fin]
    decide +kernel
  have onto := ((Fintype.bijective_iff_injective_and_card index).2 ⟨index_injective, card⟩).2
  obtain ⟨p, he⟩ := onto ⟨u%period, Nat.mod_lt _ (by decide)⟩
  have hm := index_member p
  rw [he] at hm
  change u%period%(cell p.1).stride = _ at hm
  rw [Nat.mod_mod_of_dvd _ (good p.1).2] at hm
  exact ⟨p.1, hm, fun _ h => unique h hm⟩

/-- Doubled E8 coordinates in the D8 and half-shifted D8 cosets. -/
abbrev Coordinates := Fin 8 → ℤ

def admissible (z : Coordinates) : Prop :=
  ((∀ i, Even (z i)) ∨ (∀ i, Odd (z i))) ∧ (4:ℤ) ∣ ∑ i, z i

def charge (u : ℕ) : Coordinates := ![2*(u:ℤ), -2*(u:ℤ), 0, 0, 0, 0, 0, 0]

def degree (z : Coordinates) : ℕ := ((∑ i, (z i)^2) / 8 : ℤ).toNat

/-- The actual charge coefficient of the theta sum projected by pairing with
the root e0-e2, with the arithmetic progression indexed by i. -/
noncomputable def packet (i : Fin 35) (z : Coordinates) : PowerSeries ℂ := by
  classical
  exact if admissible z ∧ (z 0-z 2)/2 % ((cell i).stride : ℤ) = (cell i).residue
    then PowerSeries.X ^ degree z else 0

private theorem charge_ok (u : ℕ) : admissible (charge u) := by
  constructor
  · left
    intro j
    fin_cases j <;> simp [charge, even_iff_two_dvd]
  · simp [charge, Fin.sum_univ_succ]

private theorem charge_degree (u : ℕ) : degree (charge u) = u^2 := by
  unfold degree
  have h : (∑ j, (charge u j)^2) = 8*(u:ℤ)^2 := by
    simp [charge, Fin.sum_univ_succ]
    ring
  rw [h]
  rw [Int.mul_ediv_cancel_left _ (by decide : (8 : ℤ) ≠ 0)]
  exact_mod_cast Int.toNat_natCast (u^2)

theorem coefficient (i : Fin 35) (u : ℕ) :
    (PowerSeries.coeff (u^2) (packet i (charge u))).re = if Member i u then 1 else 0 := by
  classical
  have pairing : (charge u 0 - charge u 2)/2 = (u:ℤ) := by simp [charge]
  have criterion : ((u:ℤ) % ((cell i).stride : ℤ) = (cell i).residue) ↔ Member i u := by
    unfold Member
    exact_mod_cast Iff.rfl
  simp only [packet, charge_ok, true_and, pairing, criterion, charge_degree]
  split <;> simp [PowerSeries.coeff_X_pow]

theorem one_positive (u : ℕ) : ∃! i : Fin 35,
    0 < (PowerSeries.coeff (u^2) (packet i (charge u))).re := by
  have detects (i : Fin 35) :
      0 < (PowerSeries.coeff (u^2) (packet i (charge u))).re ↔ Member i u := by
    rw [coefficient]
    split <;> simp_all
  obtain ⟨i, hi, only⟩ := total u
  exact ⟨i, (detects i).2 hi, fun j h => only j ((detects j).1 h)⟩

end CollatzConjecture.Row314BoardChargePartition
