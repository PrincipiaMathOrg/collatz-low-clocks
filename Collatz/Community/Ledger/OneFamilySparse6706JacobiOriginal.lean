import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilySparse6706TowerPurchase

/-! The fixed-charge coefficient at the physical degree of the R6706 ordinary meeting. -/
namespace CollatzConjecture.OneFamilySparse6706JacobiOriginal

open HeightOneSparseJacobiOriginal (Accepts Hits)
open OneFamilySparse6706TowerPurchase (buyer)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

def width (h : ℕ) := 2^(h+8)
def stride (h : ℕ) := 382205952 * width h

def Start (h k : ℕ) : Prop :=
  ∃ q : ℕ, 99882885 + 3^18*k = 2^h*q ∧ (3^(h-2)*q)%256 = 185

private theorem lift_start {h s : ℕ} (hs : Start h s) (j : ℕ) : Start h (s+width h*j) := by
  obtain ⟨q,index,phase⟩ := hs
  refine ⟨q + 256*3^18*j, ?_, ?_⟩
  · calc
      99882885 + 3^18*(s+width h*j) = (99882885 + 3^18*s) + 3^18*width h*j := by ring
      _ = _ := by rw [index]; unfold width; rw [pow_add]; ring
  · have eqn : 3^(h-2)*(q+256*3^18*j) = 3^(h-2)*q + (3^(h-2)*3^18*j)*256 := by ring
    rw [eqn, Nat.add_mul_mod_self_right, phase]

/-- The least residue supplied by the phase computation accounts for every solution at that height. -/
theorem start_iff_lift {h s : ℕ} (hs : Start h s) (least : s < width h) (k : ℕ) :
    Start h k ↔ ∃ j, k = s + width h*j := by
  constructor
  · rintro ⟨q,idx,ph⟩
    obtain ⟨p,idx0,ph0⟩ := hs
    have cp : Nat.Coprime 256 (3^(h-2)) := (show Nat.Coprime 256 3 by decide).pow_right _
    have pq : Nat.ModEq 256 p q := Nat.ModEq.cancel_left_of_coprime cp (ph0.trans ph.symm)
    have modidx := pq.mul_left' (2^h)
    rw [←idx0, ←idx] at modidx
    have factor : width h = 2^h * 256 := by unfold width; rw [pow_add]; rfl
    rw [←factor] at modidx
    have cp' : Nat.Coprime (width h) (3^18) :=
      ((show Nat.Coprime 2 3 by decide).pow_left (h+8)).pow_right 18
    have equal : Nat.ModEq (width h) s k :=
      Nat.ModEq.cancel_left_of_coprime cp' (modidx.add_left_cancel' 99882885)
    have le : s ≤ k := calc
      s = s % width h := (Nat.mod_eq_of_lt least).symm
      _ = k % width h := equal
      _ ≤ k := Nat.mod_le _ _
    exact (Nat.modEq_iff_exists_eq_add le).mp equal
  · rintro ⟨j,rfl⟩
    exact lift_start hs j

private theorem stride_factor (h : ℕ) : stride h = 2^(19+(h+8))*3^6 := by
  unfold stride width
  rw [pow_add (2:ℕ) 19 (h+8), show (382205952:ℕ)=2^19*3^6 by decide +kernel]
  ring

/-- Actual Jacobi membership, including the natural lift j = 0. -/
theorem coefficient_chart (b h s : ℕ) :
    Accepts b (buyer s) (stride h) ↔ ∃ j, b = buyer (s + width h*j) := by
  rw [stride_factor, HeightOneSparseJacobiOriginal.actual_membership, ←stride_factor]
  have eqn (j : ℕ) : buyer (s+width h*j) = buyer s + stride h*j := by
    unfold OneFamilySparse6706TowerPurchase.buyer stride
    ring
  simp only [eqn]

/-- At the least start, the coefficient reads precisely the physical buyers satisfying this phase. -/
theorem coefficient_phase {h s : ℕ} (hs : Start h s) (least : s < width h) (b : ℕ) :
    Accepts b (buyer s) (stride h) ↔ ∃ k, Start h k ∧ b = buyer k := by
  rw [coefficient_chart]
  constructor
  · rintro ⟨j,eqn⟩
    exact ⟨_,lift_start hs j,eqn⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨j,rfl⟩ := (start_iff_lift hs least k).mp hk
    exact ⟨j,rfl⟩

def Reads (b : ℕ) : Prop :=
  ∃ h s : ℕ, 2 ≤ h ∧ Start h s ∧ Accepts b (buyer s) (stride h)

/-- An accepted coefficient supplies the original Q using ordinary invariance alone. -/
theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (readout : Reads b) : TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨h,s,height,hs,selected⟩ := readout
  obtain ⟨j,rfl⟩ := (coefficient_chart b h s).mp selected
  obtain ⟨q,index,phase⟩ := lift_start hs j
  exact OneFamilySparse6706TowerPurchase.original inv h _ q height index phase

/-- The computed least native start on the height-192 section. -/
def first192 : ℕ := 1455612568150474305038759084205322100036972234849900708114339

theorem start192 : Start 192 first192 ∧ first192 < width 192 := by
  exact ⟨⟨89839890561, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- A direct physical coefficient test at the computed height-192 charge. -/
theorem original192 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (selected : Accepts b 556343787353116911008877312677343296711270208218373877250315160884218
      (382205952*2^200)) : TriplingOneFamilySparseRequests.Q P b :=
  original inv ⟨192,first192,by decide,start192.1,selected⟩

/-- The residual interface keeps its original Sparse source and Below. -/
theorem remaining : StepOn Residual4 ↔
    StepOn (fun b => (Residual4 b ∧ ¬Hits b) ∧ ¬Reads b) := by
  refine HeightOneSparseJacobiOriginal.original_remaining.trans ?_
  constructor
  · intro old P inv b pos src req below
    exact old P inv b pos src req.1 below
  · intro rest P inv b pos src req below
    by_cases yes : Reads b
    · exact original inv yes
    · exact rest P inv b pos src ⟨req,yes⟩ below

end CollatzConjecture.OneFamilySparse6706JacobiOriginal

#print axioms CollatzConjecture.OneFamilySparse6706JacobiOriginal.start_iff_lift
#print axioms CollatzConjecture.OneFamilySparse6706JacobiOriginal.coefficient_chart
#print axioms CollatzConjecture.OneFamilySparse6706JacobiOriginal.coefficient_phase
#print axioms CollatzConjecture.OneFamilySparse6706JacobiOriginal.original
#print axioms CollatzConjecture.OneFamilySparse6706JacobiOriginal.start192
#print axioms CollatzConjecture.OneFamilySparse6706JacobiOriginal.original192
#print axioms CollatzConjecture.OneFamilySparse6706JacobiOriginal.remaining
