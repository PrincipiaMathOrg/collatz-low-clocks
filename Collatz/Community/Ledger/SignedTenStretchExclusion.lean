import Collatz.Community.Ledger.SignedTenStretchDataA
import Collatz.Community.Ledger.SignedTenStretchDataB
import Collatz.Community.Ledger.SignedTenStretchDataC
import Collatz.Community.Ledger.SignedTenStretchDataD

/-!
# The ten-site signed stretch clock system: 504 of the 512 masks

For every exterior sign mask on sites 1..9 other than
127, 253, 255, 383, 479, 503, 509, 511 the linear conditions alone have no
real solution (`impossible`), in the shape of
`SignedNineStretchExclusion.impossible`. The eight excluded masks are exactly
those whose linear program is feasible; they need the sharp pair disjunction
and are not treated here.
-/
namespace CollatzConjecture.SignedTenStretchExclusion
open BigOperators SignedTenStretchCore

theorem checked (i : ℕ) (hi : i < 512) (hb : i ∉ exceptional) : separated i := by
  by_cases h1 : i < 128
  · exact sep_of_check SignedTenStretchDataA.ok (Nat.zero_le _) (by omega) hb
  by_cases h2 : i < 256
  · exact sep_of_check SignedTenStretchDataB.ok (by omega) (by omega) hb
  by_cases h3 : i < 384
  · exact sep_of_check SignedTenStretchDataC.ok (by omega) (by omega) hb
  · exact sep_of_check SignedTenStretchDataD.ok (by omega) (by omega) hb

/-- The signed linear rows for ten stretches, as for nine. -/
def linearConditions (mask : Fin 512) (q p H : Fin 10 → ℝ) : Prop :=
  ∀ z ∈ stepRows mask.val (fun i => q ⟨i%10, by omega⟩)
    (fun i => p ⟨i%10, by omega⟩) (fun i => H ⟨i%10, by omega⟩) (1 : ℝ), 0 ≤ z

/-- At ten sites the linear conditions alone exclude every choice of the nine
exterior signs outside the eight exceptional masks. -/
theorem impossible (mask : Fin 512) (hmask : mask.val ∉ exceptional) (q p H : Fin 10 → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i) (height : ∀ i, 0 ≤ H i ∧ H i ≤ 1)
    (qmass : ∑ i, q i ≤ 1) (pmass : ∑ i, p i = 1)
    (pairBounds : linearConditions mask q p H) : False := by
  let x (i : ℕ) : ℝ :=
    if i < 10 then q ⟨i%10, by omega⟩ else if i < 20 then p ⟨i%10, by omega⟩
    else if i < 30 then H ⟨i%10, by omega⟩ else 1
  have box (j : ℕ) (hj : j<30) : 0 ≤ x j ∧ x j ≤ 1 := by
    dsimp only [x]
    split
    · exact ⟨hq _, (Finset.single_le_sum (f:=q) (fun i _ => hq i) (Finset.mem_univ _)).trans qmass⟩
    split
    · exact ⟨hp _, (Finset.single_le_sum (f:=p) (fun i _ => hp i) (Finset.mem_univ _)).trans pmass.le⟩
    simpa [hj] using height (⟨j%10,by omega⟩ : Fin 10)
  have one : x 30=1 := by simp [x]
  have hxq (i : ℕ) : ev x (axis (i%10)) = q ⟨i%10,by omega⟩ := by
    rw [axis_val x (by omega)]
    simp [x,Nat.mod_lt i (by decide : 0<10)]
  have hxp (i : ℕ) : ev x (axis (10+i%10)) = p ⟨i%10,by omega⟩ := by
    rw [axis_val x (by omega)]
    simp [x,show ¬10+i%10<10 by omega,show 10+i%10<20 by omega]
  have hxh (i : ℕ) : ev x (axis (20+i%10)) = H ⟨i%10,by omega⟩ := by
    rw [axis_val x (by omega)]
    simp [x,show ¬20+i%10<10 by omega,show ¬20+i%10<20 by omega,show 20+i%10<30 by omega,Nat.add_mod]
  have he : ev x (axis 30) = 1 := (axis_val x (by decide)).trans one
  have allRows (f : Form) (hf : f ∈ rows mask.val) : 0 ≤ ev x f := by
    apply pairBounds
    have h : ev x f ∈ (rows mask.val).map (ev x) := List.mem_map.mpr ⟨f,hf,rfl⟩
    simpa only [rows,map_rows,hxq,hxp,hxh,he] using h
  obtain ⟨w,cut⟩ := checked mask.val mask.isLt hmask
  have lower := combined_nonneg x (rows mask.val) allRows w
  have upper := eval_le x box one (combined (rows mask.val) w)
  exact (not_lt_of_ge (lower.trans upper)) (by exact_mod_cast cut)

end CollatzConjecture.SignedTenStretchExclusion
