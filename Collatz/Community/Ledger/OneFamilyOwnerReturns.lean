import Collatz.Community.Ledger.OneFamilySharedTerminalReturn

namespace CollatzConjecture.SparseOwnerReturns
open private affine_run from Collatz.Community.Ledger.OneFamilySharedTerminalReturn
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

def source (m : ℕ) := 76211539649138025927327+86162309624498535530496*m
private def ep (m : ℕ) := 211662969541451442860744+239299329230617529590083*m

private theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem run (k r s a b t : ℕ) (hd : 2^k ∣ s)
    (hc : shortcutStep^[k] r = a) (hs : shortcutSlope k r * (s / 2^k) = b) :
    shortcutStep^[k] (r+s*t) = a+b*t := by
  rw [affine_run k r s t hd,hc,hs]

private theorem to_ep (m : ℕ) : shortcutStep^[54] (source m) = ep m :=
  run 54 _ _ _ _ m (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Each pair records the residue and the base-two logarithm of its modulus. -/
def phases : List (ℕ × ℕ) :=
  [(7,3),(27,6),(34,6),(46,9),(109,9),(229,9),(258,9),(289,9),(378,9),(379,9),(409,9),(499,9)]

def Covered (m : ℕ) : Prop := ∃ p ∈ phases, ∃ j, m = p.1 + 2^p.2*j

private def first (p : ℕ × ℕ) := shortcutStep^[p.2] (ep p.1)
private def stride (p : ℕ × ℕ) := shortcutSlope p.2 (ep p.1) * 239299329230617529590083
private def vb (p : ℕ × ℕ) := (2*first p-1)/3
private def vs (p : ℕ × ℕ) := (2*stride p)/3

private def Valid (p : ℕ × ℕ) : Prop :=
  2 ∣ vs p ∧ shortcutStep (vb p) = first p ∧
  shortcutSlope 1 (vb p) * (vs p / 2) = stride p ∧
  0 < vb p ∧ vb p < source p.1 ∧ vs p ≤ 86162309624498535530496 * 2^p.2 ∧
  vb p % 3 ≠ 0 ∧ vs p % 3 = 0
private instance (p : ℕ × ℕ) : Decidable (Valid p) := by unfold Valid; infer_instance
private theorem valid_table : phases.all (fun p => decide (Valid p)) = true := by decide +kernel

/-- On each listed progression a smaller ternary unit labels the original owner source. -/
theorem source_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m : ℕ} (phase : Covered m)
    (earlier : ∀ y : ℕ, 0<y → y<source m → y%3≠0 → (P y ↔ P 1)) :
    P (source m) ↔ P 1 := by
  obtain ⟨p,mem,j,rfl⟩ := phase
  obtain ⟨hd,hbase,hslope,hpos,hsmall,hgrowth,hunit,hsunit⟩ :=
    (of_decide_eq_true ((List.all_eq_true.mp valid_table) p mem) : Valid p)
  have hit : shortcutStep^[p.2] (ep (p.1+2^p.2*j)) = first p + stride p*j := by
    rw [show ep (p.1+2^p.2*j) = ep p.1 + 2^p.2*(239299329230617529590083*j) by unfold ep; ring,
      shortcutIterate_add_pow]
    unfold first stride
    ring
  have back := run 1 (vb p) (vs p) (first p) (stride p) j hd (by simpa using hbase) hslope
  have within : vb p+vs p*j < source (p.1+2^p.2*j) := by
    have := Nat.add_lt_add_of_lt_of_le hsmall (Nat.mul_le_mul_right j hgrowth)
    unfold source at *
    linear_combination this
  have unit : (vb p+vs p*j)%3≠0 := by simp [Nat.add_mod, Nat.mul_mod, hsunit, hunit]
  have small := earlier (vb p+vs p*j) (by omega) within unit
  have fromN := transport inv 54 (source (p.1+2^p.2*j))
  rw [to_ep] at fromN
  have fromE := transport inv p.2 (ep (p.1+2^p.2*j))
  have fromV := transport inv 1 (vb p+vs p*j)
  rw [hit] at fromE
  rw [back] at fromV
  exact fromN.trans (fromE.trans (fromV.symm.trans small))

/-- Transfer to the literal second helper on the original selected leaf. -/
theorem second_helper {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : Covered (8+9*t))
    (earlier : ∀ y : ℕ, 0<y → y<source (8+9*t) → y%3≠0 → (P y ↔ P 1)) :
    let z := 291360545503889819293+295147905179352825856*t
    P (8308+1119744*z) ↔ P (9*(8308+1119744*z)-1) := by
  dsimp only
  let c := 8308+1119744*(291360545503889819293+295147905179352825856*t)
  let w := 517302714991127740737589+524027068967664255762432*t
  change P c ↔ P (9*c-1)
  have hN := source_label inv phase earlier
  have hLower : shortcutStep^[77] c = ep (8+9*t) := by
    change shortcutStep^[77] (8308+1119744*(291360545503889819293+295147905179352825856*t)) = _
    rw [show 8308+1119744*(291360545503889819293+295147905179352825856*t) = 326249222664707601814429300+330490095937149250635300864*t by ring,
      show ep (8+9*t) = 2126057603386391679581408+2153693963075557766310747*t by unfold ep; ring]
    exact run 77 _ _ _ _ t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hUpper : shortcutStep^[41] (9*c-1)=w := by
    rw [show 9*c-1=2936243003982368416329863699+2974410863434343255717707776*t by dsimp [c]; omega]
    exact run 41 _ _ _ _ t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs := transport inv 54 (source (8+9*t))
  have hl := transport inv 77 c
  have hu := transport inv 41 (9*c-1)
  rw [to_ep] at hs
  rw [hLower] at hl
  rw [hUpper] at hu
  have hw := earlier w (by dsimp [w]; omega) (by dsimp [w,source]; omega) (by dsimp [w]; omega)
  exact (hl.trans (hs.symm.trans hN)).trans (hu.trans hw).symm

#print axioms source_label
#print axioms second_helper
end CollatzConjecture.SparseOwnerReturns
