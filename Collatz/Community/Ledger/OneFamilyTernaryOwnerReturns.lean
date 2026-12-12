import Collatz.Community.Ledger.OneFamilyOwnerReturns

namespace CollatzConjecture.OneFamilyTernaryOwnerReturns
open SparseOwnerReturns (source)
open private ep to_ep run transport from Collatz.Community.Ledger.OneFamilyOwnerReturns
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

private theorem from_base (r b j : ℕ)
    (clock : shortcutStep^[90] b=ep r)
    (slope : shortcutSlope 90 b * 3=239299329230617529590083*59049)
    (positive : 0<b) (small : b<source r) (unit : b%3≠0) :
    let m := r+59049*j
    ∃ v : ℕ, 0<v ∧ v<source m ∧ v%3≠0 ∧ shortcutStep^[90] v=shortcutStep^[54] (source m) := by
  dsimp only
  let v := b+3713820117856140824697372672*j
  have fit : v<source (r+59049*j) := by unfold v source at *; omega
  have residue : v%3 ≠ 0 := by dsimp [v]; omega
  refine ⟨v,by dsimp [v];omega,fit,residue,?_⟩
  rw [to_ep]
  have align : ep (r+59049*j)=ep r+(239299329230617529590083*59049)*j := by unfold ep; ring
  rw [align]
  exact run 90 _ 3713820117856140824697372672 _ _ j
    (by decide +kernel) clock (by simpa only [show 3713820117856140824697372672/2^90=3 by decide] using slope)

theorem owner_meeting (m : ℕ) (phase : m%59049=5238 ∨ m%59049=13769 ∨ m%59049=33452 ∨ m%59049=44604) :
    ∃ v : ℕ, 0<v ∧ v<source m ∧ v%3≠0 ∧ shortcutStep^[90] v=shortcutStep^[54] (source m) := by
  have split := Nat.mod_add_div m 59049
  rcases phase with h|h|h|h
  · rw [h] at split
    rw [←split]
    exact from_base 5238 329493720356428448990702591 (m/59049)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h] at split
    rw [←split]
    exact from_base 13769 866041323625420936170727423 (m/59049)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h] at split
    rw [←split]
    exact from_base 33452 2103981362910801211069851647 (m/59049)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [h] at split
    rw [←split]
    exact from_base 44604 2805373798927188998788951039 (m/59049)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

theorem source_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (m : ℕ) (phase : m%59049=5238 ∨ m%59049=13769 ∨ m%59049=33452 ∨ m%59049=44604)
    (earlier : ∀ y : ℕ, 0<y → y<source m → y%3≠0 → (P y ↔ P 1)) :
    P (source m) ↔ P 1 := by
  obtain ⟨v,positive,small,unit,eq⟩ := owner_meeting m phase
  have hs := transport inv 54 (source m)
  rw [←eq] at hs
  exact hs.trans ((transport inv 90 v).symm.trans (earlier v positive small unit))

theorem second_helper {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%6561=1529 ∨ t%6561=3716)
    (earlier : ∀ y : ℕ, 0<y → y<source (8+9*t) → y%3≠0 → (P y ↔ P 1)) :
    let z := 291360545503889819293+295147905179352825856*t
    P (8308+1119744*z) ↔ P (9*(8308+1119744*z)-1) := by
  dsimp only
  let c := 8308+1119744*(291360545503889819293+295147905179352825856*t)
  let w := 517302714991127740737589+524027068967664255762432*t
  change P c ↔ P (9*c-1)
  have hN := source_label inv (8+9*t) (by omega) earlier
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

#print axioms owner_meeting
#print axioms source_label
#print axioms second_helper
end CollatzConjecture.OneFamilyTernaryOwnerReturns
