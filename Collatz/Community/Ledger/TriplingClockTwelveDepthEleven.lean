import Collatz.Community.Ledger.TriplingJointClock26Width150
import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture.TriplingClockTwelveDepthEleven
open Function TriplingAffineRoute
set_option maxHeartbeats 1200000

private theorem labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y k : ℕ} (h : shortcutStep^[k] x=y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Two earlier light comparisons pay every admitted depth-eleven,
phase-thirteen parent at upper clock twelve or higher. -/
theorem all_cofactors {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v g : ℕ} (hg : 12≤g) (adm : (2^11*u)%9=1) (shape : 3^13*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^11*u)) : P (2^11*u) ↔ P (9*(2^11*u)-1) := by
  let V := 2^(g-12)*v
  have reduced : 3^13*u=1+2^12*V := by
    rw [shape]; dsimp only [V]; rw [←mul_assoc,←pow_add,show 12+(g-12)=g by omega]
  have base : u=2+9*(u/9) := by clear * - adm; omega
  have modV : Nat.ModEq 14348907 V 12391424 := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 14348907 4096)
    change (4096*V)%14348907=(4096*12391424)%14348907
    rw [base] at reduced
    clear * - reduced; omega
  let j := V/14348907
  have hV : V=12391424+14348907*j := by
    have hr := Nat.mod_eq_of_modEq modV (by decide : 12391424<14348907)
    rw [←hr]; exact (Nat.mod_add_div V 14348907).symm
  have hB : 2^11*u=65198080+75497472*j := by clear * - reduced hV; omega
  let parent : EarlySignedAffine := ⟨65198080,75497472⟩
  have cap : parent.value j ≤ 2^11*u := by rw [hB]; exact le_rfl
  have join (x y : EarlySignedAffine) (l r : ℕ)
      (row : earlySignedCheck parent y 0 (l,r) x [] = true) :=
    earlySignedCheck_sound hp hw row j cap below
  have pay (c : Form) (light' : light c=true) (pos : 0<value c j)
      (res : value c j%9=1) (cost : value c j<2^11*u) :=
    below _ pos res ((light_sound hw light' j).trans_lt
      (cost.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have gate₁ := pay (966988,1119744) (by decide) (by dsimp [value]; positivity)
    (by dsimp [value]; clear * - j; omega) (by dsimp [value]; clear * - hB; omega)
  have gate₂ := pay (107443,124416) (by decide) (by dsimp [value]; positivity)
    (by dsimp [value]; clear * - j; omega) (by dsimp [value]; clear * - hB; omega)
  have first := join ⟨12391424,14348907⟩ ⟨8702891,10077696⟩ 0 9 (by decide)
  have middle := join ⟨966988,1119744⟩ ⟨966986,1119744⟩ 6 6 (by decide)
  have last := join ⟨107443,124416⟩ ⟨60437,69984⟩ 4 0 (by decide)
  dsimp only [value,EarlySignedAffine.value] at first middle last gate₁ gate₂
  rw [show 9*(966988+1119744*j)-1=8702891+10077696*j by clear * - j; omega] at gate₁
  rw [show 9*(107443+124416*j)-1=966986+1119744*j by clear * - j; omega] at gate₂
  have paid {x : ℕ} (pos : 0<x) (small : 869*x<2^11*u) :=
    TriplingDescentWords.initial_interval hp hw below pos
      (small.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have left := (labels hp (shortcutFork_halvings 11 u)).trans
    (paid (x:=u) (by clear * - reduced; omega) (by clear * - reduced; omega))
  have upper := triplingUpperHalving_upperLabel hp (by clear * - reduced; omega : 0<u)
    (show 2≤g by omega) (Or.inl rfl : 13=11+2 ∨ 13=11+3) shape
  have co : P V ↔ P 1 := by
    rw [hV]
    exact first.trans (gate₁.symm.trans (middle.trans (gate₂.symm.trans
      (last.trans (paid (by positivity) (by clear * - hB; omega))))))
  exact left.trans (upper.trans ((labels hp (shortcutFork_halvings (g-12) v)).symm.trans co)).symm

#print axioms all_cofactors
end CollatzConjecture.TriplingClockTwelveDepthEleven
