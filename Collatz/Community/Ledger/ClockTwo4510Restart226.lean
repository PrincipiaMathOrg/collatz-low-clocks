import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture.ClockTwo4510Restart226
open Function
set_option maxHeartbeats 1500000

private theorem atClock {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem physical (t : ℕ) :
    let B := 4510+1179648*t
    let C := 226+59049*t
    shortcutStep^[17] B=27*C-1 ∧ shortcutStep^[17] (9*B-1)=C := by
  dsimp only
  constructor
  · rw [show 4510+1179648*t=4510+2^17*(9*t) by ring,shortcutIterate_add_pow,
      show shortcutStep^[17] 4510=6101 by decide,show shortcutSlope 17 4510=177147 by decide]
    omega
  · rw [show 9*(4510+1179648*t)-1=40589+2^17*(81*t) by omega,shortcutIterate_add_pow,
      show shortcutStep^[17] 40589=226 by decide,show shortcutSlope 17 40589=729 by decide]
    omega

theorem clockTwo4510EvenK128Restart226OfSecondPhase {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (t e d : ℕ)
    (below : TriplingAgreementBelowWith W P (4510+1179648*t))
    (price : W (226+59049*t)<W (4510+1179648*t))
    (shape : 226+59049*t=2^e*d) (phase : (3^e*(9*d))%4=3) :
    P (4510+1179648*t) ↔ P (9*(4510+1179648*t)-1) := by
  let C := 226+59049*t
  let B := 4510+1179648*t
  have hd : 0<d := by by_contra! hh; simp [show d=0 by omega] at shape
  have gate := below C (by dsimp [C]; omega) (by dsimp [C]; omega) price
  have left := atClock hp 17 B
  have right := atClock hp 17 (9*B-1)
  obtain ⟨pl,pr⟩ := physical t
  change shortcutStep^[17] B=27*C-1 at pl
  change shortcutStep^[17] (9*B-1)=C at pr
  rw [pl] at left
  rw [pr] at right
  have nine := atClock hp e (9*C-1)
  have big := atClock hp e (27*C-1)
  have n9 : 9*C=2^e*(9*d) := by dsimp [C]; rw [shape]; ring
  have n27 : 27*C=2^e*(27*d) := by dsimp [C]; rw [shape]; ring
  rw [n9,adaptive_odd_shift _ _ (by positivity)] at nine
  rw [n27,adaptive_odd_shift _ _ (by positivity)] at big
  rw [← n9] at nine
  rw [← n27] at big
  have free := adaptive_free_phase hp phase
  rw [show 3*(3^e*(9*d))=3^e*(27*d) by ring] at free
  exact left.trans (big.trans (free.symm.trans (nine.symm.trans (gate.symm.trans right.symm))))

private theorem liftModNe {n m k a : ℕ} (dv : k ∣ m) (bad : n%k≠a%k) : n%m≠a := by
  intro eq
  exact bad ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x => x%k) eq))

private theorem octantPrice {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {C : ℕ} (hc : C%8=2 ∨ C%8=3) (ht : C%729=226) : W C ≤ C := by
  have n7 : C%8 ≠ 7 := by rcases hc with h|h <;> rw [h] <;> decide
  have n0 : C%8 ≠ 0 := by rcases hc with h|h <;> rw [h] <;> decide
  have n1 : C%8 ≠ 1 := by rcases hc with h|h <;> rw [h] <;> decide
  have p1 : C%729 ≠ 1 := by rw [ht]; decide
  have pm : C%729 ≠ 712 := by rw [ht]; decide
  have h4 : C%4≠1 := by
    rw [← Nat.mod_mod_of_dvd C (by decide : 4 ∣ 8)]
    rcases hc with h|h <;> rw [h] <;> decide
  have ext : extendedTriplingWeight C=C := by
    unfold extendedTriplingWeight
    rw [if_neg (liftModNe (k:=8) (by decide) n7 : C%8192≠2031),
      if_neg (liftModNe (k:=8) (by decide) n1 : C%16≠1),
      if_neg (liftModNe (k:=729) (by decide) p1 : C%4782969≠1),
      if_neg (liftModNe (k:=729) (by decide) pm : C%4782969≠4782952),
      if_neg (liftModNe (k:=8) (by decide) n7 : C%1099511627776≠1099511627759),
      if_neg (liftModNe (k:=8) (by decide) n0 : C%1099511627776≠1099511627768),
      if_neg (liftModNe (k:=8) (by decide) n7 : C%1099511627776≠1099511627775),
      if_neg (liftModNe (k:=8) (by decide) n0 : C%1099511627776≠0),one_mul]
  exact hw.2.2 C ext (Or.inl h4) (liftModNe (k:=8) (by decide) n7)


theorem clockTwo4510EvenK128Restart226TwoOctants {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (octant : t%8=0 ∨ t%8=1) (below : TriplingAgreementBelowWith W P (4510+1179648*t)) :
    P (4510+1179648*t) ↔ P (9*(4510+1179648*t)-1) := by
  let C := 226+59049*t
  have hc : C%8=2 ∨ C%8=3 := by dsimp [C]; omega
  have ht : C%729=226 := by dsimp [C]; omega
  have light := octantPrice hw hc ht
  have cheap : C < 4510+1179648*t := by dsimp [C]; omega
  have price : W C<W (4510+1179648*t) := light.trans_lt
    (lt_of_lt_of_le cheap ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  rcases hc with he|ho
  · apply clockTwo4510EvenK128Restart226OfSecondPhase hp t 1 (C/2) below price
    · change C=2^1*(C/2); omega
    · omega
  · apply clockTwo4510EvenK128Restart226OfSecondPhase hp t 0 C below price
    · simp [C]
    · omega

#print axioms clockTwo4510EvenK128Restart226TwoOctants
end CollatzConjecture.ClockTwo4510Restart226
