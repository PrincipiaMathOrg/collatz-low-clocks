import Collatz.Community.Ledger.TriplingJointClock26Width150
import Collatz.Ledger.GapTwoDyadicAdaptive

/-! Both depth-30 and depth-31 parents at exact width 147 close under ranked
induction. The two explicit helpers are paid from the original parent. -/
namespace CollatzConjecture.TriplingWidth147Closure
open Function

private theorem iter {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a b k:ℕ}
    (hk : shortcutStep^[k] a=b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The middle negative crest joins one of its neighbors for every positive base. -/
theorem middle_crest {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {c : ℕ} (hc : 0<c) : (P (9*c-1) ↔ P (2*c-1)) ∨ (P (9*c-1) ↔ P (18*c-1)) := by
  obtain ⟨d,w,ow,fac⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  have hwpos := ow.pos
  let y := 3^(d+1)*w
  have lo : P (2*c-1) ↔ P (y-1) := by
    rw [fac,show 2*(2^d*w) = 2^(d+1)*w by rw [pow_succ]; ring]
    exact iter hp (adaptive_odd_shift (d+1) w ow.pos)
  have mid : P (9*c-1) ↔ P (3*y-1) := by
    rw [fac,show 9*(2^d*w) = 2^d*(9*w) by ring]
    dsimp only [y]
    rw [show 3*(3^(d+1)*w)=3^d*(9*w) by rw [pow_succ]; ring]
    exact iter hp (adaptive_odd_shift d (9*w) (by positivity))
  have hi : P (18*c-1) ↔ P (9*y-1) := by
    rw [fac,show 18*(2^d*w) = 2^(d+1)*(9*w) by rw [pow_succ]; ring]
    dsimp only [y]
    rw [show 9*(3^(d+1)*w)=3^(d+1)*(9*w) by ring]
    exact iter hp (adaptive_odd_shift (d+1) (9*w) (by positivity))
  have yo := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul ow : Odd y)
  by_cases phase : y%4=3
  · exact .inl (mid.trans ((adaptive_free_phase hp phase).symm.trans lo.symm))
  · have tie := adaptive_free_phase hp (by omega : (3*y)%4=3)
    rw [show 3*(3*y)=9*y by ring] at tie
    exact .inr (mid.trans (tie.trans hi.symm))


private def firstGate (j : ℕ) := 388230319 + 2^63 * 3^70 * j
private def secondGate (j : ℕ) := 1260708472 + 2^33 * 3^90 * j
private def outerSite (j : ℕ) := 170580214 + 3^109 * j

set_option maxRecDepth 8192 in
private theorem first_lower (j : ℕ) : shortcutStep^[63] (firstGate j)=702026+3^104*j := by
  rw [show (firstGate j)=388230319+2^63*(3^70*j) by unfold firstGate; ring,
    shortcutIterate_add_pow, show shortcutStep^[63] 388230319=702026 by decide,
    show shortcutSlope 63 388230319=3^34 by decide]
  ring

set_option maxRecDepth 8192 in
private theorem first_upper (j : ℕ) : shortcutStep^[63] (9*firstGate j-1)=9*outerSite j+8 := by
  rw [show (9*firstGate j-1)=3494072870+2^63*(3^72*j) by unfold firstGate; omega,
    shortcutIterate_add_pow, show shortcutStep^[63] 3494072870=1535221934 by decide,
    show shortcutSlope 63 3494072870=3^39 by decide]
  unfold outerSite; ring

private theorem second_lower (j : ℕ) : shortcutStep^[33] (secondGate j)=233993+3^103*j := by
  rw [show (secondGate j)=1260708472+2^33*(3^90*j) by unfold secondGate; ring,
    shortcutIterate_add_pow, show shortcutStep^[33] 1260708472=233993 by decide,
    show shortcutSlope 33 1260708472=3^13 by decide]
  ring

private theorem second_upper (j : ℕ) : shortcutStep^[33] (9*secondGate j-1)=outerSite j := by
  rw [show (9*secondGate j-1)=11346376247+2^33*(3^92*j) by unfold secondGate; omega,
    shortcutIterate_add_pow, show shortcutStep^[33] 11346376247=170580214 by decide,
    show shortcutSlope 33 11346376247=3^17 by decide]
  unfold outerSite; ring

set_option maxRecDepth 8192 in
private theorem parent30 (q : ℕ) :
    shortcutStep^[177] (9*(2^30*(3+2^147*q))-1)=9*outerSite q+7 := by
  rw [show 9*(2^30*(3+2^147*q))-1=28991029247+2^177*(9*q) by omega,
    shortcutIterate_add_pow, show shortcutStep^[177] 28991029247=1535221933 by decide,
    show shortcutSlope 177 28991029247=3^109 by decide]
  unfold outerSite; ring

set_option maxRecDepth 8192 in
private theorem parent31 (q : ℕ) :
    shortcutStep^[178] (9*(2^31*(1+2^147*q))-1)=9*outerSite (3*q)+7 := by
  rw [show 9*(2^31*(1+2^147*q))-1=19327352831+2^178*(9*q) by omega,
    shortcutIterate_add_pow, show shortcutStep^[178] 19327352831=1535221933 by decide,
    show shortcutSlope 178 19327352831=3^110 by decide]
  unfold outerSite; ring


/-- Under any compatible rank, both original parents at width 147 satisfy
the induction step for every odd positive cofactor. -/
theorem parents_at_width147 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {q B : ℕ} (odd : Odd q)
    (family : B=2^30*(3+2^147*q) ∨ B=2^31*(1+2^147*q))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  have Wge := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have paid {n : ℕ} (pos : 0<n) (fee : 869*n<B) : P n ↔ P 1 :=
    TriplingDescentWords.initial_interval hp hw below pos (fee.trans_le Wge)
  have lower : P B ↔ P 1 := by
    rcases family with rfl | rfl
    · exact (iter hp (shortcutFork_halvings 30 _)).trans (paid (by positivity) (by omega))
    · exact (iter hp (shortcutFork_halvings 31 _)).trans (paid (by positivity) (by omega))
  suffices upper : P (9*B-1) ↔ P 1 from lower.trans upper.symm
  obtain ⟨j,oj,fam⟩ : ∃ j : ℕ, Odd j ∧
      ((B=2^30*(3+2^147*q) ∧ j=q) ∨ (B=2^31*(1+2^147*q) ∧ j=3*q)) := by
    rcases family with fst | snd
    · exact ⟨q, odd, .inl ⟨fst,rfl⟩⟩
    · exact ⟨3*q, (by decide : Odd (3:ℕ)).mul odd, .inr ⟨snd,rfl⟩⟩
  have bill {a : ℕ} (ac : W a≤a) (pos : 0<a) (adm : a%9=1) (cheap : a<B) :=
    below a pos adm (lt_of_le_of_lt ac (cheap.trans_le Wge))
  have firstLight : W (firstGate j) ≤ firstGate j := by
    exact TriplingAffineRoute.light_sound hw (c:=(388230319,2^63*3^70)) (by decide) j
  have secondLight : W (secondGate j) ≤ secondGate j := by
    exact TriplingAffineRoute.light_sound hw (c:=(1260708472,2^33*3^90)) (by decide) j
  have first := bill firstLight (by unfold firstGate; positivity) (by unfold firstGate; omega)
    (by rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold firstGate <;> omega)
  have second := bill secondLight (by unfold secondGate; positivity) (by unfold secondGate; omega)
    (by rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold secondGate <;> omega)
  have p1 : P (9*outerSite j+8) ↔ P 1 := (iter hp (first_upper j)).symm.trans
    (first.symm.trans ((iter hp (first_lower j)).trans (paid (by positivity)
      (by rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega))))
  have p2 : P (outerSite j) ↔ P 1 := (iter hp (second_upper j)).symm.trans
    (second.symm.trans ((iter hp (second_lower j)).trans (paid (by positivity)
      (by rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega))))
  have main : P (9*B-1) ↔ P (9*outerSite j+7) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact iter hp (parent30 _)
    · exact iter hp (parent31 _)
  let c := (outerSite j+1)/2
  have oddj := Nat.odd_iff.mp oj
  have wshape : outerSite j=2*c-1 := by dsimp [c,outerSite]; omega
  have cmid : 9*outerSite j+7=2*(9*c-1) := by dsimp [c,outerSite]; omega
  have cout : 9*outerSite j+8=18*c-1 := by dsimp [c,outerSite]; omega
  rw [wshape] at p2
  rw [cout] at p1
  rw [cmid] at main
  have half := iter hp (shortcutFork_halvings 1 (9*c-1))
  change P (2*(9*c-1)) ↔ P (9*c-1) at half
  rcases middle_crest hp (by dsimp [c,outerSite]; omega : 0<c) with left | right
  · exact main.trans (half.trans (left.trans p2))
  · exact main.trans (half.trans (right.trans p1))

#print axioms parents_at_width147
end CollatzConjecture.TriplingWidth147Closure
