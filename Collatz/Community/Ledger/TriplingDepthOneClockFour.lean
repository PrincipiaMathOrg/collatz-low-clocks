import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingLowSecondaryShortClosure

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace CollatzConjecture.TriplingDepthOneClockFour
open Function TriplingAffineRoute

private def trace : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, s => (x,s)
  | h+1, x, s => if x%2=0 then trace h (x/2) s else trace h ((3*x+1)/2) (3*s)

private theorem trace_eq (h x s : ℕ) :
    trace h x s = (shortcutStep^[h] x,shortcutSlope h x*s) := by
  induction h generalizing x s with
  | zero => simp [trace,shortcutSlope]
  | succ h ih => by_cases he : x%2=0 <;>
      simp [trace,ih,iterate_succ_apply,shortcutSlope,shortcutStep,
        Nat.even_iff,he,Nat.mul_assoc,Nat.mul_left_comm]

private theorem replay (a s h k : ℕ) (div : 2^h ∣ s) :
    shortcutStep^[h] (a+s*k) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*k := by
  rw [show a+s*k=a+2^h*((s/2^h)*k) by rw [←Nat.mul_assoc,Nat.mul_div_cancel' div],
      shortcutIterate_add_pow,Nat.mul_assoc]

private theorem join {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (a s h b t l k : ℕ)
    (row : s%2^h=0 ∧ t%2^l=0 ∧ trace h a (s/2^h) = trace l b (t/2^l)) :
    P (a+s*k) ↔ P (b+t*k) := by
  have lab (x m : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨hu,hv,e⟩ := row
  simp only [trace_eq,Prod.mk.injEq] at e
  have meet : shortcutStep^[h] (a+s*k) = shortcutStep^[l] (b+t*k) := by
    rw [replay _ _ _ _ (Nat.dvd_of_mod_eq_zero hu),
        replay _ _ _ _ (Nat.dvd_of_mod_eq_zero hv),e.1,e.2]
  exact (lab _ h).trans (meet ▸ (lab _ l).symm)

private theorem cheap {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) {B n : ℕ}
    (below : TriplingAgreementBelowWith W P B) (pos : 0<n) (bound : 64*n<B) : P n ↔ P 1 :=
  TriplingInitialInterval38.initial_interval hp hw below pos
    (lt_of_lt_of_le (by omega : 38*n<B) ((extendedTriplingWeight_ge _).trans (hw.1 _)))

private theorem light_two {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {c : ℕ}
    (h2 : c%4=2) (h1 : c%4782969≠1) (hm : c%4782969≠4782952) : W c ≤ c := by
  apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
  simp only [extendedTriplingWeight]
  split_ifs <;> omega

/-- The smaller secondary label is funded for every X=34+81k divisible by 32. -/
theorem lower_deep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (h : 32 ∣ 34+81*k)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (611+1458*k) ↔ P 1 := by
  let j := k/32
  have kr : k=30+32*j := by dsimp [j]; omega
  let c := 210250+221184*j
  by_cases heavy : c%4782969=1
  · let n := k/177147
    have kform : k=56050+177147*n := by dsimp [n,c,j] at *; omega
    have bridge := join hp 81721511 258280326 0 7558271 23887872 14 n (by decide)
    rw [show 611+1458*k=81721511+258280326*n by omega]
    exact bridge.trans (cheap hp hw below (by omega) (by omega))
  · have hlight : W c ≤ c := light_two hw (by dsimp [c]; omega) heavy (by dsimp [c]; omega)
    have gate := below c (by dsimp [c]; omega) (by dsimp [c]; omega) (hlight.trans_lt
      ((show c<3862+9216*k by dsimp [c]; omega).trans_le
        ((extendedTriplingWeight_ge _).trans (hw.1 _))))
    have left := join hp 210250 221184 7 44351 46656 0 j (by decide)
    have right := join hp 1892249 1990656 13 2463 2592 5 j (by decide)
    rw [show 9*c-1=1892249+1990656*j by dsimp [c]; omega] at gate
    rw [show 611+1458*k=44351+46656*j by omega]
    exact left.symm.trans (gate.trans (right.trans (cheap hp hw below (by omega) (by omega))))

/-- The second label is funded except at the very deepest dyadic surcharge. -/
theorem upper_middle {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (h : 32 ∣ 34+81*k)
    (hmax : ¬274877906944 ∣ 34+81*k)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (1223+2916*k) ↔ P 1 := by
  let X := 34+81*k
  let c := 4*X
  have price : W c ≤ c := by
    have h4 : c%4≠1 := by dsimp [c,X]; omega
    apply hw.2.2 _ _ (Or.inl h4) (by dsimp [c,X]; omega)
    have e0 : c%8192 ≠ 2031 := by dsimp [c,X]; omega
    have e1 : c%16 ≠ 1 := by dsimp [c,X]; omega
    have e2 : c%4782969 ≠ 1 := by dsimp [c,X]; omega
    have e3 : c%4782969 ≠ 4782952 := by dsimp [c,X]; omega
    have e4 : c%1099511627776 ≠ 1099511627759 := by dsimp [c,X]; omega
    have e5 : c%1099511627776 ≠ 1099511627768 := by dsimp [c,X]; omega
    have e6 : c%1099511627776 ≠ 1099511627775 := by dsimp [c,X]; omega
    have e7 : c%1099511627776 ≠ 0 := by
      intro he
      obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero he
      apply hmax
      exact ⟨z, Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
        (show 4*(34+81*k)=4*(274877906944*z) by simpa only [← Nat.mul_assoc] using hz)⟩
    simp [extendedTriplingWeight,e0,e1,e2,e3,e4,e5,e6,e7]
  have gate := below c (by dsimp [c,X]; omega) (by dsimp [c,X]; omega) (price.trans_lt
    ((show c<3862+9216*k by dsimp [c,X]; omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have halved := join hp 136 324 2 34 81 0 k (by decide)
  rw [show 1223+2916*k=9*c-1 by dsimp [c,X]; omega]
  rw [show 136+324*k=c by dsimp [c,X]; omega] at halved
  exact gate.symm.trans (halved.trans (cheap hp hw below (by omega) (by omega)))

private theorem paid_gate {P : ℕ → Prop} (_hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) {B : ℕ} (below : TriplingAgreementBelowWith W P B)
    (a s j : ℕ) (cheap : light (a,s)=true) (pos : 0<a+s*j) (adm : (a+s*j)%9=1)
    (cap : a+s*j<B) : P (a+s*j) ↔ P (9*(a+s*j)-1) :=
  below _ pos adm ((light_sound hw cheap j).trans_lt (cap.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

private theorem r7 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ) (below : TriplingAgreementBelowWith W P (519958+1990656*j)) :
    P (61694+236196*j) ↔ P 1 := by
  have l0 := join hp 61694 236196 2 36559 139968 6 j (by decide)
  have g1 := paid_gate hp hw below 36559 139968 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(36559+139968*j)-1=329030+1259712*j by omega] at g1
  have l2 := join hp 329030 1259712 0 519947 1990656 7 j (by decide)
  have g3 := paid_gate hp hw below 57772 221184 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(57772+221184*j)-1=519947+1990656*j by omega] at g3
  have l4 := join hp 57772 221184 11 54845 209952 3 j (by decide)
  have g5 := paid_gate hp hw below 6094 23328 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(6094+23328*j)-1=54845+209952*j by omega] at g5
  exact l0.trans (g1.trans (l2.trans (g3.symm.trans (l4.trans (g5.symm.trans (cheap hp hw below (by omega) (by omega)))))))

private theorem r20 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ) (below : TriplingAgreementBelowWith W P (1478422+1990656*j)) :
    P (175418+236196*j) ↔ P 1 := by
  have l0 := join hp 175418 236196 2 1314136 1769472 16 j (by decide)
  have g1 := paid_gate hp hw below 1314136 1769472 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(1314136+1769472*j)-1=11827223+15925248*j by omega] at g1
  have l2 := join hp 11827223 15925248 16 14618 19683 0 j (by decide)
  exact l0.trans (g1.trans (l2.trans (cheap hp hw below (by omega) (by omega))))

private theorem funded27 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (3862+73728*j)) :
    P (458+8748*j) ↔ P 1 := by
  by_cases j7 : j%27=7
  · let n := j/27
    have e : j=7+27*n := by dsimp [n]; omega
    have budget : 519958+1990656*n=3862+73728*j := by omega
    rw [show 458+8748*j=61694+236196*n by omega]
    exact r7 hp hw n (budget ▸ below)
  by_cases j20 : j%27=20
  · let n := j/27
    have e : j=20+27*n := by dsimp [n]; omega
    have budget : 1478422+1990656*n=3862+73728*j := by omega
    rw [show 458+8748*j=175418+236196*n by omega]
    exact r20 hp hw n (budget ▸ below)
  let c := 964+18432*j
  have not1 : c%4782969 ≠ 1 := by
    intro e
    have e' := congrArg (· % 243) e
    rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 4782969)] at e'
    dsimp [c] at e'; omega
  have not17 : c%4782969 ≠ 4782952 := by
    intro e
    have e' := congrArg (· % 243) e
    rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 4782969)] at e'
    dsimp [c] at e'; omega
  have le : W c ≤ c := by
    apply hw.2.2 _ _ (Or.inl (by dsimp [c]; omega)) (by dsimp [c]; omega)
    have h (m z : ℕ) (bad : (964:ℕ)%4 ≠ z%4) (div : 4 ∣ m) : c%m ≠ z := by
      intro e
      have e' := congrArg (· % 4) e
      rw [Nat.mod_mod_of_dvd _ div] at e'
      dsimp [c] at e'; omega
    have h8 : c%1099511627776≠1099511627768 := by dsimp [c]; omega
    have h0 : c%1099511627776≠0 := by dsimp [c]; omega
    simp [extendedTriplingWeight,not1,not17,h8,h0,
      h 8192 2031 (by decide) (by decide),h 16 1 (by decide) (by decide),
      h 1099511627776 1099511627759 (by decide) (by decide),
      h 1099511627776 1099511627775 (by decide) (by decide)]
  have gate := below c (by dsimp [c]; omega) (by dsimp [c]; omega) (le.trans_lt
    ((show c<3862+73728*j by dsimp [c]; omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have before := join hp 458 8748 0 8675 165888 9 j (by decide)
  have after_ := join hp 964 18432 8 34 648 0 j (by decide)
  rw [show 9*c-1=8675+165888*j by dsimp [c]; omega] at gate
  exact before.trans (gate.symm.trans (after_.trans (cheap hp hw below (by omega) (by omega))))

/-- Every k divisible by four has the required two secondary labels. -/
theorem quarter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (hk : 4 ∣ k)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (1223+2916*k) ↔ P (611+1458*k) := by
  let j := k/8
  by_cases even : k%8=0
  · have e : k=8*j := by dsimp [j]; omega
    have budget : 3862+73728*j=3862+9216*k := by omega
    have lower := funded27 hp hw j (budget ▸ below)
    have bridge := join hp 611 11664 4 458 8748 2 j (by decide)
    have g := paid_gate hp hw below 136 2592 j (by decide) (by omega) (by omega) (by omega)
    have yh := join hp 136 2592 3 17 324 0 j (by decide)
    have upper := g.symm.trans (yh.trans (cheap hp hw below (by omega) (by omega)))
    rw [show 9*(136+2592*j)-1=1223+2916*k by omega] at upper
    rw [show 611+1458*k=611+11664*j by omega]
    exact upper.trans (bridge.trans lower).symm
  · have e : k=4+8*j := by dsimp [j]; omega
    rw [show 1223+2916*k=12887+23328*j by omega,show 611+1458*k=6443+11664*j by omega]
    exact join hp 12887 23328 5 6443 11664 4 j (by decide)

private theorem odd_row_0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (86806+110592*j)) : P (13733+17496*j) ↔ P 1 := by
  have l0 := join hp 13733 17496 3 195299 248832 10 j (by decide)
  have g1 := paid_gate hp hw below 21700 27648 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(21700+27648*j)-1=195299+248832*j by omega] at g1
  have l2 := join hp 21700 27648 8 763 972 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_1 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (13078+331776*j)) : P (2069+52488*j) ↔ P 1 := by
  have l0 := join hp 2069 52488 0 19610 497664 8 j (by decide)
  have g1 := paid_gate hp hw below 2179 55296 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(2179+55296*j)-1=19610+497664*j by omega] at g1
  have l2 := join hp 2179 55296 9 115 2916 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_2 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (123670+331776*j)) : P (19565+52488*j) ↔ P 1 := by
  have l0 := join hp 19565 52488 3 278243 746496 10 j (by decide)
  have g1 := paid_gate hp hw below 30916 82944 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(30916+82944*j)-1=278243+746496*j by omega] at g1
  have l2 := join hp 30916 82944 8 1087 2916 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (49942+331776*j)) : P (7901+52488*j) ↔ P 1 := by
  have l0 := join hp 7901 52488 3 112355 746496 10 j (by decide)
  have g1 := paid_gate hp hw below 12484 82944 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(12484+82944*j)-1=112355+746496*j by omega] at g1
  have l2 := join hp 12484 82944 8 439 2916 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (160534+331776*j)) : P (25397+52488*j) ↔ P 1 := by
  have l0 := join hp 25397 52488 3 361187 746496 10 j (by decide)
  have g1 := paid_gate hp hw below 40132 82944 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(40132+82944*j)-1=361187+746496*j by omega] at g1
  have l2 := join hp 40132 82944 8 1411 2916 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_5 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (566038+995328*j)) : P (89549+157464*j) ↔ P 1 := by
  have l0 := join hp 89549 157464 0 849050 1492992 8 j (by decide)
  have g1 := paid_gate hp hw below 94339 165888 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(94339+165888*j)-1=849050+1492992*j by omega] at g1
  have l2 := join hp 94339 165888 9 4975 8748 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_6 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (897814+995328*j)) : P (142037+157464*j) ↔ P 1 := by
  have l0 := join hp 142037 157464 0 1346714 1492992 8 j (by decide)
  have g1 := paid_gate hp hw below 149635 165888 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(149635+165888*j)-1=1346714+1492992*j by omega] at g1
  have l2 := join hp 149635 165888 9 7891 8748 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_7 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (271126+995328*j)) : P (42893+157464*j) ↔ P 1 := by
  have l0 := join hp 42893 157464 0 19063 69984 2 j (by decide)
  have g1 := paid_gate hp hw below 19063 69984 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(19063+69984*j)-1=171566+629856*j by omega] at g1
  have l2 := join hp 171566 629856 0 271115 995328 7 j (by decide)
  have g3 := paid_gate hp hw below 30124 110592 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(30124+110592*j)-1=271115+995328*j by omega] at g3
  have l4 := join hp 30124 110592 11 3575 13122 0 j (by decide)
  exact l0.trans (g1.trans (l2.trans (g3.symm.trans (l4.trans (cheap hp hw below (by omega) (by omega))))))


private theorem odd_row_8 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (602902+995328*j)) : P (95381+157464*j) ↔ P 1 := by
  have l0 := join hp 95381 157464 3 1356515 2239488 10 j (by decide)
  have g1 := paid_gate hp hw below 150724 248832 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(150724+248832*j)-1=1356515+2239488*j by omega] at g1
  have l2 := join hp 150724 248832 8 5299 8748 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_9 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (934678+995328*j)) : P (147869+157464*j) ↔ P 1 := by
  have l0 := join hp 147869 157464 3 2103011 2239488 10 j (by decide)
  have g1 := paid_gate hp hw below 233668 248832 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(233668+248832*j)-1=2103011+2239488*j by omega] at g1
  have l2 := join hp 233668 248832 8 8215 8748 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_10 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (234262+2985984*j)) : P (37061+472392*j) ↔ P 1 := by
  have l0 := join hp 37061 472392 0 351386 4478976 8 j (by decide)
  have g1 := paid_gate hp hw below 39043 497664 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(39043+497664*j)-1=351386+4478976*j by omega] at g1
  have l2 := join hp 39043 497664 9 2059 26244 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_11 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (1229590+2985984*j)) : P (194525+472392*j) ↔ P 1 := by
  have l0 := join hp 194525 472392 0 1844378 4478976 8 j (by decide)
  have g1 := paid_gate hp hw below 204931 497664 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(204931+497664*j)-1=1844378+4478976*j by omega] at g1
  have l2 := join hp 204931 497664 9 10807 26244 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_12 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (2224918+8957952*j)) : P (351989+1417176*j) ↔ P 1 := by
  have l0 := join hp 351989 1417176 0 3337370 13436928 8 j (by decide)
  have g1 := paid_gate hp hw below 370819 1492992 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(370819+1492992*j)-1=3337370+13436928*j by omega] at g1
  have l2 := join hp 370819 1492992 9 19555 78732 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_13 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (5210902+8957952*j)) : P (824381+1417176*j) ↔ P 1 := by
  have l0 := join hp 824381 1417176 0 7816346 13436928 8 j (by decide)
  have g1 := paid_gate hp hw below 868483 1492992 j (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(868483+1492992*j)-1=7816346+13436928*j by omega] at g1
  have l2 := join hp 868483 1492992 9 45799 78732 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (cheap hp hw below (by omega) (by omega))))


private theorem odd_row_14 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (8196886+8957952*j)) : P (1296773+1417176*j) ↔ P 1 := by
  have l0 := join hp 1296773 1417176 0 119935 131072 14 j (by decide)
  exact l0.trans (cheap hp hw below (by omega) (by omega))

private theorem odd_cover (j : ℕ) : j%3=2 ∨ j%9=0 ∨ j%9=3 ∨ j%9=1 ∨ j%9=4 ∨ j%27=15 ∨ j%27=24 ∨ j%27=7 ∨ j%27=16 ∨ j%27=25 ∨ j%81=6 ∨ j%81=33 ∨ j%243=60 ∨ j%243=141 ∨ j%243=222 := by
  have h : ∀ z : Fin 243, z.val%3=2 ∨ z.val%9=0 ∨ z.val%9=3 ∨ z.val%9=1 ∨ z.val%9=4 ∨ z.val%27=15 ∨ z.val%27=24 ∨ z.val%27=7 ∨ z.val%27=16 ∨ z.val%27=25 ∨ z.val%81=6 ∨ z.val%81=33 ∨ z.val%243=60 ∨ z.val%243=141 ∨ z.val%243=222 := by decide
  have hh := h ⟨j%243, Nat.mod_lt j (by decide)⟩
  simpa only [Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243),
    Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 243), Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 243),
    Nat.mod_mod_of_dvd _ (by decide : 81 ∣ 243)] using hh

private theorem odd_lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (13078+36864*j)) : P (2069+5832*j) ↔ P 1 := by
  rcases odd_cover j with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · let n := j/3
    have ej : j=2+3*n := by dsimp [n]; omega
    have eB : 86806+110592*n=13078+36864*j := by omega
    rw [show 2069+5832*j=13733+17496*n by omega]
    exact odd_row_0 hp hw n (eB ▸ below)
  · let n := j/9
    have ej : j=0+9*n := by dsimp [n]; omega
    have eB : 13078+331776*n=13078+36864*j := by omega
    rw [show 2069+5832*j=2069+52488*n by omega]
    exact odd_row_1 hp hw n (eB ▸ below)
  · let n := j/9
    have ej : j=3+9*n := by dsimp [n]; omega
    have eB : 123670+331776*n=13078+36864*j := by omega
    rw [show 2069+5832*j=19565+52488*n by omega]
    exact odd_row_2 hp hw n (eB ▸ below)
  · let n := j/9
    have ej : j=1+9*n := by dsimp [n]; omega
    have eB : 49942+331776*n=13078+36864*j := by omega
    rw [show 2069+5832*j=7901+52488*n by omega]
    exact odd_row_3 hp hw n (eB ▸ below)
  · let n := j/9
    have ej : j=4+9*n := by dsimp [n]; omega
    have eB : 160534+331776*n=13078+36864*j := by omega
    rw [show 2069+5832*j=25397+52488*n by omega]
    exact odd_row_4 hp hw n (eB ▸ below)
  · let n := j/27
    have ej : j=15+27*n := by dsimp [n]; omega
    have eB : 566038+995328*n=13078+36864*j := by omega
    rw [show 2069+5832*j=89549+157464*n by omega]
    exact odd_row_5 hp hw n (eB ▸ below)
  · let n := j/27
    have ej : j=24+27*n := by dsimp [n]; omega
    have eB : 897814+995328*n=13078+36864*j := by omega
    rw [show 2069+5832*j=142037+157464*n by omega]
    exact odd_row_6 hp hw n (eB ▸ below)
  · let n := j/27
    have ej : j=7+27*n := by dsimp [n]; omega
    have eB : 271126+995328*n=13078+36864*j := by omega
    rw [show 2069+5832*j=42893+157464*n by omega]
    exact odd_row_7 hp hw n (eB ▸ below)
  · let n := j/27
    have ej : j=16+27*n := by dsimp [n]; omega
    have eB : 602902+995328*n=13078+36864*j := by omega
    rw [show 2069+5832*j=95381+157464*n by omega]
    exact odd_row_8 hp hw n (eB ▸ below)
  · let n := j/27
    have ej : j=25+27*n := by dsimp [n]; omega
    have eB : 934678+995328*n=13078+36864*j := by omega
    rw [show 2069+5832*j=147869+157464*n by omega]
    exact odd_row_9 hp hw n (eB ▸ below)
  · let n := j/81
    have ej : j=6+81*n := by dsimp [n]; omega
    have eB : 234262+2985984*n=13078+36864*j := by omega
    rw [show 2069+5832*j=37061+472392*n by omega]
    exact odd_row_10 hp hw n (eB ▸ below)
  · let n := j/81
    have ej : j=33+81*n := by dsimp [n]; omega
    have eB : 1229590+2985984*n=13078+36864*j := by omega
    rw [show 2069+5832*j=194525+472392*n by omega]
    exact odd_row_11 hp hw n (eB ▸ below)
  · let n := j/243
    have ej : j=60+243*n := by dsimp [n]; omega
    have eB : 2224918+8957952*n=13078+36864*j := by omega
    rw [show 2069+5832*j=351989+1417176*n by omega]
    exact odd_row_12 hp hw n (eB ▸ below)
  · let n := j/243
    have ej : j=141+243*n := by dsimp [n]; omega
    have eB : 5210902+8957952*n=13078+36864*j := by omega
    rw [show 2069+5832*j=824381+1417176*n by omega]
    exact odd_row_13 hp hw n (eB ▸ below)
  · let n := j/243
    have ej : j=222+243*n := by dsimp [n]; omega
    have eB : 8196886+8957952*n=13078+36864*j := by omega
    rw [show 2069+5832*j=1296773+1417176*n by omega]
    exact odd_row_14 hp hw n (eB ▸ below)

/-- Every odd index is covered, with all ternary exceptions included. -/
theorem odd_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (hk : Odd k)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (1223+2916*k) ↔ P (611+1458*k) := by
  let j := k/4
  have rem : k%4=1 ∨ k%4=3 := by
    obtain ⟨t,ht⟩ := hk
    omega
  rcases rem with rem|rem
  · have ek : k=1+4*j := by dsimp [j]; omega
    have eB : 13078+36864*j=3862+9216*k := by omega
    have l := odd_lower hp hw j (eB ▸ below)
    have g := paid_gate hp hw below 460 1296 j (by decide) (by omega) (by omega) (by omega)
    have half := join hp 460 1296 2 115 324 0 j (by decide)
    have upper := g.symm.trans (half.trans (cheap hp hw below (by omega) (by omega)))
    rw [show 9*(460+1296*j)-1=1223+2916*k by omega] at upper
    rw [show 611+1458*k=2069+5832*j by omega]
    exact upper.trans l.symm
  · have ek : k=3+4*j := by dsimp [j]; omega
    rw [show 1223+2916*k=9971+11664*j by omega,
      show 611+1458*k=4985+5832*j by omega]
    exact join hp 9971 11664 4 4985 5832 3 j (by decide)

/-- These complete branches leave only index 2 modulo 4 at depths 2,3,4 or at least 38. -/
theorem covered_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (cover : k%4≠2 ∨ (32 ∣ 34+81*k ∧ ¬274877906944 ∣ 34+81*k))
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (1223+2916*k) ↔ P (611+1458*k) := by
  rcases cover with cover|⟨h,hmax⟩
  · by_cases hk : k%4=0
    · exact quarter hp hw k (Nat.dvd_of_mod_eq_zero hk) below
    · apply odd_labels hp hw k _ below
      rw [Nat.odd_iff]
      omega
  · exact (upper_middle hp hw k h hmax below).trans (lower_deep hp hw k h below).symm

/-- Original parent agreement, preserving the original induction rank. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (cover : k%4≠2 ∨ (32 ∣ 34+81*k ∧ ¬274877906944 ∣ 34+81*k))
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  have hv : Odd (6517+15552*k) := ⟨3258+7776*k,by omega⟩
  have h := (triplingAgreement_iff_lowClockSecondaryWidthOne hp
    (d:=1) (δ:=0) (g:=3) (s:=4) (u:=1931+4608*k) (v:=6517+15552*k) (w:=611+1458*k)
    (by decide) (by decide) (by decide) (by decide) hv (by omega) (by omega)
    (by decide) (by decide)).mpr
  have labels := covered_labels hp hw k cover below
  rw [show 1223+2916*k=1+2*(611+1458*k) by omega] at labels
  simpa only [show 2^1*(1931+4608*k)=3862+9216*k by omega] using h labels

#print axioms agreement
end CollatzConjecture.TriplingDepthOneClockFour
