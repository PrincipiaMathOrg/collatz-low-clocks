import Collatz.Community.Ledger.Row314DriftZeroLaps

set_option exponentiation.threshold 1024

/-! c=7 sibling drift-zero fusion cells (L mod 352, w mod 128), part 1/16: [(18, 51), (29, 121), (40, 11), (51, 1)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+12] B = shortcutStep^[L+12] (9B-1)`.
Template: Row314DriftZeroC6Cells1..12. -/

namespace CollatzConjecture.Row314DriftZeroC7Cells1
open Function


namespace C18_51

private theorem btail (R : ℕ) :
    shortcutStep^[7] (1836660096*R+731794202) = 129140163*R+51454280 := by
  have h1 : shortcutStep (1836660096*R+731794202) = 918330048*R+365897101 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (918330048*R+365897101) = 1377495072*R+548845652 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1377495072*R+548845652) = 688747536*R+274422826 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (688747536*R+274422826) = 344373768*R+137211413 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (344373768*R+137211413) = 516560652*R+205817120 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (516560652*R+205817120) = 258280326*R+102908560 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (258280326*R+102908560) = 129140163*R+51454280 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (1088391168*R+433655819) = 129140163*R+51454280 := by
  have h1 : shortcutStep (1088391168*R+433655819) = 1632586752*R+650483729 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1632586752*R+650483729) = 2448880128*R+975725594 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (2448880128*R+975725594) = 1224440064*R+487862797 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1224440064*R+487862797) = 1836660096*R+731794196 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1836660096*R+731794196) = 918330048*R+365897098 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (918330048*R+365897098) = 459165024*R+182948549 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (459165024*R+182948549) = 688747536*R+274422824 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (688747536*R+274422824) = 344373768*R+137211412 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (344373768*R+137211412) = 172186884*R+68605706 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (172186884*R+68605706) = 86093442*R+34302853 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (86093442*R+34302853) = 129140163*R+51454280 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller on cell (L ≡ 18 mod 352, w ≡ 51 mod 128). -/
def caller (j w : ℕ) : ℕ := 25165824*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(18+352*j)*w := by
  have pw : 2^(18+352*j) = 262144*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 25165824*P*w = 25165824*(P*w) := by ring
  have e2 : 262144*P*w = 262144*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(262144*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 51) :
    shortcutStep^[30+352*j] (caller j w) = shortcutStep^[30+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+51 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 51 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+2)*(3*w)-55 := by
    unfold caller
    rw [show 25165824*2048^(32*j)*w = 25165824*(2048^(32*j)*w) by ring,
      show 2048^(32*j+2)*(3*w) = 12582912*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[30+352*j] (caller j w) = 129140163*R+51454280 := by
    rw [show 30+352*j = 7+(11*(32*j+2)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+2)*(3*w) = 14348907*(2187^(32*j)*w) by ring, hR,
      show 14348907*(128*R+51)-55 = 1836660096*R+731794202 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(432*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 25165824*2048^(32*j)*w = 25165824*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[30+352*j] (9*caller j w-1) = 129140163*R+51454280 := by
    have pm : 1 ≤ 432*(2048^(32*j)*w) := by omega
    rw [show 30+352*j = 11+(11*(32*j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(432*(2048^(32*j)*w)) = 2048^(32*j+0)*(8503056*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+0)*(8503056*w) = 8503056*(2187^(32*j)*w) by ring, hR,
      show 8503056*(128*R+51)-37 = 1088391168*R+433655819 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 179 ∧ 3*h+2 = 2^(18+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (30+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (30+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C18_51


namespace C29_121

private theorem btail (R : ℕ) :
    shortcutStep^[7] (4016775629952*R+3797108212634) = 282429536481*R+266984171201 := by
  have h1 : shortcutStep (4016775629952*R+3797108212634) = 2008387814976*R+1898554106317 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2008387814976*R+1898554106317) = 3012581722464*R+2847831159476 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (3012581722464*R+2847831159476) = 1506290861232*R+1423915579738 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1506290861232*R+1423915579738) = 753145430616*R+711957789869 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (753145430616*R+711957789869) = 1129718145924*R+1067936684804 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1129718145924*R+1067936684804) = 564859072962*R+533968342402 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (564859072962*R+533968342402) = 282429536481*R+266984171201 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (2380311484416*R+2250138200075) = 282429536481*R+266984171201 := by
  have h1 : shortcutStep (2380311484416*R+2250138200075) = 3570467226624*R+3375207300113 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3570467226624*R+3375207300113) = 5355700839936*R+5062810950170 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (5355700839936*R+5062810950170) = 2677850419968*R+2531405475085 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2677850419968*R+2531405475085) = 4016775629952*R+3797108212628 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (4016775629952*R+3797108212628) = 2008387814976*R+1898554106314 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (2008387814976*R+1898554106314) = 1004193907488*R+949277053157 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1004193907488*R+949277053157) = 1506290861232*R+1423915579736 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1506290861232*R+1423915579736) = 753145430616*R+711957789868 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (753145430616*R+711957789868) = 376572715308*R+355978894934 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (376572715308*R+355978894934) = 188286357654*R+177989447467 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (188286357654*R+177989447467) = 282429536481*R+266984171201 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller on cell (L ≡ 29 mod 352, w ≡ 121 mod 128). -/
def caller (j w : ℕ) : ℕ := 51539607552*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(29+352*j)*w := by
  have pw : 2^(29+352*j) = 536870912*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 51539607552*P*w = 51539607552*(P*w) := by ring
  have e2 : 536870912*P*w = 536870912*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(536870912*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 121) :
    shortcutStep^[41+352*j] (caller j w) = shortcutStep^[41+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+121 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 121 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+3)*(3*w)-55 := by
    unfold caller
    rw [show 51539607552*2048^(32*j)*w = 51539607552*(2048^(32*j)*w) by ring,
      show 2048^(32*j+3)*(3*w) = 25769803776*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[41+352*j] (caller j w) = 282429536481*R+266984171201 := by
    rw [show 41+352*j = 7+(11*(32*j+3)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+3)*(3*w) = 31381059609*(2187^(32*j)*w) by ring, hR,
      show 31381059609*(128*R+121)-55 = 4016775629952*R+3797108212634 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(884736*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 51539607552*2048^(32*j)*w = 51539607552*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[41+352*j] (9*caller j w-1) = 282429536481*R+266984171201 := by
    have pm : 1 ≤ 884736*(2048^(32*j)*w) := by omega
    rw [show 41+352*j = 11+(11*(32*j+1)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(884736*(2048^(32*j)*w)) = 2048^(32*j+1)*(8503056*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+1)*(8503056*w) = 18596183472*(2187^(32*j)*w) by ring, hR,
      show 18596183472*(128*R+121)-37 = 2380311484416*R+2250138200075 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 121 ∧ 3*h+2 = 2^(29+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (41+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (41+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C29_121


namespace C40_11

private theorem btail (R : ℕ) :
    shortcutStep^[7] (8784688302705024*R+754934151013658) = 617673396283947*R+53081307493148 := by
  have h1 : shortcutStep (8784688302705024*R+754934151013658) = 4392344151352512*R+377467075506829 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (4392344151352512*R+377467075506829) = 6588516227028768*R+566200613260244 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (6588516227028768*R+566200613260244) = 3294258113514384*R+283100306630122 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (3294258113514384*R+283100306630122) = 1647129056757192*R+141550153315061 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1647129056757192*R+141550153315061) = 2470693585135788*R+212325229972592 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (2470693585135788*R+212325229972592) = 1235346792567894*R+106162614986296 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1235346792567894*R+106162614986296) = 617673396283947*R+53081307493148 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (5205741216417792*R+447368385785867) = 617673396283947*R+53081307493148 := by
  have h1 : shortcutStep (5205741216417792*R+447368385785867) = 7808611824626688*R+671052578678801 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (7808611824626688*R+671052578678801) = 11712917736940032*R+1006578868018202 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (11712917736940032*R+1006578868018202) = 5856458868470016*R+503289434009101 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (5856458868470016*R+503289434009101) = 8784688302705024*R+754934151013652 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (8784688302705024*R+754934151013652) = 4392344151352512*R+377467075506826 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (4392344151352512*R+377467075506826) = 2196172075676256*R+188733537753413 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2196172075676256*R+188733537753413) = 3294258113514384*R+283100306630120 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3294258113514384*R+283100306630120) = 1647129056757192*R+141550153315060 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1647129056757192*R+141550153315060) = 823564528378596*R+70775076657530 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (823564528378596*R+70775076657530) = 411782264189298*R+35387538328765 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (411782264189298*R+35387538328765) = 617673396283947*R+53081307493148 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller on cell (L ≡ 40 mod 352, w ≡ 11 mod 128). -/
def caller (j w : ℕ) : ℕ := 105553116266496*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(40+352*j)*w := by
  have pw : 2^(40+352*j) = 1099511627776*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 105553116266496*P*w = 105553116266496*(P*w) := by ring
  have e2 : 1099511627776*P*w = 1099511627776*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(1099511627776*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 11) :
    shortcutStep^[52+352*j] (caller j w) = shortcutStep^[52+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+11 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 11 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+4)*(3*w)-55 := by
    unfold caller
    rw [show 105553116266496*2048^(32*j)*w = 105553116266496*(2048^(32*j)*w) by ring,
      show 2048^(32*j+4)*(3*w) = 52776558133248*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[52+352*j] (caller j w) = 617673396283947*R+53081307493148 := by
    rw [show 52+352*j = 7+(11*(32*j+4)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+4)*(3*w) = 68630377364883*(2187^(32*j)*w) by ring, hR,
      show 68630377364883*(128*R+11)-55 = 8784688302705024*R+754934151013658 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(1811939328*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 105553116266496*2048^(32*j)*w = 105553116266496*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[52+352*j] (9*caller j w-1) = 617673396283947*R+53081307493148 := by
    have pm : 1 ≤ 1811939328*(2048^(32*j)*w) := by omega
    rw [show 52+352*j = 11+(11*(32*j+2)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(1811939328*(2048^(32*j)*w)) = 2048^(32*j+2)*(8503056*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+2)*(8503056*w) = 40669853253264*(2187^(32*j)*w) by ring, hR,
      show 40669853253264*(128*R+11)-37 = 5205741216417792*R+447368385785867 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 11 ∧ 3*h+2 = 2^(40+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (52+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (52+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C40_11


namespace C51_1

private theorem btail (R : ℕ) :
    shortcutStep^[7] (19212113318015887488*R+150094635296999066) = 1350851717672992089*R+10553529044320247 := by
  have h1 : shortcutStep (19212113318015887488*R+150094635296999066) = 9606056659007943744*R+75047317648499533 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (9606056659007943744*R+75047317648499533) = 14409084988511915616*R+112570976472749300 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (14409084988511915616*R+112570976472749300) = 7204542494255957808*R+56285488236374650 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (7204542494255957808*R+56285488236374650) = 3602271247127978904*R+28142744118187325 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3602271247127978904*R+28142744118187325) = 5403406870691968356*R+42214116177280988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5403406870691968356*R+42214116177280988) = 2701703435345984178*R+21107058088640494 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2701703435345984178*R+21107058088640494) = 1350851717672992089*R+10553529044320247 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (11384956040305711104*R+88944969064888331) = 1350851717672992089*R+10553529044320247 := by
  have h1 : shortcutStep (11384956040305711104*R+88944969064888331) = 17077434060458566656*R+133417453597332497 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (17077434060458566656*R+133417453597332497) = 25616151090687849984*R+200126180395998746 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (25616151090687849984*R+200126180395998746) = 12808075545343924992*R+100063090197999373 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (12808075545343924992*R+100063090197999373) = 19212113318015887488*R+150094635296999060 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (19212113318015887488*R+150094635296999060) = 9606056659007943744*R+75047317648499530 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (9606056659007943744*R+75047317648499530) = 4803028329503971872*R+37523658824249765 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (4803028329503971872*R+37523658824249765) = 7204542494255957808*R+56285488236374648 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (7204542494255957808*R+56285488236374648) = 3602271247127978904*R+28142744118187324 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (3602271247127978904*R+28142744118187324) = 1801135623563989452*R+14071372059093662 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1801135623563989452*R+14071372059093662) = 900567811781994726*R+7035686029546831 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (900567811781994726*R+7035686029546831) = 1350851717672992089*R+10553529044320247 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller on cell (L ≡ 51 mod 352, w ≡ 1 mod 128). -/
def caller (j w : ℕ) : ℕ := 216172782113783808*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(51+352*j)*w := by
  have pw : 2^(51+352*j) = 2251799813685248*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 216172782113783808*P*w = 216172782113783808*(P*w) := by ring
  have e2 : 2251799813685248*P*w = 2251799813685248*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(2251799813685248*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 1) :
    shortcutStep^[63+352*j] (caller j w) = shortcutStep^[63+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+1 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 1 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+5)*(3*w)-55 := by
    unfold caller
    rw [show 216172782113783808*2048^(32*j)*w = 216172782113783808*(2048^(32*j)*w) by ring,
      show 2048^(32*j+5)*(3*w) = 108086391056891904*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[63+352*j] (caller j w) = 1350851717672992089*R+10553529044320247 := by
    rw [show 63+352*j = 7+(11*(32*j+5)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+5)*(3*w) = 150094635296999121*(2187^(32*j)*w) by ring, hR,
      show 150094635296999121*(128*R+1)-55 = 19212113318015887488*R+150094635296999066 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(3710851743744*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 216172782113783808*2048^(32*j)*w = 216172782113783808*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[63+352*j] (9*caller j w-1) = 1350851717672992089*R+10553529044320247 := by
    have pm : 1 ≤ 3710851743744*(2048^(32*j)*w) := by omega
    rw [show 63+352*j = 11+(11*(32*j+3)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(3710851743744*(2048^(32*j)*w)) = 2048^(32*j+3)*(8503056*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+3)*(8503056*w) = 88944969064888368*(2187^(32*j)*w) by ring, hR,
      show 88944969064888368*(128*R+1)-37 = 11384956040305711104*R+88944969064888331 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 1 ∧ 3*h+2 = 2^(51+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (63+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (63+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C51_1


end CollatzConjecture.Row314DriftZeroC7Cells1
