import Collatz.Community.Ledger.PureQuarterBookRows
import Collatz.Community.Ledger.Zero81MarkedLiftTransfer

namespace CollatzConjecture.PureQuarterExtraRows
open Function TriplingNineStackedThree
open Zero81HeightThreeCells (Cell b db B C)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private nine ordinary from Collatz.Community.Ledger.PureGradeReversal

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def Guard (c : ℕ) : Prop :=
  c%144=91 ∧ (3*c-1)%64≠0 ∧ c/144%8≠5 ∧ c%9216≠1819

private def Valid (w : Cell) : Prop :=
  w.k < w.stride ∧ 0<w.c ∧ 4*(w.c+1) ≤ b w ∧ 4*w.dc ≤ db w ∧
  Guard w.c ∧ w.dc%9216=0 ∧
  Nat.powMod 2 (812+66*w.first) (db w)=b w+12 ∧
  ((b w+12)*Nat.powMod 2 (66*w.period) (db w))%(db w)=b w+12 ∧
  pair w.l w.lp w.c (if w.flipped then 9*b w-1 else b w) w.dc
    (if w.flipped then 9*db w else db w) ∧
  pair w.h w.hp (9*w.c-1) (if w.flipped then b w else 9*b w-1) (9*w.dc)
    (if w.flipped then db w else 9*db w)

private instance (w : Cell) : Decidable (Valid w) := by
  unfold Valid Guard
  infer_instance

private def checkRow (w : Cell) : Bool := decide (Valid w)

private def block0 : List Cell := [
  ⟨28944137, 43046721, 3248874379, 4831838208, 27, 4, 28, 5, true, 3389820, 43046721⟩,
  ⟨56950564, 172186884, 6392494171, 19327352832, 31, 8, 28, 5, true, 30421978, 43046721⟩,
  ⟨15614372, 43046721, 1752656635, 4831838208, 27, 4, 28, 5, true, 40549137, 43046721⟩,
  ⟨161217976, 172186884, 18096132763, 19327352832, 31, 8, 28, 5, true, 41870923, 43046721⟩,
  ⟨173867584, 516560652, 13010670235, 38654705664, 32, 8, 29, 5, true, 50616736, 129140163⟩,
  ⟨275746792, 516560652, 20634384475, 38654705664, 32, 8, 29, 5, true, 98013400, 129140163⟩,
  ⟨17186825, 129140163, 1286105851, 9663676416, 28, 4, 29, 5, true, 100315473, 129140163⟩,
  ⟨101751554, 129140163, 7614161803, 9663676416, 28, 4, 29, 5, true, 109146579, 129140163⟩,
  ⟨361263043, 387420489, 36044858251, 38654705664, 30, 4, 31, 5, true, 13528477, 387420489⟩,
  ⟨366732119, 387420489, 36590532859, 38654705664, 30, 4, 31, 5, true, 21420177, 387420489⟩
]

private theorem block0_checked : block0.all checkRow = true := by decide +kernel

private def block1 : List Cell := [
  ⟨371419116, 387420489, 37058175883, 38654705664, 30, 4, 31, 5, true, 33464339, 387420489⟩,
  ⟨699246220, 1549681956, 69766978267, 154618822656, 34, 8, 31, 5, true, 66894577, 387420489⟩,
  ⟨200984374, 387420489, 20053125883, 38654705664, 30, 4, 31, 5, true, 67932289, 387420489⟩,
  ⟨642768068, 1549681956, 64131895963, 154618822656, 34, 8, 31, 5, true, 70058823, 387420489⟩,
  ⟨101293361436, 198359290368, 10106499741787, 19791209299968, 41, 15, 31, 5, true, 79984064, 387420489⟩,
  ⟨226432011, 387420489, 22592152459, 38654705664, 26, 0, 31, 5, true, 96375773, 387420489⟩,
  ⟨473600308, 1549681956, 47253258523, 154618822656, 34, 8, 31, 5, true, 100040749, 387420489⟩,
  ⟨192841996, 1549681956, 9620361883, 77309411328, 33, 8, 30, 5, true, 128305537, 387420489⟩,
  ⟨1494018452, 1549681956, 149065021531, 154618822656, 34, 8, 31, 5, true, 136429899, 387420489⟩,
  ⟨64809755, 387420489, 6466364299, 38654705664, 30, 4, 31, 5, true, 145866879, 387420489⟩
]

private theorem block1_checked : block1.all checkRow = true := by decide +kernel

private def block2 : List Cell := [
  ⟨887485684, 1549681956, 88548486427, 154618822656, 34, 8, 31, 5, true, 150720100, 387420489⟩,
  ⟨164894618, 387420489, 16452286651, 38654705664, 30, 4, 31, 5, true, 163392927, 387420489⟩,
  ⟨18643367, 387420489, 1860133627, 38654705664, 30, 4, 31, 5, true, 163399488, 387420489⟩,
  ⟨494541424, 1549681956, 49342648987, 154618822656, 34, 8, 31, 5, true, 163980028, 387420489⟩,
  ⟨626419120, 1549681956, 62500687003, 154618822656, 34, 8, 31, 5, true, 171135745, 387420489⟩,
  ⟨244289279, 387420489, 24373853371, 38654705664, 30, 4, 31, 5, true, 174008625, 387420489⟩,
  ⟨331445603, 387420489, 33069836539, 38654705664, 30, 4, 31, 5, true, 179323035, 387420489⟩,
  ⟨177432689, 387420489, 17703267067, 38654705664, 30, 4, 31, 5, true, 184630884, 387420489⟩,
  ⟨23419775, 387420489, 2336697595, 38654705664, 30, 4, 31, 5, true, 189938733, 387420489⟩,
  ⟨345660808, 1549681956, 17244076123, 77309411328, 33, 8, 30, 5, true, 199400533, 387420489⟩
]

private theorem block2_checked : block2.all checkRow = true := by decide +kernel

private def block3 : List Cell := [
  ⟨939221356, 1549681956, 93710389915, 154618822656, 34, 8, 31, 5, true, 205482580, 387420489⟩,
  ⟨1477669504, 1549681956, 147433812571, 154618822656, 34, 8, 31, 5, true, 206683243, 387420489⟩,
  ⟨240789784, 1549681956, 24024692827, 154618822656, 34, 8, 31, 5, true, 241030078, 387420489⟩,
  ⟨4234544252, 12397455648, 422499755035, 1236950581248, 37, 11, 31, 5, true, 241808409, 387420489⟩,
  ⟨1204863124, 1549681956, 120214678267, 154618822656, 34, 8, 31, 5, true, 260004490, 387420489⟩,
  ⟨515631758, 774840978, 51446927611, 77309411328, 33, 7, 30, 4, false, 266269224, 387420489⟩,
  ⟨384375377, 387420489, 38350881019, 38654705664, 30, 4, 31, 5, true, 272493609, 387420489⟩,
  ⟨977721304, 1549681956, 97551704971, 154618822656, 34, 8, 31, 5, true, 273093685, 387420489⟩,
  ⟨66153342, 387420489, 6600420091, 38654705664, 26, 0, 31, 5, true, 283816982, 387420489⟩,
  ⟨211140447, 387420489, 21066443515, 38654705664, 30, 4, 31, 5, true, 285741350, 387420489⟩
]

private theorem block3_checked : block3.all checkRow = true := by decide +kernel

private def block4 : List Cell := [
  ⟨178591082, 774840978, 17818845211, 77309411328, 33, 7, 30, 4, false, 304209705, 387420489⟩,
  ⟨273754109, 387420489, 27313693579, 38654705664, 30, 4, 31, 5, true, 306224979, 387420489⟩,
  ⟨1404842404, 1549681956, 140167521307, 154618822656, 34, 8, 31, 5, true, 310924411, 387420489⟩,
  ⟨131435750172, 198359290368, 13113943069339, 19791209299968, 41, 15, 31, 5, true, 316002917, 387420489⟩,
  ⟨113475440, 387420489, 11321961211, 38654705664, 30, 4, 31, 5, true, 316342041, 387420489⟩,
  ⟨1345791808, 1549681956, 134275774555, 154618822656, 34, 8, 31, 5, true, 317507428, 387420489⟩,
  ⟨84115586, 387420489, 4196297467, 19327352832, 29, 4, 30, 5, true, 319105140, 387420489⟩,
  ⟨17252435, 387420489, 860677003, 19327352832, 29, 4, 30, 5, true, 332351799, 387420489⟩,
  ⟨163398710, 387420489, 16303033099, 38654705664, 30, 4, 31, 5, true, 374335638, 387420489⟩,
  ⟨291951575, 387420489, 29129337595, 38654705664, 30, 4, 31, 5, true, 382909248, 387420489⟩
]

private theorem block4_checked : block4.all checkRow = true := by decide +kernel

def rows : List Cell :=
  block0 ++ block1 ++ block2 ++ block3 ++ block4

private theorem checked : rows.all checkRow = true := by
  simp only [rows,List.all_append,block0_checked,block1_checked,block2_checked,block3_checked,block4_checked,Bool.and_self]

private theorem valid_of_mem {w : Cell} (mem : w ∈ rows) : Valid w :=
  of_decide_eq_true (List.all_eq_true.mp checked w mem)

private theorem contacts {w : Cell} (ok : Valid w) (n : ℕ) :
    shortcutStep^[w.l] (C w n)=shortcutStep^[w.lp] (if w.flipped then 9*B w n-1 else B w n) ∧
    shortcutStep^[w.h] (9*C w n-1)=shortcutStep^[w.hp] (if w.flipped then B w n else 9*B w n-1) := by
  obtain ⟨_,pos,_,_,_,_,_,_,lo,hi⟩ := ok
  have p : 0<b w := by unfold b; omega
  have l := lift lo n
  have h := lift hi n
  cases tag:w.flipped <;> simp only [tag,Bool.false_eq_true,ite_false,ite_true] at l h ⊢ <;>
    unfold C B <;> rw [←nine w.c w.dc n pos,←nine (b w) (db w) n p] <;> exact ⟨l,h⟩

private theorem label {w : Cell} (ok : Valid w) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x))
    (donor : P (C w n) ↔ P (9*C w n-1)) : P (B w n) ↔ P (9*B w n-1) := by
  obtain ⟨l,h⟩ := contacts ok n
  have eqof {i j x y : ℕ} (meet : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
    have eq := ordinary inv i x
    rw [meet] at eq
    exact eq.trans (ordinary inv j y).symm
  cases tag:w.flipped <;> simp only [tag,Bool.false_eq_true,ite_false,ite_true] at l h
  · exact (eqof l).symm.trans (donor.trans (eqof h))
  · exact (eqof h).symm.trans (donor.symm.trans (eqof l))

private theorem quarter {w : Cell} (ok : Valid w) (n : ℕ) : C w n < B w n/4 := by
  obtain ⟨_,_,base,slope,_,_,_,_,_,_⟩ := ok
  have eqn : 4*(C w n+1)=4*(w.c+1)+(4*w.dc)*n := by unfold C; ring
  have bound : 4*(C w n+1) ≤ B w n := by
    rw [eqn]
    exact Nat.add_le_add base (Nat.mul_le_mul_right n slope)
  omega

private theorem guard_all {w : Cell} (ok : Valid w) (n : ℕ) : Guard (C w n) := by
  obtain ⟨_,_,_,_,guard,s,_⟩ := ok
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero s
  have form : C w n=w.c+9216*(q*n) := by unfold C; rw [hq]; ring
  unfold Guard at guard ⊢
  obtain ⟨r,v,p,m⟩ := guard
  refine ⟨?_,?_,?_,?_⟩ <;> rw [form] <;> omega

private theorem both {w : Cell} (ok : Valid w) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (B w n) →
      (P (B w n) ↔ P (9*B w n-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (B w n) →
      (P (B w n) ↔ P (9*B w n-1))) := by
  obtain ⟨row,dv,idx,mark⟩ := guard_all ok n
  have pos : 0<C w n := by have h := ok.2.1; unfold C; omega
  have less : C w n < B w n := by have h := quarter ok n; omega
  have unit : C w n%9=1 := by omega
  have dv64 : ¬ 64∣3*C w n-1 := by rintro ⟨q,h⟩; omega
  have oC : MersenneFiveWords.normal (C w n) :=
    Or.inr ⟨row,fun h => dv64 ((by decide : 64∣2^23).trans h),idx⟩
  have oB : MersenneFiveWords.normal (B w n) := by
    rw [Zero81HeightThreeCells.physical]
    exact (Zero81HeightThreeCells.height _).1
  have bot : Bottom (B w n) := Or.inl (by rw [Zero81HeightThreeCells.physical]; omega)
  have curC := Zero81MarkedLiftTransfer.price81 _ row dv64 idx
    (Zero81LiveClasses.safe_of_residue _ mark)
  constructor
  · intro below
    apply label ok n inv
    apply below _ pos unit
    rw [MersenneAdjacentPrice.exact_fee oC,MersenneAdjacentPrice.exact_fee oB]
    exact Nat.mul_lt_mul_of_pos_left less (by decide)
  · intro below
    apply label ok n inv
    apply below _ pos unit
    rw [curC]
    exact (Nat.mul_lt_mul_of_pos_left less (by decide : 0<81)).trans_le
      (Zero81RankPurchases.floor _ bot)

private theorem power {w : Cell} (ok : Valid w) (u : ℕ) :
    ∃ n,2^(812+66*(w.first+w.period*u))=B w n+12 := by
  obtain ⟨bound,_,_,_,_,_,init,step,_,_⟩ := ok
  let x:=b w+12
  let m:=db w
  have sm : x < m := by unfold x m b db; omega
  have base : 2^(812+66*w.first) ≡ x [MOD m] := by
    change _%m=x%m
    rw [Nat.mod_eq_of_lt sm]
    exact (Nat.powMod_def ..).symm.trans init
  have jump : x*2^(66*w.period) ≡ x [MOD m] := by
    have modpow : 2^(66*w.period) ≡ Nat.powMod 2 (66*w.period) m [MOD m] := by
      rw [Nat.powMod_def]; exact (Nat.mod_modEq ..).symm
    have e : (x*Nat.powMod 2 (66*w.period) m)%m=x%m :=
      step.trans (Nat.mod_eq_of_lt sm).symm
    exact (modpow.mul_left x).trans e
  have phase : 2^(812+66*(w.first+w.period*u)) ≡ x [MOD m] := by
    induction u with
    | zero => simpa using base
    | succ u ih =>
      rw [show 812+66*(w.first+w.period*(u+1))=
        (812+66*(w.first+w.period*u))+66*w.period by ring,pow_add]
      exact (ih.mul_right _).trans jump
  let y:=2^(812+66*(w.first+w.period*u))
  have hr : y%m=x := Eq.trans phase (Nat.mod_eq_of_lt sm)
  have eqn := Nat.mod_add_div y m
  rw [hr] at eqn
  use y/m
  change y=b w+db w*(y/m)+12
  change b w+12+db w*(y/m)=y at eqn
  omega

def Covered (x : ℕ) : Prop := ∃ w ∈ rows, ∃ n, x = B w n

theorem paid_current_of_covered {x : ℕ} (cov : Covered x) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P x) : P x ↔ P (9*x-1) := by
  obtain ⟨w,mem,n,rfl⟩ := cov
  exact (both (valid_of_mem mem) n inv).2 below

theorem paid_pure {w : Cell} (mem : w ∈ rows) (u : ℕ) :
    let x := (2:ℕ)^(812+66*(w.first+w.period*u))-12
    ∃ n, x = B w n ∧ C w n < x/4 ∧ Covered x ∧
      ∀ {P : ℕ → Prop}, (∀ y, P y ↔ P (shortcutStep y)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P x → (P x ↔ P (9*x-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P x → (P x ↔ P (9*x-1))) := by
  have ok := valid_of_mem mem
  obtain ⟨n,hn⟩ := power ok u
  have e : (2:ℕ)^(812+66*(w.first+w.period*u))-12=B w n := by omega
  dsimp only
  rw [e]
  refine ⟨n,rfl,quarter ok n,⟨w,mem,n,rfl⟩,?_⟩
  intro P inv
  exact both ok n inv

theorem rows_count : rows.length = 50 := by decide +kernel
theorem phase_weight : (rows.map (fun w => 3^18/w.period)).sum = 90 := by decide +kernel

#print axioms paid_pure
#print axioms paid_current_of_covered
#print axioms rows_count
#print axioms phase_weight
end CollatzConjecture.PureQuarterExtraRows
