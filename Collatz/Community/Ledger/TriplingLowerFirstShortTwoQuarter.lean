import Collatz.Community.Ledger.TriplingLowerFirstShortTwoAxis

/-! The second short cofactor at gap height two. Twenty-two verified comparison
paths and the uniform high-valuation theorem leave one residue modulo 64. -/

namespace CollatzConjecture.TriplingLowerFirstShortTwoQuarter
open Function TriplingAffineRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute
open private price from Collatz.Community.Ledger.TriplingLowerFirstWidthFour
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private def lattice : ℕ → ℕ × ℕ
  | 0 => (18,32)
  | 1 => (8,64)
  | 2 => (62,64)
  | 3 => (42,64)
  | 4 => (0,16)
  | 5 => (6,16)
  | 6 => (12,32)
  | 7 => (2,32)
  | 8 => (56,64)
  | 9 => (36,64)
  | 10 => (26,64)
  | 11 => (28,32)
  | 12 => (40,64)
  | 13 => (30,64)
  | 14 => (10,128)
  | 15 => (88,128)
  | 16 => (78,128)
  | 17 => (4,64)
  | 18 => (58,64)
  | 19 => (74,128)
  | 20 => (24,128)
  | 21 => (14,128)
  | _ => (0,1)

private def word : ℕ → List ℕ
  | 0 => [3,0,0,3,2,1,1,2,2,2,2,1,2,1,2,2,1,1,2,2,3,3,0,0,3,3,4,1,2,1,1,1,1,3,0,0,3,0,3,5,0,0,0,3,3,3,3,2,0,0,0,0,3,3,3,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,2,2,1,1,3,0,0,0,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 1 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,1,2,2,1,1,3,0,0,0,3,0,3,0,5,2,2,1,2,1,1,2,1,0,3,0,0,3,0,3,3,0,0,0,3,3]
  | 2 => [2,2,2,1,2,1,2,2,1,2,0,0,3,5,1,2,2,2,1,1,3,0,3,3,0,0,3,3,0,0,0,3,3]
  | 3 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,2,2,2,1,1,3,0,3,5,1,2,1]
  | 4 => [2,2,2,1,2,1,2,2,2,1,2,0,0,3,3,5,1,1,2,1,0,0,0,3,3,0,3,0,0,3,0,3,0,0,0,3,5,1,2,2,1,2,1,2,1,1,1,2,2,2,2,1,1,3,0,3,3,0,0,0,0,3,3,3,3,2,0,0,0,0,3,3,3,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,2,2,1,1,3,0,0,0,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 5 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,2,1,1,3,0,0,0,3,0,5,2,2,1,1,2,1,0,3,0,0,3,3,0,0,0,3,3]
  | 6 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,1,1,1,2,0,0,3,3,0,3,3,0,0,0,3,3]
  | 7 => [2,2,1,1,2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,1,1,2,1,1,2,1,1,1,1,1,2,0,0,3,3,0,3,0,0,3,0,0,0,3,0,3,3,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 8 => [3,0,0,3,2,1,1,2,2,2,2,1,2,1,2,2,2,1,1,1,2,0,0,3,0,0,3,0,3,0,3,5,1,2,1,2,2,1,1,2,1,2,3,0,3,0,0,3,3,0,3,0,0,3,0,3,0,0,0,3,5,1,2,2,1,2,1,2,1,1,1,2,2,2,2,1,2,2,1,0,3,3,0,3,3,3,0,0,3,3,4,1,2,1,1,1,1,2,1,1,2,2,3,3,0,0,3,3,0,0,0,0,3,3,3,3,2,0,0,0,0,3,3,3,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,2,2,1,1,3,0,0,0,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 9 => [2,2,2,1,2,1,2,2,2,2,2,1,2,0,0,3,3,3,3,5,1,1,1,1,2,1]
  | 10 => [2,2,1,1,2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,1,1,2,1,1,2,1,1,1,1,2,1,2,0,0,3,3,3,0,3,0,0,3,0,0,0,3,0,3,3,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 11 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,1,1,1,1,3,3]
  | 12 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,1,2,2,1,2,0,0,3,5,1,2,2,3,3,0,0,3,0,3,3,0,0,0,3,3]
  | 13 => [2,2,2,1,2,1,2,2,1,2,0,0,3,5,1,2,2,2,1,2,0,0,3,3,3,3,3,0,3,0,0,3,0,3,0,0,0,3,5,1,2,2,1,2,1,2,1,1,1,2,2,2,1,2,1,1,1]
  | 14 => [3,0,0,3,2,1,1,2,2,2,2,1,2,1,2,2,1,1,1,1,1,1,3]
  | 15 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,1,2,2,2,1,1,3,0,3,0,0,3,0,3,0,5,2,2,1,2,1,1,1,2,2,3,3,0,0,0,3,0,3,3,0,0,0,3,3]
  | 16 => [2,2,2,1,2,1,2,2,1,2,0,0,3,5,1,2,2,2,2,1,2,0,0,3,3,3,3,3,3,0,3,0,0,3,0,3,0,0,0,3,5,1,2,2,1,2,1,2,1,1,1,2,2,2,1,2,1,2,2,1,0,3,3,0,3,0,3,3,0,0,3,3,4,1,2,1,1,1,1,1,1]
  | 17 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,1,1,2,1,2,0,0,3,3,3,0,3,3,0,0,0,3,3]
  | 18 => [3,0,0,3,2,1,1,2,2,2,2,1,2,1,2,2,1,1,1,2,1,0,3,0,0,0,3,3,4,1,2,1,1,2,1,1,3,0,3,0,3,0,3,5,0,0,0,3,3,3,3,2,0,0,0,0,3,3,3,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,2,2,1,1,3,0,0,0,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 19 => [3,0,0,3,2,1,1,2,2,2,2,1,2,1,2,2,1,1,1,1,1,2,0,0,3,0,0,3,3,3,0,3,0,0,3,0,3,0,0,0,3,5,1,2,2,1,2,1,2,1,1,1,2,2,2,1,1,2,2,2,1,0,3,3,3,3,0,3,0,0,0,0,3,3,3,3,2,0,0,0,0,3,3,3,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,1,2,2,1,1,3,0,0,0,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 20 => [3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,1,2,1,2,2,2,1,2,0,0,3,3,5,1,1,2,1,0,3,0,0,0,3,0,3,3,0,0,0,3,3]
  | 21 => [2,2,2,1,2,1,2,2,1,2,0,0,3,5,1,2,2,2,2,1,1,3,0,3,3,3,0,0,3,3,0,0,0,3,3]
  | _ => []

private def atParent (i : Fin 22) : Bool := i==7 || i==10

private def onRow (a s : ℕ) (i : Fin 22) : Form :=
  (a+s*(lattice i).1,s*(lattice i).2)

private theorem evalRow (a s t n : ℕ) (i : Fin 22) (eqn : t=(lattice i).1+(lattice i).2*n) :
    value (onRow a s i) n=a+s*t := by unfold value onRow;rw [eqn];ring

private def valid (b x l u : Form) (ops : List ℕ) : Bool :=
  match follow (price b) x ops with
  | none => false
  | some z => decide (z=l ∨ z=u ∨ (0<z.1 ∧ 38*z.1<b.1 ∧ 38*z.2≤b.2))

private theorem sound {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (b x l u : Form) (ops : List ℕ) (ok : valid b x l u ops=true) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value b n)) (lo : P (value l n)↔P 1)
    (hi : P (value u n)↔P 1) : P (value x n)↔P 1 := by
  have rank := (extendedTriplingWeight_ge (value b n)).trans (hw.1 _)
  unfold valid at ok
  cases done : follow (price b) x ops with
  | none => simp [done] at ok
  | some z =>
    simp only [done,decide_eq_true_eq] at ok
    apply (walk_label hp _ ops x z done).trans
    · rcases ok with rfl|rfl|⟨zp,fee,slope⟩
      · exact lo
      · exact hi
      · apply TriplingInitialInterval38.initial_interval hp hw below
        · dsimp only [value];omega
        · apply LT.lt.trans_le _ rank
          dsimp only [value];nlinarith only [fee,Nat.mul_le_mul_right n slope]
    · intro y yp ym yfee
      simp only [price,Bool.and_eq_true,decide_eq_true_eq] at yfee
      have lt : value y n<value b n := by
        dsimp only [value];have h:=Nat.mul_le_mul_right n yfee.2.2;omega
      exact below _ yp ym ((light_sound hw yfee.1 n).trans_lt (lt.trans_le rank))

private def bound := onRow 213579300576330432588183571 352920820221946001532911616
private def lower := onRow 166830649435708805729680195 275672827273671394087775616
private def higher := onRow 166830649435708805729680199 275672827273671394087775616
private def pair := onRow 16894456393244887734026239 27916588318337525511880704

private def source (i : Fin 22) := if atParent i then bound i else higher i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem words (i : Fin 22) :
    valid (bound i) (source i) (lower i) (pair i) (word i)=true := by
  fin_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem coverage (t q : ℕ) (eqn : q=11730280038448275402868139+19383245667680019896796723*t) (odd : q%2=1)
    (exception : q%64≠21) (high : (9*q+1)%32≠0) :
    ∃ i : Fin 22,t%(lattice i).2=(lattice i).1 := by
  let j : Fin 128:=⟨t%128,Nat.mod_lt _ (by decide)⟩
  have cover : ∀ j : Fin 128, (43+51*j.val)%2=1 → (43+51*j.val)%64≠21 →
      (9*(43+51*j.val)+1)%32≠0 → ∃ i : Fin 22,j.val%(lattice i).2=(lattice i).1 := by decide
  have tj : t ≡ j.val [MOD 64] := (Nat.mod_mod_of_dvd t (by decide : 64∣128)).symm
  have eq64 : q ≡ 43+51*j.val [MOD 64] := eqn ▸
    (by decide : Nat.ModEq 64 11730280038448275402868139 43).add ((by decide : Nat.ModEq 64 19383245667680019896796723 51).mul tj)
  have eq2:=eq64.of_dvd (by decide : 2∣64)
  have eq32:=((Nat.ModEq.refl 9).mul (eq64.of_dvd (by decide : 32∣64))).add_right 1
  obtain ⟨i,hi⟩:=cover j (Eq.trans (Eq.symm eq2) odd) (fun h=>exception (Eq.trans eq64 h))
    (fun h=>high (Eq.trans eq32 h))
  have dv : ∀ i : Fin 22,(lattice i).2∣128 := by decide
  exact ⟨i,(Nat.mod_mod_of_dvd t (dv i)).symm.trans hi⟩

private theorem physicalLabels {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {k v B : ℕ} (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (below : TriplingAgreementBelowWith W P B) :
    (P (2*(2^40*v)-1)↔P 1) ∧ (P (9*B-1)↔P 1) := by
  let C:=2^40*v
  let s:=1411467665517159063+2337302235907620864*k
  have fac : C=1+729*s := by dsimp [C,s];rw [physical];ring
  have bb : B=19+18432*s := by dsimp [s];rw [physical] at parent;linarith only [parent]
  have vp : 0<v := by rw [physical];positivity
  have paid:=TriplingInitialInterval38.initial_interval hp hw below vp
    ((show 38*v<B by linarith only [parent,Nat.succ_le_of_lt vp]).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have cv : shortcutStep^[40] C=v := shortcutFork_halvings _ _
  have cp:=(label hp cv).trans paid
  have rb : shortcutStep^[11] (9*B-1)=C := by
    rw [show 9*B-1=170+2^11*(81*s) by clear * -bb;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide,fac];ring
  obtain ⟨prior,upper⟩:=TriplingTiedDeepBridge.fundedPair hp hw (n:=243*s)
    (show 81∣243*s from ⟨3*s,by ring⟩)
    (show 128∣1+3*(243*s) by dsimp [s];clear * -k;omega)
    (show 10+64*(243*s)<B by clear * -bb;omega) below
  have eqc : 1+3*(243*s)=C := by clear * -fac;omega
  rw [eqc] at upper prior
  exact ⟨upper,(label hp rb).trans cp⟩

/-- For the second short cofactor with Z=4q and q odd, the entire original
parent comparison holds outside q=21 modulo 64. -/
theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c q : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (gap : 81*c=64*q+4)
    (odd : Odd q) (exception : q%64≠21) (below : TriplingAgreementBelowWith W P B) :
    P B↔P (9*B-1) := by
  by_cases high : 32∣(9*q+1)
  · exact TriplingLowerFirstShortTwoAxis.paid hp hw physical parent shape
      (by linarith only [gap] : 64*(9*q+1)=729*c+28) high below
  have lin : 19383245667680019896796723*k+11705300278413471874438777=8192*q := by linarith only [physical,shape,gap]
  have kr : k%8192=4957 := residue (r:=4957) (by decide) lin (by decide)
  let t:=k/8192
  have kk : k=4957+8192*t := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value t
  have qv : q=11730280038448275402868139+19383245667680019896796723*t := by linarith only [lin,kk]
  obtain ⟨i,hi⟩:=coverage t q qv (Nat.odd_iff.mp odd) exception (fun h=>high (Nat.dvd_of_mod_eq_zero h))
  let n:=t/(lattice i).2
  have splitRow : t=(lattice i).1+(lattice i).2*n := by rw [←hi];exact (Nat.mod_add_div _ _).symm
  have bb : value (bound i) n=B := by rw [bound,evalRow _ _ _ _ _ splitRow];linarith only [physical,parent,kk]
  have cv : c=9268369413094933651648900+15315157070759521893765312*t := by linarith only [physical,shape,kk]
  have vv : v=7682709289495+12694994583552*t := by linarith only [physical,kk]
  have lo : value (lower i) n=18*c-5 := by rw [lower,evalRow _ _ _ _ _ splitRow];clear * -cv;omega
  have up : value (pair i) n=2*(2^40*v)-1 := by rw [pair,evalRow _ _ _ _ _ splitRow];clear * -vv;omega
  have he : value (higher i) n=18*c-1 := by rw [higher,evalRow _ _ _ _ _ splitRow];clear * -cv;omega
  obtain ⟨_,_,paidLow,_,_,comparison⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent shape below
  obtain ⟨paidTop,paidRight⟩:=physicalLabels hp hw physical parent below
  have path:=sound hp hw _ _ _ _ _ (words i) n (bb ▸ below) (lo ▸ paidLow) (up ▸ paidTop)
  unfold source at path
  split at path
  · rw [bb] at path;exact path.trans paidRight.symm
  · rw [he] at path;exact comparison.mpr (paidLow.trans path.symm)

#print axioms paid
end CollatzConjecture.TriplingLowerFirstShortTwoQuarter
