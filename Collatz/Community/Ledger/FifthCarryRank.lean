import Collatz.Community.Ledger.FifthCarryAxis
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Row314OwnOneSwaps
import Collatz.Community.Ledger.FifthShieldTemplate
namespace CollatzConjecture.FifthCarryRank
open Function
open FifthCarryAxis (b d)
open ThreeRow224Price (Live)
open Original54CrossedRank (Swapped)
set_option maxHeartbeats 2400000

theorem live (z : ℕ) : Live (b z) ∧ Live (d z) := by
  obtain ⟨_,_,_,br,dr,_⟩:=FifthCarryAxis.source z
  have bl : b z=82+576*(b z/576) := by omega
  have dl : d z=82+576*(d z/576) := by omega
  exact ⟨bl.symm ▸ Original54HeightOneRank.live _,dl.symm ▸ Original54HeightOneRank.live _⟩

theorem weighted (L M z : ℕ) (p : ℕ→ℕ) (pos : 0<p (b z)) (ratio : p (d z)≤11352*p (b z)) :
    Swapped (ThreeRow314Price.weight L p M) (b z) := by
  obtain ⟨_,_,_,br,dr,dp,one,cheap,_⟩:=FifthCarryAxis.source z
  obtain ⟨sl,dl⟩:=live z
  refine ⟨d z,42,0,42,0,dp,one,?_,FifthCarryAxis.upper z,FifthCarryAxis.lower z⟩
  rw [ThreeRow314Price.at_open314 dl (by omega),ThreeRow314Price.at_open314 sl (by omega)]
  calc
    p (d z)*d z ≤ (11352*p (b z))*d z := Nat.mul_le_mul_right _ ratio
    _ = p (b z)*(11352*d z) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left cheap pos

theorem hosted (L z : ℕ) : Swapped (Row314OwnThreeFourFive.weight L) (b z) := by
  obtain ⟨_,_,_,br,dr,_⟩:=FifthCarryAxis.source z
  have a:=Original54HeightOneRank.one_price (b z/576)
  have c:=Original54HeightOneRank.one_price (d z/576)
  rw [←show b z=82+576*(b z/576) by omega] at a
  rw [←show d z=82+576*(d z/576) by omega] at c
  apply weighted L Row314OwnThreeFourFive.ceiling z Row314OwnThreeFourFive.price
  · rw [a];decide
  · rw [a,c];decide


theorem erase {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (W : ℕ→ℕ) (guard : ℕ→Prop) (cost : ∀ t,W (d t)<W (b t)) :
    (∀ x,guard x → TriplingAgreementBelowWith W P (82+288*x) → ThreeLowPairRank.Q P (82+288*x)) ↔
    (∀ x,guard x → (∀ t,x≠FifthCarryAxis.h t) →
      TriplingAgreementBelowWith W P (82+288*x) → ThreeLowPairRank.Q P (82+288*x)) := by
  classical
  constructor
  · intro old x admitted _;exact old x admitted
  · intro later x admitted below
    by_cases yes : ∃ t,x=FifthCarryAxis.h t
    · obtain ⟨t,rfl⟩:=yes
      have ph:=(FifthCarryAxis.source t).1
      rw [←ph] at below ⊢
      obtain ⟨_,_,_,_,_,pos,unit,_⟩:=FifthCarryAxis.source t
      exact FifthCarryAxis.purchase inv t (below _ pos unit (cost t))
    · exact later x admitted (by simpa using yes) below

theorem remaining_count (t : ℕ) :
    ((FifthRowBook.select (FifthCarryAxis.q t)).endpoints.filter (fun f=>f != FifthCarryAxis.gate)).length=23 := by
  rw [FifthCarryAxis.selected]
  decide +kernel

theorem remaining23 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (donor : P (d t) ↔ P (9*d t-1))
    (rest : ∀ f∈(FifthRowBook.select (FifthCarryAxis.q t)).endpoints, f≠FifthCarryAxis.gate →
      let n:=TriplingAffineRoute.value f (FifthCarryAxis.q t/(FifthRowBook.select (FifthCarryAxis.q t)).old.step)
      P n ↔ P (9*n-1)) :
    P (EightGateMixedRow.source (FifthCarryAxis.q t)) ↔ P (9*EightGateMixedRow.source (FifthCarryAxis.q t)-1) := by
  apply FifthRowBook.exact_endpoints inv
  intro f mem
  by_cases eq : f=FifthCarryAxis.gate
  · rw [eq,(FifthCarryAxis.endpoint t).2.1]
    exact FifthCarryAxis.purchase inv t donor
  exact rest _ mem eq

#print axioms remaining23
set_option maxRecDepth 28000
open RebookedCrossedCuts (separated excludes)

private theorem never {base step A S : ℕ} (sep : separated base step A S) (t v : ℕ) :
    base+step*t≠A+S*v := by
  intro eq
  apply excludes sep t
  rw [eq];simp

private theorem previous : Row314OwnOneSwaps.receipts.all (fun r=>decide (
    separated 2468080437824737657782053074 17846465180606059534306246656 r.caller.constant r.caller.slope ∧
    separated 8478965127250 14843406974976 r.caller.constant r.caller.slope))=true := by decide +kernel

theorem other119 (t : ℕ) : ¬Row314OwnOneSwaps.Covered (FifthCarryAxis.h t) ∧
    ¬Row314OwnOneSwaps.Covered (FifthShieldTemplate.h t) := by
  constructor
  · rintro ⟨r,mem,v,eq⟩
    have sep:=of_decide_eq_true (List.all_eq_true.mp previous r mem)
    exact never sep.1 t v ((FifthCarryAxis.source t).1.trans eq)
  · rintro ⟨r,mem,v,eq⟩
    have sep:=of_decide_eq_true (List.all_eq_true.mp previous r mem)
    exact never sep.2 t v ((FifthShieldTemplate.source t).1.trans eq)

private theorem crossed_book : ∀ i : Fin 36,
    separated 2468080437824737657782053074 17846465180606059534306246656
      (Original54Crossed.cell i).b (Original54Crossed.cell i).bs := by decide +kernel
private theorem direct_book : ∀ i : Fin 37,
    separated 2468080437824737657782053074 17846465180606059534306246656
      (Original54HeightOneBook.cell i).b (Original54HeightOneBook.cell i).bs := by decide +kernel

theorem other36 (t : ℕ) (i : Fin 36) (u : ℕ) : b t≠Original54Crossed.B i u :=
  never (crossed_book i) t u
theorem other37 (t : ℕ) (i : Fin 37) (u : ℕ) : b t≠Original54HeightOneBook.B i u :=
  never (direct_book i) t u

#print axioms other119
#print axioms other36
#print axioms other37

#print axioms erase
#print axioms live
#print axioms weighted
#print axioms hosted
end CollatzConjecture.FifthCarryRank
