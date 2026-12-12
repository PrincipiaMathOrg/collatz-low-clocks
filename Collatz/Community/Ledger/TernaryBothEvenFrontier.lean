import Collatz.Community.Ledger.TernaryEvenDonorStrict
import Collatz.Community.Ledger.TernaryRow82Book
import Collatz.Community.Ledger.TernaryReversal33Distinct
namespace CollatzConjecture.TernaryBothEvenFrontier
open Finset Function TriplingNineStackedThree EvenCoverActualParent IndependentParentFrontier
open FundedParentGeometry (outer height)
open TernaryEvenDonorWall (B K)
open TernaryReversal33Frontier (frontierOf)
open PureOriginalGuard (covered)
open private cycle reduce prod diff from Collatz.Community.Ledger.TernaryEvenDonorWall
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1200
def idx (u : ℕ) := 7299586+387420489*u
theorem seed (u : ℕ) : B (idx u)%94143178827=77341854295 := by
  have e : 300+height (idx u)=394178430+20920706406*u := by unfold height idx;omega
  unfold B FundedParentPrefix.D;rw [prod,e,pow_add,pow_mul,←Nat.mul_assoc]
  have initial : (K*2^394178430)%94143178827=77341854396 := reduce _ _ _ _ (by decide +kernel)
  have step : (77341854396*2^20920706406)%94143178827=77341854396 := reduce _ _ _ _ (by decide +kernel)
  exact diff _ _ 77341854396 (by decide) (by decide) (cycle _ _ _ _ initial step u)

def earlier := TernaryReversal30Book.rows ++ TernaryReversal33Book.rows ++
  TernaryReversal36Rescue.rows ++ TernaryEvenDonorBook.rows
theorem separating : earlier.all (fun w=>TernaryRow82Book.rows.all (TernaryReversal33Distinct.apart w))=true := by decide +kernel
theorem fresh {b : ℕ} (hit : TernaryRow82Book.covers b=true) {w : PositiveReversalCells.Cell}
    (mem : w∈earlier) : b%w.parent.2≠w.parent.1 := by
  obtain ⟨y,my,hy⟩:=List.any_eq_true.mp hit
  have apart := List.all_eq_true.mp (List.all_eq_true.mp separating w mem) y my
  intro eq;exact TernaryReversal33Distinct.excludes apart eq (beq_iff_eq.mp hy)

def root (b : ℕ) := TernaryReversal36Frontier.covers b ||
  (covered b || (TernaryEvenDonorBook.covers b || TernaryRow82Book.covers b))
def frontier := frontierOf root
theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0< n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  TernaryEvenDonorStrict.extend inv TernaryRow82Book.covers (TernaryRow82Book.pay inv)
theorem extend {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (g : ℕ→Bool)
    (extra : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → g b=true → Q P b) :
    (∀ n : ℕ,0< n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈frontierOf (fun x=>TernaryReversal36Frontier.covers x ||
        (covered x || (TernaryEvenDonorBook.covers x || (TernaryRow82Book.covers x || g x)))) b,Q P d) := by
  apply TernaryEvenDonorStrict.extend inv
  intro b bot below h
  rcases Bool.or_eq_true_iff.mp h with bought|later
  · exact TernaryRow82Book.pay inv b bot below bought
  exact extra b bot below later

theorem outer_off (t : ℕ) : TernaryRow82Book.covers (outer t)=false := by
  let z:=TernaryReversal36Address.K*2^300*2^height t
  have eq : z=TernaryReversal36Address.K*2^786*(2^54)^t := by
    unfold z;rw [Nat.mul_assoc,←pow_add,show 300+height t=786+54*t by unfold height;omega,
      pow_add,pow_mul,Nat.mul_assoc]
  have ph : z%243=192 := by rw [eq];exact cycle _ _ _ _ (by decide +kernel) (by decide +kernel) t
  have rem : outer t%243=91 := diff z _ 192 (by decide) (by decide) ph
  apply Bool.eq_false_iff.mpr;intro h
  obtain ⟨w,mem,hit⟩:=List.any_eq_true.mp h
  have table : TernaryRow82Book.rows.all (fun w=>decide (243∣w.parent.2 ∧ w.parent.1%243≠91))=true := by decide +kernel
  obtain ⟨dvd,ne⟩:=of_decide_eq_true (List.all_eq_true.mp table w mem)
  apply ne;rw [←beq_iff_eq.mp hit,Nat.mod_mod_of_dvd _ dvd,rem]

theorem original_menus (t : ℕ) : frontier (outer t)=TernaryEvenDonorStrict.frontier (outer t) := by
  simp [frontier,root,TernaryEvenDonorStrict.frontier,TernaryEvenDonorStrict.root,frontierOf,outer_off]
theorem remaining (u : ℕ) : ∃ w∈frontier (outer (81*u)),outer (81*u)≤ w ∧
    w<2*outer (81*u)+1430 ∧ w%3456=2026 := by
  rw [original_menus];exact TernaryEvenDonorStrict.remaining u

theorem strict (u : ℕ) : let b:=B (idx u)
    (∃ w∈TernaryEvenDonorStrict.frontier b,b≤ w ∧ w<2*b+1430 ∧ w%3456=2026) ∧ frontier b=∅ := by
  dsimp only
  let t:=idx u
  let b:=B t
  have addr : b%5308416=1965979 := TernaryEvenDonorWall.address _
  have pilot : b%94143178827=77341854295 := seed u
  have hit : TernaryRow82Book.covers b=true := List.any_eq_true.mpr
    ⟨TernaryRow82Book.seed,TernaryRow82Book.seed_mem,beq_iff_eq.mpr pilot⟩
  have offRoot:=TernaryEvenDonorStrict.old_root_off t (by
    intro anchor
    have bad:=Nat.mod_eq_zero_of_dvd ((by decide +kernel : (94143178827:ℕ)∣3^171).trans anchor)
    change (32*b-5)%94143178827=0 at bad;omega)
  have earlierOff : TernaryReversal36Frontier.covers b=false := by
    apply Bool.eq_false_iff.mpr;intro h;have bad:=TernaryEvenDonorStrict.priorPhase h;omega
  have pureOff : covered b=false := by
    apply Bool.eq_false_iff.mpr;intro h;have bad:=PureOriginalGuard.row _ h;omega
  have evenOff : TernaryEvenDonorBook.covers b=false := by
    apply Bool.eq_false_iff.mpr;intro h;obtain ⟨w,mem,hw⟩:=List.any_eq_true.mp h
    exact fresh hit (w:=w) (List.mem_append_right _ mem) (beq_iff_eq.mp hw)
  have old : TernaryEvenDonorStrict.frontier b=FundedFullFrontier.frontier b := by
    simp only [TernaryEvenDonorStrict.frontier,TernaryEvenDonorStrict.root,frontierOf,
      earlierOff,pureOff,evenOff,Bool.false_or,Bool.false_eq_true,ite_false]
  obtain ⟨bot,fee⟩:=TernaryEvenDonorStrict.bottom t
  constructor
  · change ∃ w∈TernaryEvenDonorStrict.frontier b,_
    rw [old]
    exact FundedPopulationResidual.surviving_gate (TernaryEvenDonorStrict.growth t).1 bot fee offRoot
      (fun j h=>(TernaryEvenDonorWall.inside t j h).2.1)
  change frontier b=∅
  simp [frontier,frontierOf,root,hit]

theorem cofinal (N : ℕ) : ∃ b,N< b ∧ (TernaryEvenDonorStrict.frontier b).Nonempty ∧ frontier b=∅ := by
  have large:=(TernaryEvenDonorStrict.growth (idx N)).2
  have gt : N< B (idx N) := by unfold idx at large ⊢;omega
  obtain ⟨⟨w,keep,_⟩,empty⟩:=strict N
  exact ⟨B (idx N),gt,⟨w,keep⟩,empty⟩

def allRows := earlier ++ TernaryRow82Book.rows

theorem totals : allRows.length = 914 ∧
    (allRows.map (fun w => 7625597484987 / w.parent.2)).sum = 575888 := by
  decide +kernel

private theorem strip_hit {w : PositiveReversalCells.Cell} (mem : w ∈ allRows)
    {b : ℕ} (addr : b % w.parent.2 = w.parent.1) :
    TernaryReversal36Frontier.covers b=true ∨ TernaryEvenDonorBook.covers b=true ∨
      TernaryRow82Book.covers b=true := by
  have hit : allRows.any (fun y => b % y.parent.2 == y.parent.1) = true :=
    List.any_eq_true.mpr ⟨w,mem,beq_iff_eq.mpr addr⟩
  simp only [allRows,earlier,List.any_append,Bool.or_eq_true] at hit
  simp only [TernaryReversal36Frontier.covers,TernaryReversal33Price.covers,
    TernaryReversal30Book.covers,TernaryReversal33Book.covers,TernaryReversal36Rescue.covers,
    TernaryEvenDonorBook.covers,TernaryRow82Book.covers,Bool.or_eq_true]
  tauto

private theorem address_empty {w : PositiveReversalCells.Cell} (mem : w ∈ allRows)
    {b : ℕ} (addr : b % w.parent.2 = w.parent.1) : frontier b = ∅ := by
  rcases strip_hit mem addr with hit|hit|hit <;> simp [frontier,frontierOf,root,hit]

/-- Every one of the 914 strips empties the original funded menu on an explicit
arithmetic progression in any dyadic class, with one representative per full period. -/
theorem every_dyadic_class {w : PositiveReversalCells.Cell} (mem : w ∈ allRows)
    (k r : ℕ) : ∃ z < 2^k*w.parent.2, ∀ q : ℕ, let b := z+2^k*w.parent.2*q
      b ≡ r [MOD 2^k] ∧ b % w.parent.2 = w.parent.1 ∧ frontier b = ∅ := by
  have checked : allRows.all (fun y => decide (0<y.parent.2 ∧ y.parent.1<y.parent.2 ∧
      Nat.Coprime 2 y.parent.2))=true := by decide +kernel
  obtain ⟨pos,small,cop⟩:=of_decide_eq_true (List.all_eq_true.mp checked w mem)
  let z:=Nat.chineseRemainder (cop.pow_left k) r w.parent.1
  refine ⟨z.val,Nat.chineseRemainder_lt_mul (cop.pow_left k) _ _ (by positivity) pos.ne',?_⟩
  intro q
  have d₂ : 2^k ∣ 2^k*w.parent.2*q := ⟨w.parent.2*q,by ring⟩
  have d₃ : w.parent.2 ∣ 2^k*w.parent.2*q := ⟨2^k*q,by ring⟩
  have a:=z.prop.1.add (Nat.modEq_zero_iff_dvd.mpr d₂)
  have b:=z.prop.2.add (Nat.modEq_zero_iff_dvd.mpr d₃)
  have tag : (z.val+2^k*w.parent.2*q)%w.parent.2=w.parent.1 := by
    simpa only [Nat.ModEq,Nat.add_zero,Nat.mod_eq_of_lt small] using b
  exact ⟨by simpa only [Nat.add_zero] using a,tag,address_empty mem tag⟩

#print axioms every_dyadic_class

/-- A binary address which supports one of the three original bottom rows has a
genuine positive, paid bottom caller in every block of the common period. -/
theorem every_bottom_phase {w : PositiveReversalCells.Cell} (mem : w ∈ allRows)
    (k r : ℕ) (phase : r%32=20 ∨ r%16=11 ∨ r%32=18)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    ∃ z < 2^(5+k)*w.parent.2, ∀ q : ℕ, let b:=z+2^(5+k)*w.parent.2*q
      b ≡ r [MOD 2^(5+k)] ∧ 0<b ∧ Bottom b ∧ frontier b=∅ ∧
      (TriplingAgreementBelowWith W P b → Q P b) := by
  obtain ⟨z,small,hz⟩:=every_dyadic_class mem (5+k) r
  refine ⟨z,small,?_⟩
  intro q
  let b:=z+2^(5+k)*w.parent.2*q
  obtain ⟨bin,tag,empty⟩:=hz q
  change b ≡ r [MOD 2^(5+k)] at bin
  change b%w.parent.2=w.parent.1 at tag
  have checked : allRows.all (fun y=>decide (9∣y.parent.2 ∧ y.parent.1%9=1))=true := by decide +kernel
  obtain ⟨dvd,one⟩:=of_decide_eq_true (List.all_eq_true.mp checked w mem)
  have unit : b%9=1 := by rw [←Nat.mod_mod_of_dvd b dvd,tag,one]
  have dvd32 : 32 ∣ 2^(5+k) := ⟨2^k,by rw [pow_add];rfl⟩
  have h32 : b%32=r%32 := Nat.ModEq.of_dvd dvd32 bin
  have h16 : b%16=r%16 := Nat.ModEq.of_dvd ((by decide : 16∣32).trans dvd32) bin
  have bot : Bottom b := by
    change b%288=244 ∨ b%144=91 ∨ b%288=82
    omega
  refine ⟨bin,by omega,bot,empty,?_⟩
  intro below
  rcases strip_hit mem tag with hit|hit|hit
  · exact TernaryReversal36Frontier.pay inv b bot below hit
  · exact TernaryEvenDonorBook.pay inv b bot below hit
  · exact TernaryRow82Book.pay inv b bot below hit

#print axioms every_bottom_phase

#print axioms separating
#print axioms criterion
#print axioms strict
#print axioms cofinal
#print axioms remaining
end CollatzConjecture.TernaryBothEvenFrontier
