import Collatz.Community.Ledger.OriginalRowZeroTwelvePaired
import Collatz.Community.Ledger.OriginalOddEvenDonorCenterTransfer
import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Community.Ledger.OriginalRowZeroTwelveWallet

/-! # A cleared precision on the twelve-step original row-zero descent

The same positive center controls the whole one-block bank and puts a
linear lower bound on the odd cost of every upper ancestor in the
literal wallet. The observation horizon is for the actual original parent.
-/
namespace CollatzConjecture.OriginalRowZeroTwelveCentered

open Function FullHorizonOccupancy
open OriginalRowZeroTwelveReturn (B C Step)
open OriginalRowZeroTwelvePaired (short paid Reduction)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper)
open TriplingPhysicalBitHorizonWords (Route odds itinerary)
open OriginalPositiveCenterTwoBlockSparseBarrier (Possible)
open private bits period from Collatz.Community.Ledger.OriginalRowZeroTwelveReturn
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private short_head paid_head from Collatz.Community.Ledger.OriginalRowZeroTwelvePaired
open private witness_length from Collatz.Community.Ledger.TriplingFullHorizonProgression
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
open private atPair from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
open private old_pass from Collatz.Community.Ledger.OriginalRowZeroTwelveWallet
set_option maxRecDepth 15000
set_option Elab.async false
local notation "T" => shortcutStep

private theorem source_line (b a v : ℕ) :
    rowSource (B (a+2^b*v))=rowSource (B a)+(2^(6+b)*3^10)*v := by
  rw [(OriginalRowZeroTwelveReturn.sources _).1,(OriginalRowZeroTwelveReturn.sources _).1,pow_add]
  ring

private theorem parent_line (b a v : ℕ) :
    B (a+2^b*v)=8776+3^10*((18+16*a)+(16*2^b)*v) := by unfold B;ring

/-- Increasing ternary precision is compatible with full row-zero survival
in any fixed binary cylinder whose forced source prefix is noncontracting. -/
theorem bounded_live (b a L : ℕ)
    (head : ∀ i≤6+b, 2^i≤ shortcutSlope i (rowSource (B a))) :
    ∃ r>L, ∃ v>L, let H:=100*r; let p:=B (a+2^b*v)
      Step (a+2^b*v) ∧ p ≡ 8776 [MOD 3^(H+10)] ∧ p.log2+1≤435*r ∧ ¬Possible 52655 H := by
  let q₀:=2^(6+b)*3^10
  let n₀:=rowSource (B a)
  let D:=(n₀+3*q₀).log2+1
  let M:=D+L+100
  have large : 16≤100*M := by dsimp only [M];omega
  have small : 52655≤2^(100*M) := (by decide : 52655≤2^16).trans (Nat.pow_le_pow_right (by decide) large)
  obtain ⟨H,hH,clear⟩:=OriginalOddEvenDonorCenterTransfer.clear 52655 (100*M) small large (by decide)
  obtain ⟨r,hr,dim⟩ : ∃ r, H=100*r ∧ M≤r := by
    rcases hH with h|h
    · exact ⟨M,h,le_rfl⟩
    · exact ⟨32*M,h.trans (by ring),Nat.le_mul_of_pos_left M (by decide : 0<32)⟩
  subst H
  let H:=100*r
  let q:=q₀*3^H
  have qp : 0<q := by dsimp only [q,q₀];positivity
  have cp : (3^H).Coprime (16*2^b) := ((by decide : Nat.Coprime 3 16).mul_right
    ((by decide : Nat.Coprime 3 2).pow_right b)).pow_left H
  obtain ⟨v₀,vsmall,address⟩:=linear_class (a:=16*2^b) (b:=18+16*a) (t:=0) (by positivity : 0<3^H) cp
  let n:=rowSource (B (a+2^b*v₀))
  have field : n=n₀+q₀*v₀ := source_line b a v₀
  have near : n ≡ n₀ [MOD 2^(6+b)] := by
    rw [field,show q₀*v₀=2^(6+b)*(3^10*v₀) by dsimp only [q₀];ring]
    exact period ..
  have exponent : q=2^(6+b)*3^(10+H) := by dsimp only [q,q₀];rw [pow_add];ring
  have pre : ∀ i≤q.factorization 2, 2^i≤ shortcutSlope i n := by
    intro i hi
    rw [exponent,bits] at hi
    rw [slope_eq_of_modEq (near.of_dvd (pow_dvd_pow 2 hi))]
    exact head i hi
  have base : n+2*q ≤ (n₀+3*q₀)*3^H := by
    rw [field];dsimp only [q]
    have nv := Nat.le_mul_of_pos_right n₀ (by positivity : 0<3^H)
    have mv := Nat.mul_le_mul_left q₀ vsmall.le
    nlinarith only [nv,mv]
  have ternary : 3^H ≤ (2:ℕ)^(159*r) := by
    dsimp only [H];rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide +kernel) _
  have hbase : n₀+3*q₀ < 2^r := (Nat.lt_log2_self (n:=n₀+3*q₀)).trans_le
    (Nat.pow_le_pow_right (by decide) (by change D≤r;dsimp only [M] at dim;omega))
  have cap : n+2*q < 2^(160*r) := base.trans_lt <| calc
    _ < 2^r*3^H := Nat.mul_lt_mul_of_pos_right hbase (by positivity)
    _ ≤ 2^r*2^(159*r) := Nat.mul_le_mul_left _ ternary
    _ = _ := by rw [←pow_add];congr 1;omega
  have clock : (n+2*q).log2+1≤160*r := (Nat.log2_lt (by omega : n+2*q≠0)).mpr cap
  have gain : (2:ℕ)^(275*r+((n+2*q).log2+1))≤3^(275*r) := calc
    _ ≤ 2^(435*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide +kernel) _
  obtain ⟨t,lo,hi,live⟩:=witness_window n q (275*r) qp pre gain
  let v:=v₀+3^H*t
  have src : rowSource (B (a+2^b*v))=n+q*t := by
    rw [source_line,field];dsimp only [q,q₀,v,n₀];ring
  have ln:=witness_length (N:=n) qp lo hi
  have compare : B (a+2^b*v)≤n+q*t := by
    rw [←src];unfold rowSource B;omega
  have lift := (address v).mpr (period v₀ (3^H) t)
  obtain ⟨z,eqn⟩:=Nat.modEq_zero_iff_dvd.mp lift
  have parent : B (a+2^b*v)=8776+3^(H+10)*z := by
    rw [parent_line,eqn,pow_add];ring
  have lower := Nat.le_mul_of_pos_left t (by positivity : 0<3^H)
  have grows : 275*r < t := Nat.lt_two_pow_self.trans_le lo
  refine ⟨r,by dsimp only [M] at dim;omega,v,by dsimp only [M] at dim;dsimp only [v];omega,?_⟩
  exact ⟨OriginalRowZeroTwelveReturn.of_live (src ▸ live),parent ▸ period ..,
    by apply (Nat.log2_lt (by unfold B;omega : B (a+2^b*v)≠0)).mpr
       exact compare.trans_lt ((Nat.lt_log2_self (n:=n+q*t)).trans_le
         (Nat.pow_le_pow_right (by decide) (by omega))),clear⟩

/-- Simultaneous price conclusions for the bank and every ordinary
upper ancestor, independently of the ancestor's clock. -/
structure Wall (p H : ℕ) : Prop where
  bank : TriplingExactWordDecision.bank p (6*p-1)=false
  odd_cost : ∀ {y j}, 0<y → 196609*y≤p → T^[j] y=upper p → H<shortcutOddCount j y

private theorem advance_near {p c z : ℕ} (small : 8776≤p) (zpos : 0<z)
    (near : p ≡ 8776 [MOD c]) : z*p-1 ≡ z*8776-1 [MOD c] := by
  have pos : 0<z*p := Nat.mul_pos zpos (by omega)
  have vp : 0<z*8776 := Nat.mul_pos zpos (by decide)
  apply Nat.ModEq.add_right_cancel' 1
  simpa only [Nat.sub_add_cancel pos,Nat.sub_add_cancel vp] using near.mul_left z

private theorem wall {r p : ℕ} (_rp : 0<r) (low : 8776≤p) (near : p ≡ 8776 [MOD 3^(100*r+10)])
    (cap : p.log2+1≤435*r) (clear : ¬Possible 52655 (100*r)) : Wall p (100*r) := by
  have powers:=near.of_dvd (pow_dvd_pow 3 (by omega : 100*r+2≤100*r+10))
  have bank_phase : 6*p-1 ≡ 52655 [MOD 3^(100*r+2)] := advance_near low (by decide) powers
  have upper_phase : upper p ≡ 78983 [MOD 3^(100*r+2)] := advance_near low (by decide : 0<9) powers
  have tall : 6*p-1≤2^(12*(100*r)) := calc
    _ ≤ 8*2^(p.log2+1) := by have := Nat.lt_log2_self (n:=p);omega
    _ = 2^(3+(p.log2+1)) := by rw [pow_add 2 3];rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · cases check : TriplingExactWordDecision.bank p (6*p-1) with
    | false => rfl
    | true =>
      simp only [TriplingExactWordDecision.bank,List.any_eq_true,List.mem_range] at check
      obtain ⟨d,_,h,_,witness⟩:=check
      let u:=(2^d*(6*p-1)+1)/3^h
      let y:=2^h*u-1
      have facts : 0<u ∧ 0<y ∧ y+1=2^h*u ∧ 3^h*u=2^d*(6*p-1)+1 ∧ 196609*y≤p := by
        simpa only [atPair,decide_eq_true_eq,y,u] using witness
      obtain ⟨up,yp,e₁,e₂,fee⟩:=facts
      have route:=OriginalPositiveCenterTwoBlockBarrier.block_iff.mpr ⟨u,up,e₁,e₂⟩
      exact (OriginalOddEvenDonorCenterTransfer.no_donor (K:=196609) (by decide) (by decide)
        (by omega : 52655≤6*p-1) (by decide +kernel) bank_phase tall clear yp
        (by omega : 196609*y≤6*p-1) route).elim
  · intro y j yp fee hit
    obtain ⟨w,len,path⟩:=words j y
    have cost:=(itinerary path).2
    rw [len] at cost
    rw [cost]
    by_contra! early
    obtain ⟨z,zp,_,_,ratio⟩:=OriginalGradeTwoInverseBarrier.pull (by decide : 0<78983)
      (by unfold upper;omega : 78983≤upper p) upper_phase yp (hit ▸ path) early
    have low:= (Nat.le_mul_of_pos_right (upper p) zp).trans ratio
    have high:=Nat.mul_lt_mul_of_pos_right (by decide : 78983<196609) yp
    unfold upper at low
    omega

/-- Both the entire bank and the low-odd-cost portion of the inverse
recognizer are absent on cofinally many literal straight returns. -/
theorem cofinal (a b L : ℕ) (head : ∀ i≤6+b, 2^i≤ shortcutSlope i (rowSource (B a)))
    (lower : ∀ v, OriginalParentReturnWords.Meet (B (a+2^b*v)) (C (a+2^b*v))) :
    ∃ r>L, ∃ v>L, let u:=a+2^b*v; let p:=B u
      Reduction u ∧ p.log2+1≤435*r ∧ Wall p (100*r) := by
  obtain ⟨r,rp,v,vp,old,near,cap,clear⟩:=bounded_live b a L head
  exact ⟨r,rp,v,vp,⟨old,lower v⟩,cap,wall (by omega) (by unfold B;omega) near cap clear⟩

theorem cofinal_short (L : ℕ) : ∃ r>L, ∃ v>L,
    Reduction (short v) ∧ (B (short v)).log2+1≤435*r ∧ Wall (B (short v)) (100*r) :=
  cofinal _ _ L short_head fun v=>⟨22,33,(OriginalRowZeroTwelvePaired.short_clock v).1.trans
    (OriginalRowZeroTwelvePaired.short_clock v).2.symm⟩

theorem cofinal_paid (L : ℕ) : ∃ r>L, ∃ v>L,
    Reduction (paid v) ∧ (B (paid v)).log2+1≤435*r ∧ Wall (B (paid v)) (100*r) :=
  cofinal _ _ L paid_head fun v=>⟨56,67,(OriginalRowZeroTwelvePaired.paid_clock v).1.trans
    (OriginalRowZeroTwelvePaired.paid_clock v).2.symm⟩

/-- Through the actual horizon the remaining upper paths must exceed
the cleared odd count. The ordinary clock is otherwise unrestricted. -/
def UpperPath (p H : ℕ) : Prop := ∃ y j : ℕ, 0<y ∧ 196609*y≤p ∧ j≤p.log2+1 ∧
    H<shortcutOddCount j y ∧ T^[j] y=upper p

theorem Wall.fraction {p r j y : ℕ} (w : Wall p (100*r)) (size : p.log2+1≤435*r)
    (yp : 0<y) (fee : 196609*y≤p) (hit : T^[j] y=upper p) :
    20*(p.log2+1)<87*shortcutOddCount j y := by
  have odd:=w.odd_cost yp fee hit
  omega

/-- On the paid lower row all earlier alternatives in the historical
fourth test are settled. Membership is exactly failure of the remaining
high-odd-cost upper search at the full original horizon. -/
theorem decision {v H : ℕ} (it : Reduction (paid v)) (w : Wall (B (paid v)) H) :
    TriplingFullHorizonResidual.Residual4 (B (paid v)) ↔ ¬UpperPath (B (paid v)) H := by
  let p:=B (paid v)
  constructor
  · rintro res ⟨y,j,yp,cost,clock,_,hit⟩
    exact old_pass ⟨y,yp,cost,hit⟩ clock res
  intro no
  have miss (t : ℕ) (cap : t≤p.log2+1) : TriplingShortAncestorResidual.search p t (upper p)=false := by
    cases flag : TriplingShortAncestorResidual.search p t (upper p) with
    | false => rfl
    | true =>
      obtain ⟨y,j,yp,fee,clock,hit⟩:=(TriplingShortAncestorResidual.search_iff ..).mp flag
      exact (no ⟨y,j,yp,fee,clock.trans cap,w.odd_cost yp fee hit,hit⟩).elim
  have whole:=miss _ le_rfl
  have shallow:=miss (TriplingSymmetricResidual.clock p) (Nat.min_le_left ..)
  have inverse : TriplingShortAncestorResidual.shortAncestor p (upper p)=false := by
    rwa [←TriplingShortAncestorResidual.reverse_search_eq]
  have phase : p%144=10 := (OriginalRowZeroTwelveReturn.bounds (paid v)).2.2.2.2.1
  have forward:=OriginalRowZeroInheritedCallback.forward_miss (by dsimp [p,B];omega : 154≤p) phase it.parent_live
  have bank : TriplingExactWordDecision.bank p (6*p-1)=false := w.bank
  have row : 10+144*(p/144)=p := by omega
  change TriplingFullHorizonResidual.test4 (p/144)=false
  delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  dsimp only
  change ResistantTwoBlockNative.forwardCheck p (9*p-1)=false at forward
  change TriplingShortAncestorResidual.shortAncestor p (9*p-1)=false at inverse
  change TriplingShortAncestorResidual.search p (TriplingSymmetricResidual.clock p) (9*p-1)=false at shallow
  change TriplingShortAncestorResidual.search p (p.log2+1) (9*p-1)=false at whole
  simp only [row,forward,bank,shallow,whole,inverse,Bool.and_false,Bool.or_false]

#print axioms decision
#print axioms bounded_live
#print axioms cofinal_short
#print axioms cofinal_paid
end CollatzConjecture.OriginalRowZeroTwelveCentered
