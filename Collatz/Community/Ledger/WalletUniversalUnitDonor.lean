import Collatz.Community.Ledger.WalletUniversalAffineDonor
import Collatz.Community.Ledger.WalletOddBudgetSparse
import Collatz.Community.Ledger.WalletLastPivotRank
import Collatz.Community.Ledger.OriginalMarkedOwner
set_option maxRecDepth 60000
namespace CollatzConjecture.WalletUniversalUnitDonor
open Row314CommonRank (parent Guard Paid)
open Row314BatchRetainedShield (stock)
open PairedWalk (Sparse)
local notation "T" =>shortcutStep

/-- The literal interior gate b41472_37042[0] of the original common rank. -/
def unit (t : ℕ) :=571723570+301989888*t
def pick (j n : ℕ) :=WalletUniversalAffineDonor.donor 571723570 301989888 j n
def cutoff (j : ℕ) :=2*(301989888*3^j)
abbrev Good (j n : ℕ) :=WalletUniversalAffineDonor.Good 571723570 301989888 j n

theorem unit_price (t : ℕ) : stock (unit t)=unit t :=by
  have ready : RayPackedStock.Ready 571723570 301989888 :=RayPackedStock.interior
    .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  obtain ⟨fl,row,nr,_⟩:=ready t
  exact WalletLastPivotRank.stock_floor row nr fl

theorem original (j n : ℕ) : stock (pick j n)=pick j n :=unit_price _
theorem small (j n : ℕ) (large : cutoff j≤n) : 3^j*stock (pick j n)<n :=by
  rw [original]
  apply WalletUniversalAffineDonor.price (by decide)
  change (301989888*3^j)*2≤n
  simpa only [cutoff,Nat.mul_comm 2] using large

theorem all_positive (j : ℕ) : Sparse (fun n=>¬Good j n) :=
  WalletUniversalAffineDonor.density _ _ _ (by decide) (by decide)

theorem any_progression (j a s : ℕ) (sp : 0<s) : Sparse (fun t=>¬Good j (a+s*t)) :=
  WalletOddBudgetSparse.sparse_preimage (all_positive j) a s sp

/-- This witnesses both purchases with the exact same clock and a donor
below any requested reciprocal power of three of the original stock. -/
theorem receipt (j h : ℕ) (big : cutoff j≤parent h) (gd : Guard h) (ok : Good j (parent h)) :
    ∃ i,3^j*stock (pick j (parent h))<stock (parent h) ∧
      T^[i] (parent h)=T^[i] (pick j (parent h)) ∧
      T^[i] (9*parent h-1)=T^[i] (9*pick j (parent h)-1) ∧
      T^[i] (parent h)=T^[i] (9*pick j (parent h)-1) ∧
      T^[i] (9*parent h-1)=T^[i] (pick j (parent h)) :=by
  obtain ⟨i,a,b,c⟩:=ok
  exact ⟨i,(small j _ big).trans_le (OriginalMarkedOwner.physical gd),a,b.trans c.symm,a.trans c.symm,b⟩

theorem paid (j h : ℕ) (big : cutoff j≤parent h) (gd : Guard h) (ok : Good j (parent h)) :
    Paid stock h ∧ Row314PaidCrossed.PaidCrossed stock h :=by
  obtain ⟨i,price,lo,hi,crossLo,crossHi⟩:=receipt j h big gd ok
  let d:=pick j (parent h)
  have dp : 0<d :=by dsimp [d,pick,WalletUniversalAffineDonor.donor];omega
  have du : d%9=1 :=by dsimp [d,pick,WalletUniversalAffineDonor.donor];omega
  have cheap : stock d<stock (parent h) := (Nat.le_mul_of_pos_left _ (show 0<3^j by positivity)).trans_lt price
  exact ⟨.inr (.inr (.inl ⟨d,dp,du,cheap,⟨i,i,lo⟩,⟨i,i,hi⟩⟩)),.inr ⟨d,dp,du,cheap,⟨i,i,crossLo⟩,⟨i,i,crossHi⟩⟩⟩

theorem sparse_failure (j : ℕ) : Sparse (fun h=>cutoff j≤parent h ∧ Guard h ∧
    ¬(∃ i,3^j*stock (pick j (parent h))<stock (parent h) ∧
      T^[i] (parent h)=T^[i] (pick j (parent h)) ∧
      T^[i] (9*parent h-1)=T^[i] (9*pick j (parent h)-1) ∧
      T^[i] (parent h)=T^[i] (9*pick j (parent h)-1) ∧
      T^[i] (9*parent h-1)=T^[i] (pick j (parent h)))) :=by
  apply (any_progression j 82 288 (by decide)).subset
  rintro h ⟨big,gd,fail⟩ all
  exact fail (receipt j h big gd all)
#print axioms original
#print axioms small
#print axioms receipt
#print axioms paid
#print axioms sparse_failure
end CollatzConjecture.WalletUniversalUnitDonor

namespace CollatzConjecture.WalletSingleRayBlocks
open WalletUniversalAffineDonor (span skip donor Good)
open PairedWalk (Sparse)
local notation "T" =>shortcutStep

/-- Once the more heavily discounted donor index is unclamped,
adjacent ternary samples in the same original catalog are strictly
separated by a factor of three. -/
theorem gap (a s j n : ℕ) (sp : 0<s) (big : span s (j+1)*skip a s≤n) :
    3*donor a s (j+1) n<donor a s j n :=by
  let M:=span s j
  let q:=skip a s
  have mp : 0<M :=by dsimp [M,span];positivity
  have triple : span s (j+1)=3*M :=by dsimp [M,span];rw [pow_succ];ring
  rw [triple] at big
  let x:=n/M
  let y:=n/(3*M)
  have sy : q≤y :=(Nat.le_div_iff_mul_le (by positivity : 0<3*M)).mpr (by simpa [Nat.mul_comm q] using big)
  have tripleY : 3*y≤x :=(Nat.le_div_iff_mul_le mp).mpr (by
    have sm:=Nat.mul_div_le n (3*M);change 3*y*M≤n;convert sm using 1 <;> dsimp [y] <;> ring)
  have sx : q≤x :=by omega
  have diff : a<s*q :=by
    have:=Nat.mod_add_div a s;have:=Nat.mod_lt a sp
    dsimp [q,skip];rw [Nat.mul_add,Nat.mul_one];omega
  have eq (r : ℕ) (h : q≤r) : a+s*(r-q)+s*q=a+s*r :=by rw [Nat.add_assoc,←Nat.mul_add,Nat.sub_add_cancel h]
  have xx:=eq x sx
  have yy:=eq y sy
  have le:=Nat.mul_le_mul_left s tripleY
  have mult : s*(3*y)=3*(s*y) :=by ring
  rw [mult] at le
  unfold donor;rw [triple];change 3*(a+s*(y-q))<a+s*(x-q)
  omega

private theorem later {a b i j : ℕ} (hit : T^[i] a=T^[i] b) (le : i≤j) : T^[j] a=T^[j] b :=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [Nat.add_comm i v];exact (Function.iterate_add_apply T v i a).trans ((congrArg (T^[v]) hit).trans (Function.iterate_add_apply T v i b).symm)

def all (a s : ℕ) (J : Finset ℕ) (n : ℕ) := ∃ i,∀ j∈J,
  T^[i] n=T^[i] (donor a s j n) ∧
  T^[i] (9*n-1)=T^[i] (donor a s j n) ∧
  T^[i] (9*donor a s j n-1)=T^[i] (donor a s j n)

theorem sync {a s n : ℕ} (J : Finset ℕ) (every : ∀ j∈J,Good a s j n) : all a s J n :=by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j J off ih =>
    obtain ⟨i,f⟩:=ih (fun t ht=>every t (Finset.mem_insert_of_mem ht))
    obtain ⟨k,x,y,z⟩:=every j (Finset.mem_insert_self _ _)
    refine ⟨max i k,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|prev
    · exact ⟨later x (le_max_right ..),later y (le_max_right ..),later z (le_max_right ..)⟩
    · obtain ⟨m,o,p⟩:=f _ prev
      exact ⟨later m (le_max_left ..),later o (le_max_left ..),later p (le_max_left ..)⟩

theorem density (a s : ℕ) (ap : 0<a) (sp : 0<s) (J : Finset ℕ) :
    Sparse (fun n=>¬all a s J n) :=by
  apply (Sparse.finite J (fun j n=>¬Good a s j n)
    (fun j _=>WalletUniversalAffineDonor.density a s j ap sp)).subset
  intro n bad
  by_contra! every
  exact bad (sync J every)

#print axioms gap
#print axioms sync
#print axioms density
end CollatzConjecture.WalletSingleRayBlocks

namespace CollatzConjecture.WalletUniversalUnitDonor
open PairedWalk (Sparse)
open Row314BatchRetainedShield (stock)
theorem separated (j n : ℕ) (big : cutoff (j+1)≤n) :
    3*stock (pick (j+1) n)<stock (pick j n) :=by
  rw [original,original]
  apply WalletSingleRayBlocks.gap _ _ _ _ (by decide)
  change (301989888*3^(j+1))*2≤n
  simpa only [cutoff,Nat.mul_comm 2] using big

theorem common_clock (J : Finset ℕ) :
    Sparse (fun n=>¬WalletSingleRayBlocks.all 571723570 301989888 J n) :=
  WalletSingleRayBlocks.density _ _ (by decide) (by decide) J
#print axioms separated
#print axioms common_clock
end CollatzConjecture.WalletUniversalUnitDonor
