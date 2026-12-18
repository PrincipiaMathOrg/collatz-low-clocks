import Collatz.Community.Ledger.OriginalTwelveJointResidual
import Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
import Collatz.Community.Ledger.OriginalRowZeroTwelveShortPath
import Collatz.Community.Ledger.OriginalRowZeroLateCount
import Collatz.Community.Ledger.LastAffordableCertificate

/-! # Joint fourth-residual density for a direct return to a cheaper pair

On blocks of the paid twelve-step family the parent and its strictly
cheaper partner both lie in the historical fourth residual outside an
exceptional fraction tending to zero. The counts have a common physical
intercept and use the incoming path to the larger upper arm. The
arithmetic input to the late count is the published two-prime estimate.
-/
namespace CollatzConjecture.OriginalRowZeroTwelveResidualDensity

open Function Filter Finset
open WidePaidProgression (stride)
open WidePaidEnumeration (count)
open WidePaidDiophantine (CZRational23)
open OriginalRowZeroTwelveReturn (B C)
open OriginalRowZeroTwelvePaired (paid Reduction)
open OriginalTwelveJointResidual (NoUpper)
open TriplingFullHorizonResidual (Residual4)
open private last_point envelope from Collatz.Community.Ledger.LastAffordableCertificate
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The intercept is selected using only the physical construction. -/
noncomputable def intercept (m : ℕ) : ℕ :=
  if hm : 10≤ m then Classical.choose (OriginalRowZeroTwelvePaidBlock.block hm) else 0

noncomputable def parent (m t : ℕ) : ℕ := intercept m+stride m*t

private theorem physical {m : ℕ} (hm : 10≤ m) :
    2^(1000*m) ≤ intercept m ∧ intercept m ≡ 8776 [MOD 3^(10*m-1)] ∧
    ∀ t<count m, (parent m t).log2+1≤1251*m ∧
      ∃ v, parent m t=B (paid v) ∧ Reduction (paid v) := by
  simpa only [parent,intercept,dite_eq_left hm] using Classical.choose_spec (OriginalRowZeroTwelvePaidBlock.block hm)

def Good (m t : ℕ) : Prop := ∃ v, parent m t=B (paid v) ∧ Reduction (paid v) ∧
    Residual4 (B (paid v)) ∧ Residual4 (C (paid v)) ∧ NoUpper (parent m t) (2000*m)

noncomputable def exceptions (m : ℕ) : Finset ℕ := by
  classical
  exact (range (count m)).filter fun t=>¬Good m t

private theorem no_upper {m t : ℕ} (hm : 33≤ m) (ht : t<count m)
    (sh : t∉OriginalRowZeroTwelveShortPath.accepts m (intercept m))
    (late : t∉OriginalRowZeroLateCount.bad m (intercept m) (count m)) : NoUpper (parent m t) (2000*m) := by
  let P:=parent m t
  have large : 2^(1000*m)≤P := (physical (by omega : 10≤ m)).1.trans (Nat.le_add_right ..)
  have pos : 0<P := (by positivity : 0<(2:ℕ)^(1000*m)).trans_le large
  intro y j yp fee clock hit
  have input : ∃ x i : ℕ, 0<x ∧ x≤P/196609 ∧ i≤2000*m ∧ T^[i] x=9*P-1 := by
    exact ⟨y,j,yp,(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm y] using fee),clock,hit⟩
  obtain ⟨z,i,zp,wallet,timer,high,band,safe⟩ := last_point (by omega : P/196609<9*P-1) input
  by_cases first : i≤100*m
  · apply sh
    apply OriginalRowZeroTwelveShortPath.mem_accepts.mpr
    have cost:=(Nat.le_div_iff_mul_le (by decide : 0<196609)).mp wallet
    have eqP : P=intercept m+stride m*t := rfl
    rw [eqP] at cost high
    exact ⟨ht,z,i,zp,by omega,first,high⟩
  · exact late (OriginalRowZeroLateCount.mem_of_last_time hm ht zp (by omega) large timer wallet high band safe
      (fun enough stay=>envelope zp i enough stay))

private theorem cover {m : ℕ} (hm : 33≤ m) : exceptions m ⊆
    OriginalRowZeroTwelveShortPath.accepts m (intercept m) ∪ OriginalRowZeroLateCount.bad m (intercept m) (count m) := by
  classical
  intro t member
  obtain ⟨inside,no⟩:=Finset.mem_filter.mp member
  have ht:=Finset.mem_range.mp inside
  apply Finset.mem_union.mpr
  by_contra! both
  have noPath : NoUpper (parent m t) (2000*m) := no_upper hm ht both.1 both.2
  obtain ⟨cap,v,eqn,step⟩:=(physical (by omega : 10≤ m)).2.2 t ht
  have view : NoUpper (parent m t) (2000*m) := noPath
  rw [eqn] at cap view
  obtain ⟨par,chi⟩:=OriginalTwelveJointResidual.paired (by omega : 10≤ m) step.toStep (by omega) view
  exact no ⟨v,eqn,step,par,chi,noPath⟩

/-- At every sufficiently large scale the joint exceptions occupy at
most one part in K of the complete constructed block. -/
theorem scaled (cz : CZRational23) (K : ℕ) :
    ∀ᶠ m in atTop, K*(exceptions m).card≤count m := by
  classical
  filter_upwards [OriginalRowZeroTwelveShortPath.scaled (2*K),OriginalRowZeroLateCount.scaled cz (2*K),
    eventually_ge_atTop (33:ℕ)] with m short late hm
  obtain ⟨low,near,_⟩:=physical (by omega : 10≤ m)
  have s:=short (intercept m) low near
  have l:=late (intercept m) ((by positivity : 0<(2:ℕ)^(1000*m)).trans_le low)
  have size:=(Finset.card_le_card (cover hm)).trans (Finset.card_union_le ..)
  have est:=Nat.mul_le_mul_left (2*K) size
  rw [Nat.mul_add] at est
  have result:=(est.trans (Nat.add_le_add s l))
  rw [Nat.mul_assoc] at result
  omega

/-- Both distinct endpoints of the direct induction can exceed any given
bound while both fail all four historical recognizers. -/
theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ v, L<C (paid v) ∧ L<B (paid v) ∧
    Reduction (paid v) ∧ Residual4 (B (paid v)) ∧ Residual4 (C (paid v)) := by
  classical
  obtain ⟨cut,small⟩:=Filter.eventually_atTop.1 (scaled cz 2)
  let m:=max cut (2*L+33)
  have hcut : cut≤ m := le_max_left ..
  have hL : 2*L+33≤ m := le_max_right ..
  have cardPos := (by positivity : 0<(2:ℕ)^(200*m)).trans_le (WidePaidEnumeration.count_lower (by omega : 4≤ m))
  have two:=small m hcut
  have lt : (exceptions m).card < (range (count m)).card := by rw [Finset.card_range]; omega
  obtain ⟨t,inside,out⟩:=Finset.exists_mem_notMem_of_card_lt_card lt
  have found : Good m t := Classical.byContradiction fun bad=>out (Finset.mem_filter.mpr ⟨inside,bad⟩)
  obtain ⟨v,eqn,red,rb,rc,_⟩:=found
  have scale : m<2^(1000*m) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : m≤1000*m))
  have floor : 2^(1000*m)≤parent m t := (physical (by omega : 10≤ m)).1.trans (Nat.le_add_right ..)
  rw [eqn] at floor
  obtain ⟨bal,less,_,low,_,_⟩:=OriginalRowZeroTwelveReturn.bounds (paid v)
  exact ⟨v,by omega,by omega,red,rb,rc⟩

#print axioms scaled
#print axioms cofinal
end CollatzConjecture.OriginalRowZeroTwelveResidualDensity
