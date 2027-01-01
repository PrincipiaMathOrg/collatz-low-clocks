import Collatz.Community.Ledger.OriginalSourceDisjoint
import Collatz.Community.Ledger.WalletUnitActualArms
import Collatz.Community.Ledger.WalletOriginalLocalSaving
namespace CollatzConjecture.WalletOfficialSourceWindows
open Finset
open Row314ResidualBuyerRank (Source Live)
open Row314CommonRank (parent)
open Row314ExternalBudget (previous)
open Row314FundedBasin (Path)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open OriginalGapSaving (budget Fails floorSize)
open WholeParentPowerBlocks (constant)
open WalletUnitDonorCone (depthOf)
local notation "T" => shortcutStep

private theorem path (B x i : ℕ) : Path previous B x (T^[i] x) :=
  Row314FundedBasin.of_meets ⟨i,0,rfl⟩
private theorem floor {x : ℕ} (one : x%576=82) : x≤previous x :=
  Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra one)

private theorem impossible {x a b : ℕ} (live : Live x) (ap : 0<a) (bp : 0<b)
    (cheap1 : budget*a<x) (cheap2 : budget*b<x)
    (lo : Path previous (previous x) x a) (hi : Path previous (previous x) (9*x-1) b) : False :=by
  obtain ⟨one,gap,_⟩:=Row314ResidualBuyerRank.live_facts live
  have pos : 0<budget :=Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  have small {v : ℕ} (lt : budget*v<x) : v≤previous x/budget :=by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm];exact lt.le.trans (floor one)
  rcases gap with l|r
  · exact l _ ap (small cheap1) lo
  · exact r _ bp (small cheap2) hi

theorem fails {x : ℕ} (live : Live x) : Fails x :=by
  intro j ⟨pa,pb,ca,cb⟩
  exact impossible live pa pb ca cb (path _ _ j) (path _ _ j)

noncomputable def live_window (A Y : ℕ) : Finset ℕ :=by
  classical exact (Ioc A (A+Y)).filter Live
noncomputable def source_window (A Y : ℕ) : Finset ℕ :=by
  classical exact (Ioc A (A+Y)).filter Source
theorem physical_count (A Y : ℕ) :
    (live_window A Y).card^20 ≤ (floorSize+2^19*constant)*Y^19 :=by
  classical
  have sub : live_window A Y ⊆ WalletOriginalLocalSaving.callers A Y :=by
    intro b mem
    obtain ⟨inside,live⟩:=mem_filter.mp mem
    exact mem_filter.mpr ⟨inside,fails live⟩
  exact (Nat.pow_le_pow_left (card_le_card sub) _).trans (WalletOriginalLocalSaving.every_interval A Y)

theorem source_count (A Y : ℕ) :
    (source_window A Y).card^20 ≤ ((floorSize+2^19*constant)*288^19)*Y^19 :=by
  classical
  have inj : (source_window A Y).card≤(live_window (parent A) (288*Y)).card :=by
    apply card_le_card_of_injOn parent _
    · intro i hi j hj eq;unfold parent at eq;omega
    intro i h
    obtain ⟨within,src⟩:=mem_filter.mp h
    obtain ⟨p,u⟩:=mem_Ioc.mp within
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold parent;omega,by unfold parent;omega⟩,⟨i,rfl,src⟩⟩
  calc _ ≤ _ :=(Nat.pow_le_pow_left inj _).trans (physical_count (parent A) (288*Y))
       _ = _ :=by rw [mul_pow];ring

theorem neighborhood {b h k : ℕ} (bp : 0<b) (lo : T^[h] b=1) (hi : T^[k] (9*b-1)=1)
    (depth x : ℕ) (addr : x%2^(depthOf b h k budget depth)=b) : ¬Live x :=by
  intro live
  let M:=depthOf b h k budget depth
  let t:=x/2^M
  have eq : x=b+2^M*t :=by
    have v:=Nat.mod_add_div x (2^M);change x%2^M=b at addr;rw [addr] at v;exact v.symm
  by_cases zero : t=0
  · have xb : x=b :=by simpa only [zero,Nat.mul_zero,Nat.add_zero] using eq
    obtain ⟨u,pu,src⟩:=live
    have low : ReachesOne (parent u) :=by rw [pu,xb];exact (reachesOne_iff_shortcut _).mpr ⟨h,lo⟩
    have high : ReachesOne (9*parent u-1) :=by rw [pu,xb];exact (reachesOne_iff_shortcut _).mpr ⟨k,hi⟩
    rcases OriginalSourceDisjoint.counterexample src with no|no
    · exact no low
    · exact no high
  · obtain ⟨i,j,pa,pb,ca,cb⟩:=WalletUnitActualArms.endpoints bp lo hi budget depth t (Nat.pos_of_ne_zero zero)
    change 0<T^[i] (b+2^M*t) at pa
    change 0<T^[j] (9*(b+2^M*t)-1) at pb
    change budget*(T^[i] (b+2^M*t)+1)<b+2^M*t at ca
    change budget*(T^[j] (9*(b+2^M*t)-1)+1)<b+2^M*t at cb
    rw [←eq] at pa pb ca cb
    have sm {v : ℕ} (h : budget*(v+1)<x) : budget*v<x :=
      (Nat.mul_le_mul_left budget (Nat.le_succ v)).trans_lt h
    exact impossible live pa pb (sm ca) (sm cb) (path _ _ i) (path _ _ j)

set_option maxRecDepth 100000 in
theorem physical82 (x : ℕ) (hit : x%2^25302=82) : ¬Live x :=by
  have m : depthOf 82 70 89 budget 64=25302 :=by decide +kernel
  exact neighborhood (b:=82) (h:=70) (k:=89) (by decide) (by decide +kernel) (by decide +kernel)
    64 x ((congrArg (fun d : ℕ=>x%2^d) m).trans hit)

theorem remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h,parent h%2^25302≠82 → ¬Source h :=by
  rw [OriginalSourceDisjoint.empty_iff]
  constructor
  · intro none h _;exact none h
  · intro cb h src
    by_cases hit : parent h%2^25302=82
    · exact physical82 _ hit ⟨h,rfl,src⟩
    · exact cb h hit src

#print axioms physical_count
#print axioms source_count
#print axioms neighborhood
#print axioms physical82
#print axioms remaining
end CollatzConjecture.WalletOfficialSourceWindows
