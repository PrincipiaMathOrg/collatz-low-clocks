import Collatz.Community.Ledger.WalletFloorOriginal
import Collatz.Community.Ledger.WalletGlobalFloorCore
namespace CollatzConjecture.WalletGlobalFloorOriginal
open WalletGlobalFloorFamily (B U candidate)
open WalletGlobalFloorThresholds (graded affordable)
open WalletFloorAtlas (donor)
open Row314CostedPointed (K)
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)
open Row314ResidualBuyerRank (Source)
open Row314TwoFamilyIndependentFootprints (Shield)
open OriginalMarkedOwner (Mark tariff)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
theorem unit_tariff {e u:ℕ} (pu:0<u):old (candidate e u)=K*candidate e u ∧ candidate e u%9=1:=by
  classical
  obtain ⟨n,hn⟩:=WalletGlobalFloorFamily.index e pu
  obtain ⟨fl,mod,nr,_⟩:=WalletFloorOriginal.gated .near n
  rw [←hn] at fl mod nr
  have un:¬Mark Extra (candidate e u):=fun bad=>by
    have one:=bad.1.1;omega
  have stock:=WalletLastPivotRank.stock_floor mod nr fl
  exact ⟨(Row314CostlyTerminalLift.at_retained un).trans (congrArg (K*·) stock),by omega⟩

theorem bought {e u h:ℕ} (reg:U h=3^(45+e)*u) (cheap:old (candidate e u)<old (parent h)):PaidCrossed old h:=by
  classical
  have pu:0<u:=by apply Nat.pos_of_ne_zero;rintro rfl;rw [Nat.mul_zero] at reg;unfold U at reg;omega
  obtain ⟨lo,hi⟩:=WalletGlobalFloorFamily.paths reg
  exact Or.inr ⟨_,(WalletGlobalFloorFamily.start _ pu).1,(unit_tariff pu).2,cheap,⟨_,_,hi.symm⟩,⟨_,_,lo.symm⟩⟩

theorem universal {h g:ℕ} (hit:3^(662+2*g)∣U h):
    ∃e u,0<u ∧ U h=3^(45+e)*u ∧ 2^g*old (candidate e u)<old (parent h) ∧ PaidCrossed old h:=by
  classical
  obtain ⟨u,hu⟩:=hit
  let e:=617+2*g
  have he:45+e=662+2*g:=by dsimp [e];omega
  rw [←he] at hu
  have pu:0<u:=by apply Nat.pos_of_ne_zero;rintro rfl;rw [Nat.mul_zero] at hu;unfold U at hu;omega
  have bound:=graded .marked hu (g:=g) (by change 661+1+2*g≤45+e;omega)
  change 2^g*K*candidate e u<1*B h at bound
  have cheap:2^g*old (candidate e u)<old (parent h):=by
    rw [(unit_tariff pu).1,←Nat.mul_assoc]
    exact (show 2^g*K*candidate e u<parent h by simpa [B] using bound).trans_le (WalletCurrentGateBlocks.floor _)
  exact ⟨e,u,pu,hu,cheap,bought hu ((Nat.le_mul_of_pos_left _ (by positivity)).trans_lt cheap)⟩

theorem retained {e u h:ℕ} (reg:U h=3^(45+e)*u) (nm:¬Mark Extra (parent h)) (t:100≤45+e):PaidCrossed old h:=by
  classical
  have pu:0<u:=by apply Nat.pos_of_ne_zero;rintro rfl;rw [Nat.mul_zero] at reg;unfold U at reg;omega
  apply bought reg;rw [(unit_tariff pu).1,(show old (parent h)=K*tariff (parent h) from Row314CostlyTerminalLift.at_retained nm)]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos _)
  have small: candidate e u<parent h:=by simpa [WalletGlobalFloorThresholds.numerator,WalletGlobalFloorThresholds.denominator,B] using ((affordable .retained reg).2 t)
  exact small.trans_le (WalletRowOriginalPrice.physical _)

theorem marked_iff {e u h:ℕ} (reg:U h=3^(45+e)*u) (mark:Mark Extra (parent h)):
    old (candidate e u)<old (parent h) ↔ 662≤45+e:=by
  classical
  have pu:0<u:=by apply Nat.pos_of_ne_zero;rintro rfl;rw [Nat.mul_zero] at reg;unfold U at reg;omega
  rw [(unit_tariff pu).1,(show old (parent h)=parent h from Row314CostlyTerminalLift.at_discount mark)]
  have hb:=affordable .marked reg
  change (K*candidate e u<1*B h ↔ 661<45+e) at hb
  rw [one_mul,show B h=parent h by rfl] at hb
  omega

theorem shield_iff {e u h:ℕ} (reg:U h=3^(45+e)*u) (nm:¬Mark Extra (parent h))
    (one:(parent h)%576=82) (sh:Shield (parent h)):
    old (candidate e u)<old (parent h) ↔ 48≤45+e:=by
  classical
  have pu:0<u:=by apply Nat.pos_of_ne_zero;rintro rfl;rw [Nat.mul_zero] at reg;unfold U at reg;omega
  rw [(unit_tariff pu).1,(show old (parent h)=K*tariff (parent h) from Row314CostlyTerminalLift.at_retained nm),(show tariff (parent h)=2^30*parent h from shield_stock one sh),Nat.mul_lt_mul_left (Nat.succ_pos _)]
  have hb:=affordable .shield reg
  change (1*candidate e u<2^30*B h ↔ 47<45+e) at hb
  rw [one_mul,show B h=parent h by rfl] at hb
  omega

theorem only_marked {h:ℕ} (hit:3^48∣U h) (src:Source h):Mark Extra (parent h):=by
  classical
  by_contra nm
  have sh:Shield (parent h):=by rcases src.stalled with ⟨_,sh⟩|⟨m,_⟩ <;> first | exact sh | exact (nm m).elim
  obtain ⟨u,hu⟩:=hit
  have reg:U h=3^(45+3)*u:=hu
  exact src.crossed (bought reg ((shield_iff reg nm (Row314CostedPointed.only_height_one src.callback).1 sh).2 (by decide)))

theorem excluded {h:ℕ} (hit:3^662∣U h):¬Source h:=by
  classical
  obtain ⟨_,_,_,_,_,win⟩:=universal (h:=h) (g:=0) (by simpa using hit)
  exact fun bad=>bad.crossed win
#print axioms unit_tariff
#print axioms universal
#print axioms marked_iff
#print axioms shield_iff
#print axioms only_marked
#print axioms excluded
end CollatzConjecture.WalletGlobalFloorOriginal
