import Collatz.Community.Ledger.WalletLadderFullSavings
import Collatz.Community.Ledger.WalletLadderWindows
namespace CollatzConjecture.WalletOriginalIntervalLadder
open WalletAffineWordEdges (blocked)
open WalletLadderRemainder (menu)
open WalletLadderGlobal (stride)
open WalletLadderWords (C x)
open WalletLadderIntervals (period Late)
open WalletLadderQuantile (depth)
open WalletLadderFullSavings (Portfolio)
open Row314PrepaidFrontier (old)
open WalletCappedBlocks (Ticket)
open PairedWalk (hits)
theorem portfolio {i G d r:ℕ} (iw:i<stride G) (rw:r<2^d) (out:r∉blocked (menu i G) d) (l:ℕ) (tp:0<r+2^d*l):
    Portfolio G (5049+stride G*(r+2^d*l)+i):=by
  let t:=r+2^d*l
  let n:=WalletOriginalLadder.index G t i
  have j:=WalletLadderRemainder.join rw out l
  have checks (a:ℕ) (ha:a≤G):Ticket old (G-a) n (3^a*t) (20+d) (20+d):=by
    change 2^(G-a)*old (C (3^a*t))<old (x G t i) ∧ _ ∧ _
    have donor:=j.2.2 a ha
    exact ⟨(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide:2≤3) (G-a))).trans_lt (WalletOriginalLadder.price ha tp i),j.1.trans donor.1.symm,j.2.1.trans donor.2.symm⟩
  have first:=checks 0 (Nat.zero_le G)
  exact ⟨t,i,20+d,tp,iw,rfl,fun a ha=>⟨WalletOriginalLadder.price ha tp i,checks a ha⟩,WalletCappedBlocks.buy first,WalletCurrentGateBlocks.no_source first⟩
theorem window : ∃ C:ℝ,0<C ∧∀G d M a:ℕ,0<d→period G d≤M→
    (d.sqrt:ℝ)*(hits (Late (fun h=>¬Portfolio G h) G) a M:ℝ)≤C*(G+1:ℕ)*M:=by
  obtain ⟨C,cp,h⟩:=WalletLadderIntervals.uniform
  exact ⟨C,cp,fun G d M a dp mp=>h G d M a dp mp _ (fun _ i _ r o l t no=>no (portfolio i r o l t))⟩
theorem growing : ∃ C:ℝ,0<C ∧∀G M a:ℕ,period G (depth G)≤M→
    (G+1:ℕ)*(hits (fun h=>¬Portfolio G h) a M:ℝ)≤C*M:=by
  obtain ⟨C,cp,h⟩:=WalletLadderQuantile.tradeoff
  exact ⟨C,cp,fun G M a mp=>h G M a mp _ (fun _ i _ r o l t no=>no (portfolio i r o l t))⟩
theorem explicit : ∃ C:ℝ,0<C ∧∀G M a:ℕ,2^((G+1)^4+449+2*G)≤M→
    (G+1:ℕ)*(hits (fun h=>¬Portfolio G h) a M:ℝ)≤C*M:=by
  obtain ⟨C,cp,h⟩:=growing
  refine ⟨C,cp,fun G M a size=>h G M a ?_⟩
  apply (WalletLadderQuantile.period_le G _).trans
  simpa only [depth,←pow_mul] using size
#print axioms portfolio
#print axioms window
#print axioms growing
end CollatzConjecture.WalletOriginalIntervalLadder
