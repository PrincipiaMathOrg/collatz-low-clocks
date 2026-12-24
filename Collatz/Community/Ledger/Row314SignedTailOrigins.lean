import Collatz.Community.Ledger.Row314SignedTailOriginPart00
import Collatz.Community.Ledger.Row314SignedTailOriginPart01
import Collatz.Community.Ledger.Row314SignedTailOriginPart02
import Collatz.Community.Ledger.Row314SignedTailOriginPart03
import Collatz.Community.Ledger.Row314SignedTailOriginPart04
import Collatz.Community.Ledger.Row314SignedTailOriginPart05
import Collatz.Community.Ledger.Row314SignedTailOriginPart06
import Collatz.Community.Ledger.Row314SignedTailOriginPart07
import Collatz.Community.Ledger.Row314SignedTailOriginPart08
import Collatz.Community.Ledger.Row314SignedTailOriginPart09
import Collatz.Community.Ledger.Row314SignedTailOriginPart10
import Collatz.Community.Ledger.Row314SignedTailOriginPart11
import Collatz.Community.Ledger.Row314SignedTailOriginPart12
import Collatz.Community.Ledger.Row314SignedTailOriginPart13
import Collatz.Community.Ledger.Row314SignedTailOriginPart14
import Collatz.Community.Ledger.Row314SignedTailOriginPart15
import Collatz.Community.Ledger.Row314SignedTailOriginPart16
import Collatz.Community.Ledger.Row314SignedTailOriginPart17
import Collatz.Community.Ledger.Row314SignedTailOriginPart18
import Collatz.Community.Ledger.Row314SignedTailOriginPart19
import Collatz.Community.Ledger.Row314SignedTailOriginPart20
import Collatz.Community.Ledger.Row314SignedTailOriginPart21
import Collatz.Community.Ledger.Row314SignedTailOriginPart22
import Collatz.Community.Ledger.Row314SignedTailOriginPart23
import Collatz.Community.Ledger.Row314SignedTailOriginPart24
import Collatz.Community.Ledger.Row314SignedTailOriginPart25

namespace CollatzConjecture.Row314SignedTailOrigins
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

open Row314CompFiveData

private theorem bookOK : G header 0 Row314CompFiveGraph.book.get := (ag (a:=2825) (ag (a:=1479) (ag (a:=674) (ag (a:=189) p0 (ag (a:=199) p1 p2)) (ag (a:=232) p3 (ag (a:=263) p4 p5))) (ag (a:=687) (ag (a:=297) p6 (ag (a:=241) p7 p8)) (ag (a:=332) (ag (a:=141) p9 p10) (ag (a:=159) p11 p12)))) (ag (a:=995) (ag (a:=555) (ag (a:=190) p13 (ag (a:=203) p14 p15)) (ag (a:=121) p16 (ag (a:=151) p17 p18))) (ag (a:=460) (ag (a:=147) p19 (ag (a:=170) p20 p21)) (ag (a:=300) (ag (a:=142) p22 p23) (ag (a:=168) p24 p25)))))



private def srcStart (r : Ray) := r.claimStart+r.claimStep*r.start
private def srcStep (r : Ray) := r.claimStep*r.step
private def claimOf (r : Ray) : Claim := ⟨⟨r.claimStart,r.claimStep⟩,r.claimFee⟩

private theorem addresses : states.all (fun r => decide (Matches header r.index (claimOf r)) &&
    decide ((srcStart r,srcStep r)∈sourceRays))=true := by decide +kernel

/-- A selected physical source at companion five lies on one of the listed progressions. -/
theorem source_candidates {b : ℕ × ℕ} (mem : b∈buyerRays) {h w : ℕ} (five : h%8=7)
    (hit : Row314CostedPointed.terminal h (b.1+b.2*w)) :
    ∃ p∈sourceRays, ∃ k : ℕ, Row314CommonRank.parent h=p.1+p.2*k := by
  obtain ⟨z,picked,used,_⟩ := hit
  obtain ⟨found,chosen,hw,physical,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  have same : z=found := Option.some.inj (picked.symm.trans chosen)
  subst found
  obtain ⟨r,rmem,ri,k,hu⟩ := walk bookOK used b mem w rfl
  obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp addresses r rmem)
  have idx : header z.index=some (claimOf r) := by simpa only [ri] using matched (of_decide_eq_true valid)
  have eq : z.claim=claimOf r := Option.some.inj (hw.symm.trans idx)
  have source : srcStart r+srcStep r*k = 2098+2304*(h/8) := by
    rw [eq,hu] at physical
    simpa only [value,claimOf,srcStart,srcStep,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using physical
  have parentEq : Row314CommonRank.parent h=2098+2304*(h/8) := by unfold Row314CommonRank.parent; omega
  exact ⟨(srcStart r,srcStep r),of_decide_eq_true rest,k,parentEq.trans source.symm⟩

#print axioms source_candidates
end CollatzConjecture.Row314SignedTailOrigins
