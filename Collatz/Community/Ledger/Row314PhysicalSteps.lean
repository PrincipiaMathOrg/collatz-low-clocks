import Collatz.Community.Ledger.Row314PhysicalChain
import Collatz.Community.Ledger.ThreeRow303Closed

namespace CollatzConjecture.Row314PhysicalSteps
open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Height6 value)
open ThreeRow224Price (Live live_of_cheap)
open Row314PhysicalChain (Inv Pass Bill)
set_option maxRecDepth 60000
set_option maxHeartbeats 42000000

variable {P : ℕ → Prop} {b c d H : ℕ}

theorem classify (cheap : Cheap7 c) (off : ¬Height6 c) :
    Live c ∨ c%576=523 ∨ c%288=91 := by
  by_cases tag : c%288=244 ∨ c%288=82
  · exact Or.inl (live_of_cheap cheap tag)
  right
  rcases cheap with ⟨r,_⟩|⟨r,lo,_,_⟩|⟨r,_⟩
  · omega
  · by_contra h
    exact off ⟨r,by omega,lo⟩
  · omega

theorem pass523 (inv : Inv P) (row : b%576=523) : Pass P 34 b := by
  obtain ⟨t,rfl⟩ : ∃ t, b=523+576*t := ⟨b/576,by omega⟩
  intro buy
  apply Row303HeightFiveFullCover.pay inv t
  intro c cheap tag _ _ le
  exact buy c 0 (by decide) (Or.inl ⟨rfl,live_of_cheap cheap tag⟩) (by simpa using le)

theorem pass91 (inv : Inv P) (row : b%288=91) : Pass P 68 b := by
  obtain ⟨t,rfl⟩ : ∃ t, b=91+288*t := ⟨b/288,by omega⟩
  intro buy
  apply ThreeHeightFourFullCoverage.pay_all inv t
  intro c cheap off away _ _ le
  rcases classify cheap off with live|tag|hit
  · exact buy c 0 (by decide) (Or.inl ⟨rfl,live⟩) (by omega)
  · exact buy c 34 (by decide) (Or.inr (Or.inl ⟨rfl,tag⟩)) (by omega)
  exact (away hit).elim

theorem pass235 (inv : Inv P) (row : b%1152=235) : Pass P 102 b := by
  obtain ⟨k,bk⟩ : ∃ k, b=235+1152*k := ⟨b/1152,by omega⟩
  intro buy
  have covered : ThreeHeightSixLeaves.covered k=true :=
    (ThreeHeightSixLeaves.covered_exact k).mpr (by simp [ThreeHeightSixLeaves.residual])
  obtain ⟨l,mem,phase⟩ := List.any_eq_true.mp covered
  have lc : k%l.period=l.seed := of_decide_eq_true phase
  have form : k=l.seed+l.period*(k/l.period) := by
    have h := Nat.mod_add_div k l.period
    rw [lc] at h
    exact h.symm
  have e : value l.source (k/l.period)=b := calc
    _ = 235+1152*(l.seed+l.period*(k/l.period)) := by
      unfold value ThreeHeightSixGateCertificates.Leaf.source
      dsimp only
      ring
    _ = 235+1152*k := congrArg (fun u : ℕ => 235+1152*u) form.symm
    _ = _ := bk.symm
  have purchase := ThreeHeightSixGateCertificates.Leaf.sound inv
    (ThreeHeightSixLeaves.leaf_valid mem).1 (k/l.period)
    (fun c cheap separate _ _ size => by
      rw [e] at size
      rcases classify cheap separate with live|tag|hit
      · exact buy c 0 (by decide) (Or.inl ⟨rfl,live⟩) (by omega)
      · exact buy c 34 (by decide) (Or.inr (Or.inl ⟨rfl,tag⟩)) (by omega)
      exact buy c 68 (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl,hit⟩))) (by omega))
  rwa [e] at purchase

def Stock (P : ℕ → Prop) (H : ℕ) : Prop :=
  ∀ c, Live c → c < H → Q P c

/-- The single later dependency has a fixed 116-bit physical bound. -/
theorem close (inv : Inv P) (stock : Stock P H)
    (comp : ∀ c, c%4608=3250 → Pass P 116 c)
    (offer : Pass P d b) (room : 2^d*b < H) : Q P b := by
  induction d using Nat.strong_induction_on generalizing b with
  | _ d ih =>
    apply offer
    intro c k lt bill le
    have fit := le.trans_lt room
    rcases bill with ⟨rfl,live⟩|⟨rfl,row⟩|⟨rfl,row⟩|⟨rfl,row⟩|⟨rfl,row⟩
    · exact stock c live (by simpa using fit)
    · exact ih 34 lt (b:=c) (pass523 inv row) fit
    · exact ih 68 lt (b:=c) (pass91 inv row) fit
    · exact ih 102 lt (b:=c) (pass235 inv row) fit
    exact ih 116 lt (b:=c) (comp c row) fit

#print axioms classify
#print axioms pass523
#print axioms pass91
#print axioms pass235
#print axioms close
end CollatzConjecture.Row314PhysicalSteps
