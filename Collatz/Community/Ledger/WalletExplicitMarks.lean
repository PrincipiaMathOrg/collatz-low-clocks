import Collatz.Community.Ledger.WalletPositiveDiscounts
import Collatz.Community.Ledger.WalletTwoCycleWall
namespace CollatzConjecture.WalletExplicitMarks
open WalletOriginalDiscountIdeal (AnyDiscount)
open WalletOwnerSearchWindow (Eligible)
open Row314EnvelopeLocate (Contact)
open Row314CompFiveGraph (book Used)
open Row314CompFiveLocate (pick pick_spec)
open Row314CommonRank (Guard parent)
open ThreeHeightSixGateCertificates (value)
open Row314CostedPointed (terminal)
set_option maxRecDepth 70000
set_option maxHeartbeats 5000000
def selected (a : ℕ) := (pick a).map fun z=> (z.index,z.parameter,z.claim.fee)
def primitive (i u c : ℕ) :=
  match book.get i with
  | none => false
  | some n => n.edges.any fun e=> e.prior.isNone && decide (value e.gate.form u=c)

theorem used {i u c : ℕ} (hit : primitive i u c=true) : Used i u c :=by
  unfold primitive at hit
  cases hn : book.get i with
  | none => simp [hn] at hit
  | some n =>
    rw [hn] at hit
    obtain ⟨e,mem,ok⟩ := List.any_eq_true.mp hit
    obtain ⟨pr,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain rfl := of_decide_eq_true eq
    exact .primitive hn mem (Option.isNone_iff_eq_none.mp pr)

theorem terminal_of {h i u f c : ℕ} (sel : selected (h/8)=some (i,u,f))
    (hit : primitive i u c=true) (budget : c ≤ f*parent h) : terminal h c :=by
  obtain ⟨z,hz,_,_,_⟩:=pick_spec (h/8)
  have v:=sel
  simp only [selected,hz,Option.map_some,Option.some.injEq,Prod.mk.injEq] at v
  exact ⟨z,hz,by simpa only [v.1,v.2.1] using used hit,by simpa only [v.2.2] using budget⟩

private theorem guard_of {h : ℕ} (one : ¬64∣46+162*h) (two : ¬128∣56+216*h)
    (three : (3*(82+288*h)-278)%4194304≠0) : Guard h :=by
  intro bad
  rcases bad with a|b|⟨g,w,eq,_⟩
  · exact one a
  · exact two b
  · have small : 4^11 ∣ (3*(82+288*h)-278) :=by
      apply dvd_trans (pow_dvd_pow 4 (show 11≤g+11 by omega))
      exact ⟨w,by change 3*(82+288*h)=278+4^(g+11)*w at eq;omega⟩
    exact three (Nat.mod_eq_zero_of_dvd small)

private theorem eligible_small : Eligible 28306 55 :=by
  refine ⟨by decide,guard_of (by decide) (by decide) (by decide),by decide,by decide,?_,?_⟩
  · rintro ⟨t,p⟩;rcases p with e|e|e|e|e|e <;> omega
  · exact terminal_of (i:=87) (u:=0) (f:=5435931856) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem eligible_sharp : Eligible 256978 4015 :=by
  refine ⟨by decide,guard_of (by decide) (by decide) (by decide),by decide,by decide,?_,?_⟩
  · rintro ⟨t,p⟩;rcases p with e|e|e|e|e|e <;> omega
  · exact terminal_of (i:=1958) (u:=1) (f:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem first : AnyDiscount 28306 :=
  (WalletOwnerSearchWindow.characterized _).mpr ⟨55,eligible_small,WalletTwoCycleWall.first⟩

theorem sharp : Eligible 256978 4015 ∧ ¬OriginalPaidRayResidual.Merged (parent 4015) ∧
    2*parent 4015=9*256978+2 ∧ AnyDiscount 256978 :=
  ⟨eligible_sharp,WalletTwoCycleWall.sharp,by decide,(WalletOwnerSearchWindow.characterized _).mpr ⟨4015,eligible_sharp,WalletTwoCycleWall.sharp⟩⟩

theorem same_tariff : ∃ n,WalletPositiveDiscounts.test n 28306 ∧ WalletPositiveDiscounts.test n 256978 :=
  ⟨1156402,WalletPositiveDiscounts.witness eligible_small WalletTwoCycleWall.first (by decide),
    WalletPositiveDiscounts.witness eligible_sharp WalletTwoCycleWall.sharp (by decide)⟩
#print axioms first
#print axioms sharp
#print axioms same_tariff
end CollatzConjecture.WalletExplicitMarks
