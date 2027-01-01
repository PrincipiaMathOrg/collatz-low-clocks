import Collatz.Community.Ledger.Ray29SecondStock

/-! The two constructive membership lemmas for the original ray-29 Called receipt. -/
namespace CollatzConjecture.WalletRay29Called
open NativeUpperPathAPI Ray29SecondPool
open ThreeHeightSixGateCertificates (Gate)
open Row314FootRank (Foot CompanionBook)
open Row314FootCallerCheap (Paired)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors)
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 32000000
set_option Elab.async false
abbrev F := ThreeHeightSixGateCertificates.Form
abbrev val := ThreeHeightSixGateCertificates.value

theorem com {bs : List Gate} (book : CompanionBook bs) (j : ℕ)
    (w : j < bs.length) (f : F) (p q : ℕ)
    (a : val f p % bs[j].form.slope = bs[j].form.constant % bs[j].form.slope)
    (b : f.slope*q % bs[j].form.slope = 0) (z : ℕ) : Foot (val f (p+q*z)) := by
  refine ⟨bs,book,bs[j],List.getElem_mem _,?_⟩
  rw [show val f (p+q*z)=val f p+f.slope*q*z by
    simp only [val,ThreeHeightSixGateCertificates.value]
    ring]
  rw [Nat.add_mod,Nat.mul_mod,b,a];simp

theorem called {f : F} {gs bs : List Gate} (tag : Paired f gs) (i : ℕ)
    (hi : i < gs.length) (book : CompanionBook bs) (j : ℕ)
    (w : j < bs.length) (p q a s : ℕ)
    (ha : a = val gs[i].form p) (hs : s = gs[i].form.slope*q)
    (x : val f p % bs[j].form.slope = bs[j].form.constant % bs[j].form.slope)
    (y : f.slope*q % bs[j].form.slope = 0) (z : ℕ) : Floor LowDonors (a+s*z) := by
  refine .inl (.inl ⟨f,gs,tag,gs[i],List.getElem_mem _,p+q*z,com book j w f p q x y z,?_⟩)
  rw [ha,hs]
  simp only [val,ThreeHeightSixGateCertificates.value]
  ring

end
end CollatzConjecture.WalletRay29Called
