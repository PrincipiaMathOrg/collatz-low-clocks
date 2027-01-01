import Collatz.Community.Ledger.HeightOneCarrierWallet

namespace CollatzConjecture.HeightOneLiteralCarrier
open Function HeightOneCarrierWallet OneFamilyChainEndToEnd

/-- On a whole binary refinement in every mixed buyer progression both ports
reach the same affordable, prescribed positive input floor(B/524288).
The two original port clocks agree. The carrier clock may differ. -/
theorem funded_section (t d z : ℕ) :
    ∃ r e h k : ℕ, ∀ j : ℕ, let B:=t+2^d*3^z*(r+2^e*j)
      0 < B/524288 ∧ 196609*(B/524288) < B ∧
      shortcutStep^[h] B=shortcutStep^[k] (B/524288) ∧
      shortcutStep^[h] (9*B-1)=shortcutStep^[k] (B/524288) := by
  let M:=2^d*3^z
  let b:=t/524288+M-1
  have mpos : 0 < M := by dsimp[M];positivity
  have balance : b+1=t/524288+M := by dsimp[b];omega
  let a:=524288+t%524288
  obtain ⟨q,f,h,k,hit⟩:=paired a 19 0 b d z (by dsimp[a];omega)
  refine ⟨524288*(1+q),19+f,h,k,?_⟩;intro j;dsimp only
  let x:=q+2^f*j
  let i:=b+M*x
  let B:=t+M*(524288*(1+q)+2^(19+f)*j)
  change 0 < B/524288 ∧ 196609*(B/524288) < B ∧
    shortcutStep^[h] B=shortcutStep^[k] (B/524288) ∧
    shortcutStep^[h] (9*B-1)=shortcutStep^[k] (B/524288)
  have addr : B=t+524288*M*(1+x) := by dsimp[B,x];rw [pow_add];ring
  have packaged : B=a+524288*i := by
    rw [addr];dsimp[a,i]
    have digits:=Nat.mod_add_div t 524288
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  have quotient : B/524288=i+1 := by
    rw [packaged];dsimp[a];omega
  have nearby := hit j
  change shortcutStep^[h] (a+524288*i)=shortcutStep^[k] (i+1) ∧
    shortcutStep^[h] (9*(a+524288*i)-1)=shortcutStep^[k] (i+1) at nearby
  rw [←packaged] at nearby
  rw [quotient]
  exact ⟨by omega,by rw[packaged];dsimp[a];omega,nearby⟩

/-- The specified original Sparse interval pays the prescribed positive carrier
on every lift. These are separate original label-to-one conclusions. -/
theorem original (t d z : ℕ) : ∃ r e : ℕ, ∀ j : ℕ, let B:=t+2^d*3^z*(r+2^e*j)
    ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P B → (P B ↔ P 1) ∧ (P (9*B-1) ↔ P 1) := by
  obtain ⟨r,e,h,k,hit⟩ := funded_section t d z
  refine ⟨r,e,?_⟩;intro j;dsimp only;intro P inv below
  obtain ⟨positive,price,lo,hi⟩:=hit j
  let B:=t+2^d*3^z*(r+2^e*j)
  have coord : B/524288=B/524288-1+1 := by change 0 < B/524288 at positive;omega
  apply purchased (i:=B/524288-1) (h:=h) (k:=k) inv below
  · rw [←coord];exact price.le
  · rw [←coord];exact lo
  · rw [←coord];exact hi

#print axioms funded_section
#print axioms original
end CollatzConjecture.HeightOneLiteralCarrier
