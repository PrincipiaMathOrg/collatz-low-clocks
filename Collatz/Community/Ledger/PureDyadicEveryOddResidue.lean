import Collatz.Community.Ledger.PureDyadicShiftedDonor

namespace CollatzConjecture.PureDyadicEveryOddResidue
open TriplingNineStackedThree

private theorem choosePhase (M b p r : ℕ) (odd : M%2=1) :
    ∃ a : ℕ, a<M ∧ (b+2^p*a)%M=r%M := by
  have Mpos : 0<M := by omega
  let z := (M+1)/2
  let diff := r%M+M-b%M
  let a := (z^p*diff)%M
  have hz : 2*z=M+1 := by unfold z; omega
  have twoZ : Nat.ModEq M (2*z) 1 := by
    change (2*z)%M=1%M
    rw [hz]
    simp
  have inverse : Nat.ModEq M (2^p*z^p) 1 := by
    simpa only [mul_pow,one_pow] using twoZ.pow p
  have reduced : Nat.ModEq M a (z^p*diff) := Nat.mod_mod ..
  have next : Nat.ModEq M (2^p*a) diff := by
    calc
      _ ≡ 2^p*(z^p*diff) [MOD M] := (Nat.ModEq.refl _).mul reduced
      _ ≡ 1*diff [MOD M] := by
        rw [←Nat.mul_assoc]
        exact inverse.mul (Nat.ModEq.refl _)
      _ ≡ diff [MOD M] := by
        simpa only [one_mul] using (Nat.ModEq.refl diff : Nat.ModEq M diff diff)
  have small : b%M<M := Nat.mod_lt _ Mpos
  have sum : b%M+diff=r%M+M := by unfold diff; omega
  have left : Nat.ModEq M b (b%M) := (Nat.mod_mod ..).symm
  have right : Nat.ModEq M (r%M+M) r := by
    change (r%M+M)%M=r%M
    simp
  have link : Nat.ModEq M (b+diff) r := by
    calc
      _ ≡ b%M+diff [MOD M] := left.add (Nat.ModEq.refl _)
      _ ≡ r%M+M [MOD M] := by simpa only [sum] using Nat.ModEq.refl (r%M+M)
      _ ≡ r [MOD M] := right
  exact ⟨a,Nat.mod_lt _ Mpos,((Nat.ModEq.refl b).add next).trans link⟩

private theorem periodBound {M b N a : ℕ} (hb : b<N) (ha : a<M) : b+N*a<M*N := by
  calc
    _ < N+N*a := Nat.add_lt_add_right hb _
    _ = N*(a+1) := by ring
    _ ≤ N*M := Nat.mul_le_mul_left _ (by omega)
    _ = _ := Nat.mul_comm ..

theorem factor64 (M r : ℕ) (odd : M%2=1) :
    ∃ first : ℕ, first<M*2^21 ∧ first%M=r%M ∧
      ∀ j : ℕ, ∀ {P : ℕ→Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      let t := first+M*2^21*j
      let C := PureDyadicBetweenGrades24.donor (t-1)
      let B := PureDyadicBetweenGrades24.parent (t-1)
      64*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨a,ha,hm⟩ := choosePhase M 274382 21 r odd
  let first := 274382+2^21*a
  refine ⟨first,periodBound (by decide) ha,hm,?_⟩
  intro j P inv
  have t : first+M*2^21*j - 1=274381+2^21*(a+M*j) := by
    unfold first
    have expand : 274382+2^21*a+M*2^21*j=(274381+2^21*(a+M*j))+1 := by ring
    rw [expand,Nat.add_sub_cancel]
  dsimp only
  rw [t]
  exact PureDyadicBetweenGrades24.purchases (a+M*j) inv

theorem factor4096 (M r : ℕ) (odd : M%2=1) :
    ∃ first : ℕ, first<M*2^29 ∧ first%M=r%M ∧
      ∀ j : ℕ, ∀ {P : ℕ→Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      let t := first+M*2^29*j
      let C := PureDyadicShiftedDonor.source (t-1) PureDyadicShiftedDonor.shift54.i
      let B := PureDyadicShiftedDonor.source t 0
      (2:ℕ)^12*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨a,ha,hm⟩ := choosePhase M 168179921 29 r odd
  let first := 168179921+2^29*a
  refine ⟨first,periodBound (by decide) ha,hm,?_⟩
  intro j P inv
  have t : first+M*2^29*j=168179921+2^29*(a+M*j) := by unfold first; ring
  have s : (168179921+2^29*(a+M*j))-1=168179920+2^29*(a+M*j) := by omega
  dsimp only
  rw [t,s]
  exact PureDyadicShiftedDonor.gap12At168179921 (a+M*j) inv

#print axioms factor64
#print axioms factor4096
end CollatzConjecture.PureDyadicEveryOddResidue
