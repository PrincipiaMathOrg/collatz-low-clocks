import Collatz.Community.Ledger.FifthShortPurchase
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.FifthHardEven
open EvenCoverActualParent TriplingNineStackedThree
open FifthShortPaths (A)
set_option maxRecDepth 22000
set_option maxHeartbeats 400000
private theorem scaled_address {x : Nat} (row : x%3456=298) :
    x+4310=1152*(3*(x/3456)+4) := by
  have e:=Nat.mod_add_div x 3456
  rw [row] at e
  omega

private theorem cancel128 {x j : Nat} (h : 1152*x=18446744073709551616*j) :
    9*x=144115188075855872*j := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<128)
  simpa only [←Nat.mul_assoc] using h

theorem from_value {e : Nat} (row : e%3456=298) (deep : 18446744073709551616∣e+4310) :
    144115188075855872∣3*(e/3456)+4 := by
  rw [scaled_address row] at deep
  obtain ⟨j,hj⟩:=deep
  have dvd : 144115188075855872 ∣ 9*(3*(e/3456)+4) := ⟨j,cancel128 hj⟩
  exact (show Nat.Coprime 144115188075855872 9 by decide +kernel).dvd_of_dvd_mul_left dvd

theorem even_exponents (k : ℕ) : ∃ q,1584*2^(60+2*k)-4310=FifthShortPaths.source q ∧
    144115188075855872∣3*q+4 := by
  have mod3 : 4^k%3=1 := by
    induction k with
    | zero=>decide
    | succ k ih=>rw [Nat.pow_succ,Nat.mul_mod,ih] <;> decide
  let u:=4^k/3
  let t:=3+11*u
  have eq : 4^k=1+3*u := by dsimp [u];omega
  refine ⟨FifthShortPaths.q57 t,?_,(FifthShortPaths.hard_phase _).mp ⟨t,rfl⟩⟩
  have linear (n : ℕ) : 1584*(1152921504606846976*(1+3*n))-4310 =
      FifthShortPaths.source (FifthShortPaths.q57 (3+11*n)) := by
    unfold FifthShortPaths.source FifthShortPaths.q57
    omega
  rw [Nat.pow_add,Nat.pow_mul,show (2:ℕ)^2=4 by decide,show (2:ℕ)^60=1152921504606846976 by decide +kernel,eq]
  exact linear u

private theorem normal91 {n : ℕ} (row : n%1152=91) : MersenneFiveWords.normal n := by
  have low : ¬32∣3*n-1 := by omega
  have dvd : (32:ℕ)∣2^23 := ⟨262144, by decide +kernel⟩
  exact Or.inr ⟨by omega,fun bad=>low (dvd.trans bad),by omega⟩

theorem normal_owner_fee (k : ℕ) : W (A k+135)=81000*A k+10935000 := by
  have row : (A k+135)%1152=91 := by unfold A;omega
  calc
    W (A k+135)=81000*(A k+135) := MersenneAdjacentPrice.exact_fee (normal91 row)
    _ = 81000*A k+10935000 := by omega

private theorem room (q : ℕ) : 81000*A q < W (A q+135) := by
  rw [normal_owner_fee q]
  exact Nat.lt_add_of_pos_right (by decide)

theorem even_pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) :
    ∃ q, 1584*2^(60+2*k)-4310=FifthShortPaths.source q ∧
      (TriplingAgreementBelowWith W P (A q+135) →
       (P (1584*2^(60+2*k)-4310) ↔ P (9*(1584*2^(60+2*k)-4310)-1))) := by
  obtain ⟨q,form,phase⟩:=even_exponents k
  refine ⟨q,form,?_⟩
  intro wallet
  have paid := FifthShortPurchase.funded inv (A q+135) q wallet (Or.inl ⟨phase,room q⟩)
  exact (congrArg (fun x => P x ↔ P (9*x-1)) form).mpr paid

private theorem price_order (q x : ℕ) (row : x%144=91) :
    81000*A q < 81000*x ↔ A q+135≤x := by
  unfold A
  omega

theorem minimal_row303 {x : ℕ} (k : ℕ) (row : x%144=91) (fee : W x=81000*x) :
    W (A k)<W x ↔ A k+135≤x := by
  rw [FifthShortPurchase.price_A k,fee]
  exact price_order k x row

#print axioms from_value
#print axioms even_exponents
#print axioms normal_owner_fee
#print axioms even_pay
#print axioms minimal_row303
end CollatzConjecture.FifthHardEven
