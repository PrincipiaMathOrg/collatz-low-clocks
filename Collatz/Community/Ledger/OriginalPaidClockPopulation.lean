import Collatz.Community.Ledger.OriginalInverseClockScale
import Collatz.Community.Ledger.OriginalInverseCRTBlock
import Collatz.Community.Ledger.OriginalMiddleShieldArithmetic
namespace CollatzConjecture.OriginalPaidClockPopulation
open ThreeHeightSixGateCertificates (value endpoint upper)
open OriginalMiddleShieldArithmetic (b)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def start (H : ℕ) := (2299*6^H + 521838526463 - 379432229842)/521838526464

theorem interval {H q : ℕ} (length : 11≤H) (lo : start H≤q) (hi : q<start H+6^H) :
    2299*6^H≤value b q ∧ value b q<(521838526464+2299)*6^H :=by
  have big:=(Nat.pow_le_pow_right (by decide : 0<(6:ℕ)) length)
  norm_num at big
  unfold start at lo hi
  change _≤379432229842+521838526464*q ∧ 379432229842+521838526464*q<_ 
  omega

theorem tie (q : ℕ) : 1024*shortcutStep^[10] (9*value b q-1)=2187*value b q+250 :=by
  have x:=endpoint_value (upper b) 10 q (by decide)
  rw [upper_value _ _ (by decide)] at x
  have sheet : endpoint (upper b) 10=⟨810369420571,1114512556032⟩ :=by decide_cbv
  rw [x,sheet]
  change 1024*(810369420571+1114512556032*q)=2187*(379432229842+521838526464*q)+250
  ring

/-- Finite deduction from a certificate excluding every improving small-slope word on a list of phases. -/
theorem count {H bin : ℕ} (length : 11≤H) (phases : Finset ℕ)
    (bounded : ∀ r∈phases,r<3^H)
    (slope : ∀ q, q ≡ bin [MOD 2^H] → q%3^H∈phases → ∀ y i j : ℕ,0<y → i≤H → j≤H →
      shortcutStep^[i] y=shortcutStep^[j] (9*value b q-1) →
      9216*(2^i*shortcutSlope j (9*value b q-1))≤2187*(2^j*shortcutSlope i y) →
      2187*value b q+250≤1024*y) :
    ∃ buyers : Finset ℕ,buyers.card=phases.card ∧
      ∀ z∈buyers,2299*6^H≤z ∧ z<(521838526464+2299)*6^H ∧
      1024*shortcutStep^[10] (9*z-1)=2187*z+250 ∧
      ∀ y i j : ℕ,0<y → i≤H → j≤H → shortcutStep^[i] y=shortcutStep^[j] (9*z-1) →
        shortcutStep^[10] (9*z-1)≤y :=by
  obtain ⟨block,size,good⟩:=OriginalInverseCRTBlock.population (start H) bin phases bounded
  refine ⟨block.image (value b),?_,?_⟩
  · rw [←size]
    apply Finset.card_image_of_injOn
    intro v _ w _ eq
    change 379432229842+521838526464*v=379432229842+521838526464*w at eq
    omega
  · intro z hz
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨l,h,bi,ph⟩:=good q hq
    obtain ⟨low,high⟩:=interval length l h
    refine ⟨low,high,tie q,?_⟩
    intro y i j yp yi bj join
    by_contra! cheap
    have eq:=tie q
    have less : 1024*y<2187*value b q+250 :=by omega
    exact less.not_ge (slope q bi ph y i j yp yi bj join
      (OriginalInverseClockScale.necessary low yi bj join less))
#print axioms count
end CollatzConjecture.OriginalPaidClockPopulation
