import Collatz.Community.Ledger.WalletUnitDonorCone
import Collatz.Community.Ledger.WalletUnifiedResidual
namespace CollatzConjecture.WalletUnitDonorRank
open WalletUnitDonorArithmetic (Q)
open TriplingNineStackedThree (weight rank tier Free)
open WalletUnifiedResidual (V)
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private size from Collatz.Community.Ledger.WalletUnifiedResidual
local notation "T" => shortcutStep

def K:=152*weight 5
private theorem old_cap (n : ℕ) : rank n≤K*n :=by
  unfold rank
  split
  · apply Nat.mul_le_mul_right
    exact (rank_cap n).trans (by dsimp [K];omega)
  · dsimp only [K];ring_nf;exact le_rfl
private theorem fees (J : ℕ→ℕ) (n : ℕ) : n/128≤V J n ∧ V J n≤K*n :=by
  have old:=old_cap n
  have low:=size n
  unfold WalletUnifiedResidual.V WalletSelectiveQuote.W WalletUnifiedResidual.quote WalletQuoteUnion.quote
    WalletUniformScale.quote WalletNativeAffordable.quote
  split
  · split <;> constructor <;> omega
  · exact ⟨(Nat.div_le_self n 128).trans low,old⟩
def C:=128*(K+1)
theorem price {b d : ℕ} (lt : C*(d+1)<b) (J : ℕ→ℕ) : V J d<V J b :=by
  obtain ⟨ld,ud⟩:=fees J d
  obtain ⟨lb,ub⟩:=fees J b
  have h : 128*(K*d+1)≤C*(d+1) :=by dsimp only [C];nlinarith [Nat.zero_le K,Nat.zero_le d]
  omega

theorem local_exact {b h k : ℕ} (bp : 0<b) (lo : T^[h] b=1) (hi : T^[k] (9*b-1)=1)
    (depth : ℕ) : ∃ M,M=WalletUnitDonorCone.depthOf b h k C depth ∧ depth≤M ∧ b<2^M ∧ ∀ (J : ℕ→ℕ) (x : ℕ),x%2^M=b →
    ∀ {P : ℕ→Prop},(∀ n,P n↔P (T n)) → TriplingAgreementBelowWith (V J) P x → Q P x :=by
  obtain ⟨M,j,N,form,deep,bsmall,jp,cost,fund⟩:=WalletUnitDonorCone.quantified b h k bp lo hi C depth
  refine ⟨M,form,deep,bsmall,?_⟩
  intro J x addr P inv below
  let t:=x/2^M
  have eq : x=b+2^M*t :=by
    have e:=Nat.mod_add_div x (2^M)
    rw [addr] at e;exact e.symm
  apply eq.symm ▸ fund t inv
  intro l lim
  by_cases zero : t=0
  · simp only [zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    have one:=WalletUnitDonorArithmetic.walk inv 3 8
    change P 1 ↔ P 8
    exact (show T^[3] 8=1 by decide +kernel) ▸ one.symm
  · have tp : 0<t :=Nat.pos_of_ne_zero zero
    let d:=1+8*(3^j*t*l)
    have six : d%9=1 :=by
      obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le jp
      dsimp only [d];rw [pow_add]
      rw [show 1+8*(3^2*3^r*t*l)=1+9*(8*3^r*t*l) by ring];simp
    exact below d (by dsimp [d];omega) six (price (eq.symm ▸ cost t l tp lim) J)

theorem local_paid {b h k : ℕ} (bp : 0<b) (lo : T^[h] b=1) (hi : T^[k] (9*b-1)=1)
    (depth : ℕ) : ∃ M,depth≤M ∧ b<2^M ∧ ∀ (J : ℕ→ℕ) (x : ℕ),x%2^M=b →
    ∀ {P : ℕ→Prop},(∀ n,P n↔P (T n)) → TriplingAgreementBelowWith (V J) P x → Q P x :=by
  obtain ⟨M,_,data⟩:=local_exact bp lo hi depth
  exact ⟨M,data⟩

theorem local_reaches {b : ℕ} (bp : 0<b) (lo : ReachesOne b) (hi : ReachesOne (9*b-1))
    (depth : ℕ) : ∃ M,depth≤M ∧ b<2^M ∧ ∀ (J : ℕ→ℕ) (x : ℕ),x%2^M=b →
    ∀ {P : ℕ→Prop},(∀ n,P n↔P (T n)) → TriplingAgreementBelowWith (V J) P x → Q P x :=by
  obtain ⟨h,lh⟩:=(reachesOne_iff_shortcut _).mp lo
  obtain ⟨k,lk⟩:=(reachesOne_iff_shortcut _).mp hi
  exact local_paid bp lh lk depth

#print axioms price
#print axioms local_reaches
end CollatzConjecture.WalletUnitDonorRank
