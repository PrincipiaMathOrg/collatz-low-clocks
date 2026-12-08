import Collatz.Community.Ledger.TriplingClockTenPolePriceBank

/-! The deep signed-minus-one bridge with explicit gate and interval contracts.
The orbit identities are those of TriplingTiedDeepBridge.fundedPair; no
compatibility assumption is transported to a changed induction rank. -/
namespace CollatzConjecture.TriplingClockNineSignedBridge
open Function TriplingAffineRoute
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
set_option maxHeartbeats 2000000

/-- One paid comparison and two affordable interval donors fund the deep
signed pair. The original parent's rank is retained throughout. -/
theorem funded_pair {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) {B n : ℕ}
    (trit : 9 ∣ n) (deep : 128 ∣ 1+3*n)
    (light : V (10+64*n) ≤ 10+64*n) (fee : 10+64*n < V B)
    (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ x,0<x → 38*x<V B → (P x ↔ P 1)) :
    (P (1+3*n) ↔ P 1) ∧ (P (2*(1+3*n)-1) ↔ P 1) := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ,1+3*n=128*(m+1) := by
    obtain ⟨v,hv⟩ := deep
    exact ⟨v-1, by clear * -hv;omega⟩
  have gate := below (10+64*n) (by omega)
    (by obtain ⟨v,hv⟩ := trit;clear * -hv;omega) (light.trans_lt fee)
  have cvis : shortcutStep^[5] (10+64*n)=2*(1+3*n)-1 := by
    rw [show 10+64*n=10+2^5*(2*n) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 10=1 by decide,show shortcutSlope 5 10=3 by decide];omega
  have uvis : shortcutStep^[13] (9*(10+64*n)-1)=242+243*m := by
    rw [show 9*(10+64*n)-1=24473+2^13*(3*m) by clear * -hm;omega,shortcutIterate_add_pow,
      show shortcutStep^[13] 24473=242 by decide,show shortcutSlope 13 24473=81 by decide];omega
  have nvis : shortcutStep^[5] (31+32*m)=242+243*m := by
    rw [show 31+32*m=31+2^5*m by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 31=242 by decide,show shortcutSlope 5 31=243 by decide]
  have lower := interval (m+1) (by omega)
    ((show 38*(m+1)<10+64*n by clear * -hm;omega).trans fee)
  have donor := interval (31+32*m) (by omega)
    ((show 38*(31+32*m)<10+64*n by clear * -hm;omega).trans fee)
  have lowvis : shortcutStep^[7] (1+3*n)=m+1 := by
    rw [hm];exact shortcutFork_halvings 7 (m+1)
  exact ⟨(labels hp lowvis).trans lower,(labels hp cvis).symm.trans (gate.trans
    ((labels hp uvis).trans ((labels hp nvis).symm.trans donor)))⟩

/-- The specific even bridge gate remains raw-priced at the frozen rank. -/
theorem raw_gate {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    {n : ℕ} (trit : n%81=45) :
    TriplingClockTenPolePriceBank.rank base (10+64*n) ≤ 10+64*n := by
  let k:=n/81
  have nk : n=45+81*k := by dsimp [k];rw [←trit,Nat.mod_add_div]
  have p := TriplingClockTenPolePriceBank.prices hb (2890,5184) k (by decide +kernel)
  rw [show TriplingClockTenPolePriceBank.rule.fee (2890,5184)=1 by decide,one_mul] at p
  change TriplingClockTenPolePriceBank.rank base (2890+5184*k) ≤ 2890+5184*k at p
  simpa only [show 10+64*n=2890+5184*k by omega] using p

/-- A factor-two original-parent budget suffices for the entire remaining
deep adjacent profile, with the gate's actual price supplied explicitly. -/
theorem physical {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) {B v : ℕ}
    (residue : v%54=1) (shape : 243*B=4+2048*v) (deep : 256 ∣ v+1)
    (wallet : 2*B≤V B) (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ x,0<x → 38*x<V B → (P x ↔ P 1))
    (light : V ((32*v-2)/3) ≤ (32*v-2)/3) : P v ↔ P (v+1) := by
  let n:=(v-1)/6
  have nv : v=1+6*n := by dsimp [n];omega
  have tr : 9∣n := by apply Nat.dvd_of_mod_eq_zero;clear * -residue nv;omega
  have dd : 128∣1+3*n := by obtain ⟨k,hk⟩:=deep;exact ⟨k,by clear * -hk nv;omega⟩
  have gate : (32*v-2)/3=10+64*n := by omega
  have cost : 10+64*n<V B :=
    (show 10+64*n<2*B by clear * -shape nv;omega).trans_le wallet
  obtain ⟨a,b⟩:=funded_pair hp tr dd (gate ▸ light) cost below interval
  have same : v=2*(1+3*n)-1 := by omega
  have step : shortcutStep (v+1)=1+3*n := by
    rw [shortcutStep,ite_eq_left (show Even (v+1) by rw [Nat.even_iff];omega)]
    omega
  exact (same ▸ b).trans ((hp (v+1)).trans (step ▸ a)).symm

#print axioms funded_pair
#print axioms raw_gate
#print axioms physical
end CollatzConjecture.TriplingClockNineSignedBridge
