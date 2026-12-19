import Collatz.Community.Ledger.OneFamilySparse2828EarlierBuyer
import Collatz.Community.Ledger.OneFamilySparse12217TerminalHeight
import Collatz.Community.Ledger.OneFamilySparse12217TailHorizon
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse2828UnitBuyer
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open OneFamilySparse2828EarlierBuyer (buyer donor)

def issued (t : ℕ) := 920327178987775+1803473947459584*t

theorem physical (t : ℕ) (ok : drops (issued t) (Nat.size (issued t)) (issued t) = false) :
    S (donor t) := by
  let j := 133149186773+260919263232*t
  have agree : parent mersenneRay j = donor t := by
    unfold parent mersenneRay donor
    dsimp [j]
    omega
  have src : source mersenneRay j = issued t := by
    unfold source mersenneRay issued
    dsimp [j]
    omega
  unfold S
  rw [←agree]
  apply sparse_of_request (List.mem_of_getElem? request_at_one) (by decide)
  · rw [agree]
    unfold donor
    omega
  · rwa [src]


theorem physical_price (t H M : ℕ) (hH : 128 ≤ H) (pos : 1 ≤ M) (cap : M ≤ 2187*2^((H-3)/121))
    (unit : 15968411+14348907*(273969519+536870912*t)=2^H*M) : S (donor t) := by
  apply physical
  suffices eqn : 2187*issued t+17803 = 2^(H+9)*M from
    OneFamilySparse12217TailHorizon.survives_of_terminal H M (issued t) hH pos cap eqn
      (OneFamilySparse12217TerminalHeight.terminal H M (issued t) hH pos eqn)
  have scale := congrArg (fun x : ℕ => 512*x) unit
  rw [pow_add]
  change 512*(15968411+14348907*(273969519+536870912*t))=512*(2^H*M) at scale
  calc 2187*issued t+17803 = 512*(15968411+14348907*(273969519+536870912*t)) := by unfold issued; omega
       _ = 512*(2^H*M) := scale
       _ = 2^H*2^9*M := by ring

theorem original (u H M : ℕ) (hH : 128 ≤ H) (pos : 1 ≤ M) (cap : M ≤ 2187*2^((H-3)/121))
    (unit : 15968411+14348907*u=2^H*M) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (378082666+339738624*u)) : Q P (378082666+339738624*u) := by
  obtain ⟨e,he⟩ : ∃ e, H = 29+e := ⟨H-29,by omega⟩
  have multiple : 15968411+14348907*u=536870912*(2^e*M) := by
    calc 15968411+14348907*u = 2^H*M := unit
         _ = 536870912*(2^e*M) := by rw [he,pow_add]; ring
  generalize 2^e*M = k at multiple
  have normal : u+536870912*(6290197*u+7000147)=273969519+536870912*(235350595*k) := by
    zify at multiple ⊢
    linear_combination (235350595 : ℤ) * multiple
  have residue : u%536870912=273969519 := by
    have h := congrArg (fun n : ℕ => n%536870912) normal
    simp only [Nat.add_mul_mod_self_left] at h
    exact h
  have repr : u=273969519+536870912*(u/536870912) := by
    rw [←residue]
    exact (Nat.mod_add_div u 536870912).symm
  have funded := physical_price (u/536870912) H M hH pos cap (by rw [←repr]; exact unit)
  have same := OneFamilySparse2828EarlierBuyer.raw (u/536870912)
  rw [←repr] at same
  rw [←same] at below ⊢
  exact OneFamilySparse2828EarlierBuyer.original (u/536870912) funded inv below

theorem selected_original (b H M : ℕ)
    (hit : HeightOneSparseJacobiOriginal.Accepts b 93078027781084522 (2^51*3^4))
    (hH : 128 ≤ H) (pos : 1 ≤ M) (cap : M ≤ 2187*2^((H-3)/121))
    (unit : 15968411+14348907*(273969519+536870912*((b-93078027781084522)/(2^51*3^4))) = 2^H*M)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨t, ht⟩ := (HeightOneSparseJacobiOriginal.actual_membership b 93078027781084522 51 4).mp hit
  have quotient : (b-93078027781084522)/(2^51*3^4)=t := by rw [ht]; omega
  rw [quotient] at unit
  have agree : b=378082666+339738624*(273969519+536870912*t) := by rw [ht]; omega
  rw [agree] at below ⊢
  exact original _ H M hH pos cap unit inv below

#print axioms selected_original

#print axioms physical
#print axioms physical_price
#print axioms original
end CollatzConjecture.OneFamilySparse2828UnitBuyer
