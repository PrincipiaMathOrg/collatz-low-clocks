import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilySparseSourcePrice

namespace CollatzConjecture.OneFamilySparse16418ReturnedBuyer
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseSourceTransport
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

private def request : RequestRay := ⟨615,576,154,144⟩
private theorem registered : request ∈ paperRequests :=
  List.mem_of_getElem? (i:=0) (show paperRequests[0]? = some request from rfl)

def buyer (k : ℕ) := 47146042+150994944*k
def donor (k : ℕ) := 12586474+40310784*k
def owner (k : ℕ) := 50345895+161243136*k

/-- A cheaper original row-zero filing supplies both physical comparisons. -/
theorem original (k : ℕ) (held : drops (owner k) (Nat.size (owner k)) (owner k) = false)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer k)) : Q P (buyer k) := by
  have issued : S (donor k) := by
    have eqn : parent request (87405+279936*k)=donor k := by
      dsimp [request,parent,donor]; omega
    rw [←eqn]
    apply sparse_of_request registered (by decide) (by dsimp [request,parent]; omega)
    have who : source request (87405+279936*k)=owner k := by
      dsimp [source,request,owner]; omega
    simpa only [who] using held
  have smaller := OneFamilySparseSourcePrice.comparison (show 0<donor k by unfold donor; omega)
    (show donor k%9=1 by unfold donor; omega) (show donor k<buyer k by unfold donor buyer; omega)
    (fun _ => issued) below
  change P (donor k) ↔ P (9*(donor k)-1) at smaller
  change P (buyer k) ↔ P (9*(buyer k)-1)
  unfold buyer donor at *
  have low := (row 47146042 150994944 24 1493417 4782969 k (by decide +kernel) (by decide +kernel)).trans
    (row 12586474 40310784 11 1493417 4782969 k (by decide +kernel) (by decide +kernel)).symm
  have high := (row 424314377 1358954496 16 127438049 408146688 k (by decide +kernel) (by decide +kernel)).trans
    (row 113278265 362797056 3 127438049 408146688 k (by decide +kernel) (by decide +kernel)).symm
  rw [show 9*(12586474+40310784*k)-1=113278265+362797056*k by omega] at smaller
  rw [show 9*(47146042+150994944*k)-1=424314377+1358954496*k by omega]
  exact (move inv low).trans (smaller.trans (move inv high).symm)

theorem originalH72 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 2358625047595168847502435155728200066106) : Q P 2358625047595168847502435155728200066106 :=
  original 15620556457805427230082850692856 (by decide +kernel) inv below

#print axioms originalH72
theorem originalH48 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 17007401862309286785819042874) : Q P 17007401862309286785819042874 :=
  original 112635571839473557378 (by decide +kernel) inv below

#print axioms originalH48

#print axioms original
end CollatzConjecture.OneFamilySparse16418ReturnedBuyer
