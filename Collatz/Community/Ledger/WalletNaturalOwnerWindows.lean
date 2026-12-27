import Collatz.Community.Ledger.WalletOwnerPositiveWindow
import Collatz.Community.Ledger.WalletNaturalOwners
namespace CollatzConjecture.WalletNaturalOwnerWindows
open WalletDyadicSourceClassification (owner terminal)
open WalletOwnerPositiveWindow (point depth unmarked no_source)
open WalletNaturalOwners (clock)
open Row314ResidualBuyerRank (Source)
open Row314CommonRank (parent)
open RayFortyClass1841 (Mark)
local notation "T" =>shortcutStep

private theorem fit {t : ℕ} (small : t<4096) (y : ℕ) :
    ∃ n,t+2^475*y=point t (clock t).1 (clock t).2 n :=by
  obtain ⟨_,_,le⟩:=WalletNaturalOwners.sample small
  let d:=depth (clock t).1 (clock t).2
  have cut : d+2≤475:=by dsimp [d,depth];omega
  refine ⟨2^(475-(d+2))*y,?_⟩
  change t+2^475*y=t+4*2^d*(2^(475-(d+2))*y)
  have e : (2:ℕ)^475=2^2*2^d*2^(475-(d+2)):=by rw [←pow_add,←pow_add];congr 1;omega
  rw [e];ring

theorem individual {t : ℕ} (small : t<4096) (y : ℕ) :
    ¬Mark extra (terminal (point t (clock t).1 (clock t).2 y)) :=by
  obtain ⟨a,b,_⟩:=WalletNaturalOwners.sample small
  exact unmarked a b extra y

theorem all {t : ℕ} (small : t<4096) (y : ℕ) {g : ℕ} (pc : parent g=terminal (t+2^475*y)) : ¬Source g :=by
  obtain ⟨n,e⟩:=fit small y
  obtain ⟨a,b,_⟩:=WalletNaturalOwners.sample small
  exact no_source a b n (e ▸ pc)

theorem zero (y : ℕ) {g : ℕ} (pc : parent g=terminal (2^122*y)) : ¬Source g :=by
  have a : T^[144] (owner 0)=1:=by decide +kernel
  have b : T^[117] (9*owner 0-1)=1:=by decide +kernel
  exact no_source a b y (by simpa [point,depth] using pc)
#print axioms individual
#print axioms all
#print axioms zero
end CollatzConjecture.WalletNaturalOwnerWindows
