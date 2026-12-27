import Collatz.Community.Ledger.WalletOrbitCompression
import Collatz.Community.Ledger.WalletCriticalWordShare
import Collatz.Community.Ledger.WalletCriticalOriginalTickets
namespace CollatzConjecture.WalletAllDonorBound
open WalletCriticalSeeds (raw a S bits)
open WalletLadderWords (up)
open WalletCriticalWordShare (normalized normalized_val)
open WalletOrbitImageCount (endpoints late compress spread)
open WalletPairedWords (val)
open Finset
local notation "T" => shortcutStep
variable (old:ℕ→ℕ) (K:ℕ)
def C (b:Bool):ℕ:=9*K*2^30*(a b+S b)+1
def port (s:Bool) (x:ℕ):ℕ:=if s then up x else x
def Can (b buyer:Bool) (m H t:ℕ):Prop:=∃d ds j,old d<old (raw b t) ∧ j≤H ∧
    T^[m+j] (port ds d)=T^[bits b] (port buyer (raw b t))
variable (physical:∀d,d≤old d) (rates:∀b t,old (raw b t)=K*(2^30*raw b t))
include physical rates
theorem starts {b:Bool} {m t d:ℕ} (short:t<2^m) (price:old d<old (raw b t)) (s:Bool):
    port s d<2^m*C K b:=by
  have upper:raw b t≤(a b+S b)*2^m:=by
    unfold raw
    have aa:=Nat.le_mul_of_pos_right (a b) (Nat.two_pow_pos m)
    have ss:=Nat.mul_le_mul_left (S b) short.le
    rw [Nat.add_mul];omega
  have fee: d<K*(2^30*raw b t):=by rw [←rates];exact (physical d).trans_lt price
  have db:=fee.trans_le (Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ upper))
  have side:port s d≤9*d:=by cases s <;> simp [port,up] <;> omega
  have twice:=Nat.mul_lt_mul_of_pos_left db (by decide:0<9)
  apply side.trans_lt (twice.trans_le _)
  unfold C;rw [Nat.mul_add,Nat.mul_one];nlinarith only [Nat.zero_le (2^m),show 9*(K*(2^30*((a b+S b)*2^m)))=2^m*(9*K*2^30*(a b+S b)) by ring]
noncomputable section
open scoped Classical
theorem stock (b buyer:Bool) (m H:ℕ):
    ((range (2^m)).filter (Can old b buyer m H)).card≤(H+1)*(endpoints (C K b) m).card:=by
  apply le_trans _ (spread (C K b) m H)
  apply card_le_card_of_injOn (val (normalized b buyer))
  · intro t mem
    obtain ⟨rb,d,ds,j,f,bound,hit⟩:=mem_filter.mp mem
    rw [normalized_val]
    apply mem_biUnion.mpr
    refine ⟨j,mem_range.mpr (by omega),mem_image.mpr ⟨T^[m] (port ds d),mem_image.mpr ⟨_,mem_range.mpr (starts old K physical rates (mem_range.mp rb) f ds),rfl⟩,?_⟩⟩
    rw [←Function.iterate_add_apply,Nat.add_comm];exact hit
  · intro i _ j _ eq
    unfold WalletPairedWords.val at eq
    exact Nat.eq_of_mul_eq_mul_left (normalized b buyer).odd.pos (Nat.add_left_cancel eq)
theorem count (b buyer:Bool) (d r H:ℕ) (rb:r<256):
    ((((range (2^(256*d+r))).filter (Can old b buyer (256*d+r) H)).card:ℕ):ℚ)≤
      (H+1)*(C K b)*(1+(5/2:ℚ)^255)*((2:ℚ)^248*(21/25))^d:=by
  have h:((((range (2^(256*d+r))).filter (Can old b buyer (256*d+r) H)).card:ℕ):ℚ)≤((H:ℚ)+1)*(endpoints (C K b) (256*d+r)).card:=by exact_mod_cast stock old K physical rates b buyer (256*d+r) H
  exact h.trans ((mul_le_mul_of_nonneg_left (compress (C K b) d r rb) (by positivity : (0:ℚ)≤H+1)).trans_eq (by ring))
#print axioms starts
#print axioms count
end
end CollatzConjecture.WalletAllDonorBound

namespace CollatzConjecture.WalletAllDonorWindow
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open WalletAllDonorBound (Can C)
open Finset
noncomputable section
open scoped Classical
theorem count (b buyer:Bool) (d r H:ℕ) (rb:r<256):
    ((((range (2^(256*d+r))).filter (Can old b buyer (256*d+r) H)).card:ℕ):ℚ)≤
      (H+1)*(C K b)*(1+(5/2:ℚ)^255)*((2:ℚ)^248*(21/25))^d:=
  WalletAllDonorBound.count old K WalletCurrentGateBlocks.floor WalletCriticalOriginalTickets.rates b buyer d r H rb
#print axioms count
end
end CollatzConjecture.WalletAllDonorWindow
