import Collatz.Community.Ledger.WalletTernaryLadder
import Collatz.Community.Ledger.WalletCurrentGateBlocks
namespace CollatzConjecture.WalletOriginalLadder
open WalletLadderWords (C x up)
open WalletLadderDensity (wins)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Paid parent)
open Row314ResidualBuyerRank (Source)
open WalletCappedBlocks (Ticket)
noncomputable section
open scoped Classical
set_option exponentiation.threshold 2048
def index (G t i:ℕ):ℕ:=5049+2^15*3^(217+G)*t+i
theorem price {a G t:ℕ} (level:a≤G) (pos:0<t) (i:ℕ):
    3^(G-a)*old (C (3^a*t))<old (x G t i):=by
  have cap:Row314CostedPointed.K≤2^329:=by decide +kernel
  exact WalletLadderTariffs.actual (fun n=>(WalletCurrentGateBlocks.ceiling n).trans (Nat.mul_le_mul_right _ cap)) WalletCurrentGateBlocks.floor level pos i
theorem ticket {G N d r:ℕ} (success:r∈wins G N d) (l:ℕ) (pos:0<r+2^d*l) {i a:ℕ} (w:i<N) (level:a≤G):
    let t:=r+2^d*l
    Ticket old (G-a) (index G t i) (3^a*t) (20+d) (20+d):=by
  let t:=r+2^d*l
  have joined:=((Finset.mem_filter.mp success).2 l)
  have b:=joined.1 i w
  have donor:=joined.2 a level
  change 2^(G-a)*old (C (3^a*t))<old (x G t i) ∧ _ ∧ _
  refine ⟨?_,b.1.trans donor.1.symm,b.2.trans donor.2.symm⟩
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide:2≤3) (G-a))).trans_lt (price level pos i)
theorem original {G N d r:ℕ} (success:r∈wins G N d) (l:ℕ) (pos:0<r+2^d*l) {i:ℕ} (w:i<N):
    let t:=r+2^d*l
    (∀a≤G,3^(G-a)*old (C (3^a*t))<old (parent (index G t i)) ∧
      Ticket old (G-a) (index G t i) (3^a*t) (20+d) (20+d)) ∧
    Paid old (index G t i) ∧ ¬Source (index G t i):=by
  have first:=ticket success l pos w (Nat.zero_le G)
  exact ⟨fun a ha=>⟨price ha pos i,ticket success l pos w ha⟩,WalletCappedBlocks.buy first,WalletCurrentGateBlocks.no_source first⟩
theorem square : ∃ A:ℕ,∀ G N:ℕ,
    let d:=(2*A*(2*N+2*G+2)+1)^2
    2^d≤2*(wins G N d).card ∧
    ∀ r∈wins G N d,∀ l:ℕ,0<r+2^d*l→∀i<N,
      let t:=r+2^d*l
      (∀ a≤G,Ticket old (G-a) (index G t i) (3^a*t) (20+d) (20+d)) ∧ ¬Source (index G t i):=by
  obtain ⟨A,h⟩:=WalletLadderDensity.median_upper
  refine ⟨A,fun G N=>⟨h G N,?_⟩⟩
  intro r hit l pos i w
  have o:=original hit l pos w
  exact ⟨fun a ha=>(o.1 a ha).2,o.2.2⟩
#print axioms original
#print axioms square
end
end CollatzConjecture.WalletOriginalLadder
