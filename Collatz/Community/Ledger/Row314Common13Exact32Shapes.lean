import Collatz.Community.Ledger.Row314DirectAffineCoupons
import Collatz.Community.Ledger.Row314Common13OddTraces
import Collatz.Community.Ledger.Row314Common13TicketData

namespace CollatzConjecture.Row314Common13Exact32Shapes
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13NativePorts (exact32)
open Row314Common13TicketData (Entry)
open Row314DirectAffineCoupons (Form val stock)
abbrev a : ℕ := 104845689586796338
abbrev b : ℕ := 1038800993736720384
noncomputable abbrev physical (t : ℕ) := Row314Common13OddTraces.physical a b 44 true t
abbrev Registered (chart : Form) (fee : ℕ) := ∀ k, stock (val chart k)=fee*val chart k
abbrev Span (i r m : ℕ) : Prop :=
  ∀ k : ℕ, physical (r+m*k)=i → Witness (exact32 (r+m*k))

def ticket (r m fee : ℕ) (chart : Form) (u v hd shape bits : ℕ) (cross : Bool) : Entry :=
  ⟨r,m,0,1,bits,val chart u,chart.2*v,fee,cross,44,hd,shape,0⟩

theorem from_chart {r m fee : ℕ} {chart : Form} {hd shape bits : ℕ} {cross : Bool}
    (price : Registered chart fee) (u v : ℕ)
    (checked : let e := ticket r m fee chart u v hd shape bits cross
               e.valid a b && Row314Common13OddTraces.checked a b 44 true e)
    (i : ℕ) (admitted : bits.testBit i=true) : Span i r m := by
  let e := ticket r m fee chart u v hd shape bits cross
  have good := Bool.and_eq_true_iff.mp (show e.valid a b && Row314Common13OddTraces.checked a b 44 true e from checked)
  have hi : e.first=r := (Nat.zero_add (1*r)).trans (Nat.one_mul r)
  have hm : e.stride=m := Nat.one_mul m
  have registration (k : ℕ) : stock (e.toTicket.donor k) ≤ e.fee*e.toTicket.donor k := by
    have h : e.toTicket.donor k = val chart (u+v*k) := by
      change val chart u+(chart.2*v)*k=val chart (u+v*k)
      unfold val
      ring
    rw [h]
    exact (price _).le
  intro k sign
  have chosen : e.signs.testBit (physical (e.first+e.stride*k))=true := by
    rw [hi,hm,sign]
    exact admitted
  have positive : 0<e.donorBase := (Entry.facts good.1).2.2.1
  have paths := Row314Common13OddTraces.contacts e (by decide : 0<a) positive good.2 k chosen
  have funded := Row314Common13PricedTable.funded (e.wallet_of_registered good.1 registration) k paths
  change Witness (exact32 (e.first+e.stride*k)) at funded
  simpa only [hi,hm] using funded

theorem trits {i r m : ℕ} (h0 : Span i r (3*m)) (h1 : Span i (r+m) (3*m))
    (h2 : Span i (r+2*m) (3*m)) : Span i r m := by
  intro k
  have repr (j : ℕ) (h : k % 3 = j) : r+m*k=(r+m*j)+3*m*(k/3) := by
    calc
      r+m*k=r+m*(k%3+3*(k/3)) := congrArg (fun x => r+m*x) (Nat.mod_add_div k 3).symm
      _ = (r+m*j)+3*m*(k/3) := by rw [h];ring
  have cases : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases cases with h | h | h
  · simpa only [repr 0 h,Nat.mul_zero,Nat.add_zero] using h0 (k/3)
  · simpa only [repr 1 h,Nat.mul_one] using h1 (k/3)
  · rw [repr 2 h,Nat.mul_comm m 2];exact h2 (k/3)

theorem both {r m : ℕ} (lo : Span 0 r m) (hi : Span 1 r m) (k : ℕ) :
    Witness (exact32 (r+m*k)) := by
  have lim : physical (r+m*k)<2 := (Row314Common13UpperPorts.sign _).isLt
  by_cases h : physical (r+m*k)=0
  · exact lo k h
  · exact hi k (by omega)

#print axioms from_chart
#print axioms both
end CollatzConjecture.Row314Common13Exact32Shapes
