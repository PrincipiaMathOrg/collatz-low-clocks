import Collatz.Community.Ledger.Row314Common13NativePorts
import Collatz.Community.Ledger.Row314DirectAffineCoupons
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Common13Exact33Direct
open Row314DirectAffineCoupons
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13NativePorts (exact33)
abbrev pair : Form := (1663047180191876914,2077601987473440768)
abbrev Span (r m : ℕ) : Prop := ∀ k : ℕ, Witness (exact33 (r+m*k))
abbrev Registered (d : Form) (fee : ℕ) := ∀ k, stock (val d k)=fee*val d k

theorem from_chart {r m hs hd fee : ℕ} {chart : Form} {cross : Bool}
    (price : Registered chart fee) (i j : ℕ)
    (checked : valid (cut pair r m) (cut chart i j) hs hd fee cross=true) : Span r m := by
  intro k
  change Bought (val pair (r+m*k))
  rw [←val_cut]
  apply grant _ checked
  intro n
  rw [val_cut]
  exact (price _).le

theorem trits {r m : ℕ} (h0 : Span r (3*m)) (h1 : Span (r+m) (3*m))
    (h2 : Span (r+2*m) (3*m)) : Span r m := by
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
end CollatzConjecture.Row314Common13Exact33Direct

namespace CollatzConjecture.Row314Common13Exact33Direct.Part30
open CollatzConjecture.Row314Common13Exact33Direct Row314DirectAffineCoupons
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

private theorem price4 : Registered (372019762,1207959552) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j

private theorem p30_729 : Span 30 729 := from_chart (hs:=44) (hd:=106) (cross:=false) price4 51077472025749886676719 1208925819614629174706176 (by decide +kernel)

theorem original : Span 30 729 := p30_729
#print axioms original
end CollatzConjecture.Row314Common13Exact33Direct.Part30

namespace CollatzConjecture.Row314Common13Exact33Direct.Part516
open CollatzConjecture.Row314Common13Exact33Direct Row314DirectAffineCoupons
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

private theorem price5 : Registered (37674436402,38654705664) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j

private theorem p516_729 : Span 516 729 := from_chart (hs:=44) (hd:=111) (cross:=false) price5 857028018435502669814169 1208925819614629174706176 (by decide +kernel)

theorem original : Span 516 729 := p516_729
#print axioms original
end CollatzConjecture.Row314Common13Exact33Direct.Part516
