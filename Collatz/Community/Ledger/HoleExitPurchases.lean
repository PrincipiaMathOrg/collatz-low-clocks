import Mathlib
import Collatz.Community.Ledger.BankOriginalPurchases

/-!
# Original-tariff purchases through three non-bank paired exits

`BankOriginalPurchases` buys the five BankRay buyer families through paired exits of
length 23 with `n ∈ {14, 15}` odd steps. Here the exit length `he` is a parameter:
the lower exit word has length `he`, `n` odds and offset `x`; the upper word has
offset `2^(he+1) + 3x + 3^(n-1)` and `n-1` odds. The warm-ups, the `k` common odd
steps, the final self block (offsets 1930 / 1229, 14 letters, 5 odds) and the donor
class `D ≡ C mod M` are the bank's.

For the three exits `(24,11,651869)`, `(23,13,5589701)`, `(23,9,124933)` (note
n-9920e2b02b: they reach the BankDigitObstruction holes Ψ = 4, 10, 13) and every
`k = kmin + t`, `t < 3`, we prove the exact `BankOriginalPurchases.purchase`
conclusion: a single residue class mod a power of 3 whose every buyer `B` is reached
from a cheaper donor `D` on both arms in `J = h + k + he + 14` steps, so every
`Row314CommonRank` location with parent `B` is `Paid old`.
-/

namespace CollatzConjecture.HoleExitPurchases
open BankExitWords BankWordTransport WalletFivePolePurchases BankOriginalPurchases
open Row314PrepaidFrontier (old)
set_option maxHeartbeats 16000000
set_option maxRecDepth 80000

/-- A paired exit: lower word length `he`, `n` odd letters, lower offset `x`. -/
structure Exit where
  he : ℕ
  n : ℕ
  x : ℕ

/-- The three hole exits of n-9920e2b02b: Ψ = 4, 10, 13 respectively. -/
def holeExits : Fin 3 → Exit := ![⟨24,11,651869⟩, ⟨23,13,5589701⟩, ⟨23,9,124933⟩]

/-- The least `k` with `2^J ≤ 3^(w+k+n+5)`, by exit and family (source order). -/
def kmin : Fin 3 → Fin 5 → ℕ :=
  ![![42,47,44,49,45], ![35,39,37,42,38], ![46,50,48,53,49]]

def clockE (f : Family) (e : Exit) (k : ℕ) := f.h+k+e.he+14
def numE (f : Family) (e : Exit) (k : ℕ) : ℕ := 2^clockE f e k

def offsetE (he w a k n x y : ℕ) : ℕ :=
  2^14*(2^he*(2^k*a+3^w*(3^k-2^k))+3^(w+k)*x)+3^(w+k+n)*y
def loE (f : Family) (e : Exit) (k : ℕ) := offsetE e.he f.w f.a k e.n e.x 1930
def hiE (f : Family) (e : Exit) (k : ℕ) :=
  offsetE e.he (f.w+1) f.c k (e.n-1) (2^(e.he+1)+3*e.x+3^(e.n-1)) 1229

def UE (f : Family) (e : Exit) (k : ℕ) := numE f e k*f.b / G f
def RE (f : Family) (e : Exit) (k : ℕ) := numE f e k*f.b % G f
def PE (f : Family) (e : Exit) (k : ℕ) := numE f e k*f.s / G f
def VE (f : Family) (e : Exit) (k : ℕ) := (loE f e k + den f k e.n*C)/G f

structure CertE (f : Family) (e : Exit) (k : ℕ) : Prop where
  warm : peel f.h f.w f.a = true
  warmUpper : peel f.h (f.w+1) f.c = true
  run : peel k k (3^k-2^k) = true
  low : peel e.he e.n e.x = true
  high : peel e.he (e.n-1) (2^(e.he+1)+3*e.x+3^(e.n-1)) = true
  upperOdds : f.w+1+k+(e.n-1)+5=f.w+k+e.n+5
  relation : hiE f e k + numE f e k = 9*loE f e k + den f k e.n
  price : numE f e k ≤ den f k e.n
  start : loE f e k ≤ numE f e k*f.b
  nonzero : 0 < loE f e k
  modulus : den f k e.n*M = G f*period f k e.n
  step : numE f e k*f.s = G f*PE f e k
  off : loE f e k + den f k e.n*C = RE f e k + G f*VE f e k
  unit : Nat.Coprime (PE f e k) (period f k e.n)

def testCertE (f : Family) (e : Exit) (k : ℕ) : Bool :=
  decide (peel f.h f.w f.a = true ∧ peel f.h (f.w+1) f.c = true ∧
    peel k k (3^k-2^k) = true ∧ peel e.he e.n e.x = true ∧
    peel e.he (e.n-1) (2^(e.he+1)+3*e.x+3^(e.n-1)) = true ∧
    f.w+1+k+(e.n-1)+5=f.w+k+e.n+5 ∧
    hiE f e k + numE f e k = 9*loE f e k + den f k e.n ∧ numE f e k ≤ den f k e.n ∧
    loE f e k ≤ numE f e k*f.b ∧ 0 < loE f e k ∧
    den f k e.n*M = G f*period f k e.n ∧ numE f e k*f.s = G f*PE f e k ∧
    loE f e k + den f k e.n*C = RE f e k + G f*VE f e k ∧
    Nat.Coprime (PE f e k) (period f k e.n))

theorem check0 : ∀ i : Fin 5, ∀ t : Fin 3,
    testCertE (families i) (holeExits 0) (kmin 0 i + t.val) = true := by
  decide +kernel

theorem check1 : ∀ i : Fin 5, ∀ t : Fin 3,
    testCertE (families i) (holeExits 1) (kmin 1 i + t.val) = true := by
  decide +kernel

theorem check2 : ∀ i : Fin 5, ∀ t : Fin 3,
    testCertE (families i) (holeExits 2) (kmin 2 i + t.val) = true := by
  decide +kernel

theorem allCerts (i : Fin 5) (j : Fin 3) (t : Fin 3) :
    CertE (families i) (holeExits j) (kmin j i + t.val) := by
  have ok : testCertE (families i) (holeExits j) (kmin j i + t.val) = true := by
    fin_cases j
    · exact check0 i t
    · exact check1 i t
    · exact check2 i t
  unfold testCertE at ok
  obtain ⟨a,b,c,d,e,f,g,h,l,m,o,p,q,r⟩ := of_decide_eq_true ok
  exact ⟨a,b,c,d,e,f,g,h,l,m,o,p,q,r⟩

/-- The CRT condition for exit `e` at shell `k`. -/
def CRTE (f : Family) (e : Exit) (k z : ℕ) : Prop :=
  numE f e k * buyer f z ≡ loE f e k + den f k e.n*C [MOD den f k e.n*M]

theorem residueE {f : Family} {e : Exit} {k : ℕ} (h : CertE f e k) :
    ∃ r : ℕ, r < period f k e.n ∧ ∀ z, CRTE f e k z ↔ z % period f k e.n = r := by
  obtain ⟨r,hr,sol⟩ := BankLinearCRT.scaled (show 0<G f by unfold G; positivity)
    (show 0<period f k e.n by unfold period; positivity) h.unit (UE f e k)
    (VE f e k) (RE f e k)
  refine ⟨r,hr,fun z => ?_⟩
  have E : numE f e k * buyer f z = RE f e k + G f * (UE f e k + PE f e k*z) := by
    have H : RE f e k + G f * UE f e k = numE f e k*f.b := Nat.mod_add_div _ _
    unfold buyer
    rw [mul_add,mul_add (G f),← add_assoc,H,← mul_assoc (G f) (PE f e k) z,← h.step,
      mul_assoc (numE f e k) f.s z]
  unfold CRTE
  rw [E,h.off,h.modulus]
  exact sol z

theorem transportE {i : Fin 5} {e : Exit} {k z : ℕ}
    (h : CertE (families i) e k) (ok : CRTE (families i) e k z) :
    ∃ u : ℕ, let D := C+M*u
             let B := buyer (families i) z
             let J := clockE (families i) e k
             old D < old B ∧ shortcutStep^[J] D = B ∧
             shortcutStep^[J] (9*D-1) = 9*B-1 ∧
             ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  let f := families i
  let B := buyer f z
  change CertE f e k at h
  have small : loE f e k ≤ numE f e k*B :=
    h.start.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hq : 0 < den f k e.n := by unfold den; positivity
  obtain ⟨u,eq⟩ := BankLinearCRT.extract hq (show C<M by decide) small ok
  let D := C+M*u
  change numE f e k*B = den f k e.n*D + loE f e k at eq
  have db : D < B := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (den f k e.n))
    have := h.nonzero
    exact (show den f k e.n*D < numE f e k*B by omega).trans_le
      (Nat.mul_le_mul_right B h.price)
  have pd : 0<D := by unfold D C; omega
  have cheap : old D < old B := by
    have oldD : old D = Row314CostedPointed.K*D :=
      native (by unfold D C M; omega) (WalletActualPolePrices.unit_237093 u)
    have oldB : old B = Row314CostedPointed.K*B := buyer_native i z
    rw [oldD,oldB]
    exact Nat.mul_lt_mul_of_pos_left db (Nat.succ_pos _)
  have mid := sound h.run
  have l : Sound (clockE f e k) (f.w+k+e.n+5) (loE f e k) :=
    join (join (join (sound h.warm) mid) (sound h.low))
      (sound (show peel 14 5 1930 = true by decide))
  have r : Sound (clockE f e k) (f.w+k+e.n+5) (hiE f e k) := by
    have R := join (join (join (sound h.warmUpper) mid) (sound h.high))
      (sound (show peel 14 5 1229 = true by decide))
    unfold Sound at R
    rw [h.upperOdds] at R
    exact R
  have left : shortcutStep^[clockE f e k] D = B := l B D eq
  have right : shortcutStep^[clockE f e k] (9*D-1) = 9*B-1 := by
    apply r
    change numE f e k*(9*B-1) = den f k e.n*(9*D-1)+hiE f e k
    have A := h.relation
    have eB : 9*B-1+1=9*B := by omega
    have eD : 9*D-1+1=9*D := by omega
    have e1 := congrArg (fun x => numE f e k*x) eB
    have e2 := congrArg (fun x => den f k e.n*x) eD
    nlinarith only [e1,e2,A,eq]
  exact ⟨u,cheap,left,right,fun _ loc => paid pd (by unfold D C M; omega) cheap left right loc⟩

/-- **Hole-exit purchases.** For each family `i`, each of the three hole holeExits `j`
and each shell `k = kmin j i + t` (`t < 3`): the exit's CRT condition is a single
residue class mod `period`, and every buyer in it is bought at the original tariff
by a donor `D ≡ C mod M` on both arms, so all its Row314 locations are `Paid old`. -/
theorem purchase (i : Fin 5) (j : Fin 3) (t : Fin 3) :
    let f := families i
    let e := holeExits j
    let k := kmin j i + t.val
    ∃ r : ℕ, r < period f k e.n ∧ (∀ z, CRTE f e k z ↔ z % period f k e.n = r) ∧
      ∀ z, z % period f k e.n = r →
        ∃ u : ℕ, let D := C+M*u
                 let B := buyer f z
                 let J := clockE f e k
                 old D < old B ∧ shortcutStep^[J] D = B ∧
                 shortcutStep^[J] (9*D-1) = 9*B-1 ∧
                 ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  have cert := allCerts i j t
  obtain ⟨r,hr,H⟩ := residueE cert
  exact ⟨r,hr,H,fun z hz => transportE cert ((H z).mpr hz)⟩

#print axioms purchase
end CollatzConjecture.HoleExitPurchases
