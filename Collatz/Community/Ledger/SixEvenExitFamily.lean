import Mathlib
import Collatz.Community.Ledger.HoleExitPurchases
import Collatz.Community.Ledger.BankRayCoordinate

/-!
# A six-even exit family for the five BankRay wallets

The bank's paired exits (`BankOriginalPurchases`) have 8 or 9 evens. The family here has
6: the lower inverse word `EEEEOEOO·O^j·EO` (length `10+j`, `4+j` odd letters, offset
`x_j = 135·3^j - 2^(j+4)`) and the upper word `OOOEEE·O^j·EEEE` (offset
`432·3^j + 2000·2^j`, `3+j` odd letters), for every `j`.

* `low`, `high`: the two inverse words are `Sound` for every `j`.
* `residue6`: for any exit, the exit CRT is one residue class mod `period`. It is proved
  symbolically through the coordinate `Y' z = X' + 2^(h+14) z`.
* `relation6`: the two-arm identity `hiE + numE = 9 loE + den` holds for every exit with
  `n ≥ 1`, from `c + 2^h + 6·3^w = 9a` and `1229 + 2^14 = 9·1930 + 3^5`.
* `purchase6_of`: for every family `i`, every `j` and every shell `k`, under the explicit
  budget `numE ≤ den` and positivity `loE ≤ numE·b`, the exact
  `BankOriginalPurchases.purchase` conclusion.
* `purchase6`: unconditional for `k = kmin6 i + t` (`t < 3`) and `j ≤ 40`. The locked depth
  is `e = 65, 68, 68, 70, 66` at `t = 0` (`j ≤ 37, 41, 38, 45, 39` resp.); the bank's
  is 69..73. Note n-8fca09c299.
-/

namespace CollatzConjecture.SixEvenExitFamily
open BankExitWords BankWordTransport WalletFivePolePurchases BankOriginalPurchases
open HoleExitPurchases
open Row314PrepaidFrontier (old)
set_option maxHeartbeats 8000000
set_option maxRecDepth 80000

/-! ### The two inverse words -/

theorem lowPrefix (j : ℕ) : Sound (8+j) (3+j) (27*3^j - 4*2^j) := by
  induction j with
  | zero => exact sound (by decide)
  | succ j ih =>
    have e := join ih oddStep
    have le : 2^j ≤ 3^j := Nat.pow_le_pow_left (by decide) j
    have E : 2^1*(27*3^j - 4*2^j) + 3^(3+j)*1 = 27*3^(j+1) - 4*2^(j+1) := by
      rw [pow_one, mul_one, pow_succ 3 j, pow_succ 2 j, pow_add 3 3 j,
        show (3:ℕ)^3 = 27 by norm_num]
      generalize 3^j = X at le ⊢
      generalize 2^j = Y at le ⊢
      omega
    rw [E, show 8+j+1 = 8+(j+1) by omega, show 3+j+1 = 3+(j+1) by omega] at e
    exact e

/-- The lower inverse word `EEEEOEOO·O^j·EO` is sound for every `j`. -/
theorem low (j : ℕ) : Sound (10+j) (4+j) (135*3^j - 2^(j+4)) := by
  have e := join (lowPrefix j) (sound (show peel 2 1 1 = true by decide))
  have le : 2^j ≤ 3^j := Nat.pow_le_pow_left (by decide) j
  have E : 2^2*(27*3^j - 4*2^j) + 3^(3+j)*1 = 135*3^j - 2^(j+4) := by
    rw [mul_one, pow_add 3 3 j, pow_add 2 j 4, show (3:ℕ)^3 = 27 by norm_num,
      show (2:ℕ)^2 = 4 by norm_num, show (2:ℕ)^4 = 16 by norm_num]
    generalize 3^j = X at le ⊢
    generalize 2^j = Y at le ⊢
    omega
  rw [E, show 8+j+2 = 10+j by omega, show 3+j+1 = 4+j by omega] at e
  exact e

theorem highPrefix (j : ℕ) : Sound (6+j) (3+j) (27*3^j + 125*2^j) := by
  induction j with
  | zero => exact sound (by decide)
  | succ j ih =>
    have e := join ih oddStep
    have E : 2^1*(27*3^j + 125*2^j) + 3^(3+j)*1 = 27*3^(j+1) + 125*2^(j+1) := by
      rw [pow_succ 3 j, pow_succ 2 j, pow_add 3 3 j]
      ring
    rw [E, show 6+j+1 = 6+(j+1) by omega, show 3+j+1 = 3+(j+1) by omega] at e
    exact e

/-- The upper inverse word `OOOEEE·O^j·EEEE` is sound for every `j`. -/
theorem high (j : ℕ) : Sound (10+j) (3+j) (432*3^j + 2000*2^j) := by
  have e := join (highPrefix j) (sound (show peel 4 0 0 = true by decide))
  have E : 2^4*(27*3^j + 125*2^j) + 3^(3+j)*0 = 432*3^j + 2000*2^j := by ring
  rw [E, show 6+j+4 = 10+j by omega, show 3+j+0 = 3+j by omega] at e
  exact e

theorem upper_eq (j : ℕ) :
    2^(10+j+1) + 3*(135*3^j - 2^(j+4)) + 3^(4+j-1) = 432*3^j + 2000*2^j := by
  have le : 2^j ≤ 3^j := Nat.pow_le_pow_left (by decide) j
  rw [show 4+j-1 = 3+j by omega, pow_add 3 3 j, pow_add 2 j 4,
    show 10+j+1 = 11+j by omega, pow_add 2 11 j, show (3:ℕ)^3 = 27 by norm_num,
    show (2:ℕ)^4 = 16 by norm_num, show (2:ℕ)^11 = 2048 by norm_num]
  generalize 3^j = X at le ⊢
  generalize 2^j = Y at le ⊢
  omega

/-- The common odd ray: `k` odd letters. -/
theorem run (k : ℕ) : Sound k k (3^k - 2^k) := by
  induction k with
  | zero => exact sound (by decide)
  | succ k ih =>
    have e := join ih oddStep
    have le : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
    have E : 2^1*(3^k - 2^k) + 3^k*1 = 3^(k+1) - 2^(k+1) := by
      rw [pow_one, mul_one, pow_succ 3 k, pow_succ 2 k]
      generalize 3^k = X at le ⊢
      generalize 2^k = Y at le ⊢
      omega
    rw [E] at e
    exact e

/-! ### Family data -/

def common' (f : Family) := 2^14*(f.a-3^f.w)
def X' (f : Family) := (2^(f.h+14)*f.b - common' f)/G f
def Y' (f : Family) (z : ℕ) := X' f + 2^(f.h+14)*z
def value' (e : Exit) := 8*(2^e.he+e.x)+3^e.n*936511649

theorem data' : ∀ i : Fin 5, let f := families i
    peel f.h f.w f.a = true ∧ peel f.h (f.w+1) f.c = true ∧
    f.c + 2^f.h + 6*3^f.w = 9*f.a ∧ 3^f.w ≤ f.a ∧ f.v ≤ f.w ∧ f.s = G f ∧
    2^(f.h+14)*f.b = common' f + G f*X' f := by decide +kernel

theorem lowerG (f : Family) (e : Exit) (k : ℕ) (h : 3^f.w ≤ f.a) :
    loE f e k = 2^(k+e.he)*common' f + 3^(f.w+k)*(2^14*(2^e.he+e.x)+3^e.n*1930) := by
  have E : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  unfold loE offsetE common'
  rw [pow_add 3 (f.w+k) e.n,pow_add 3 f.w k]
  have ea : f.a = f.a-3^f.w+3^f.w := (Nat.sub_add_cancel h).symm
  have u : 3^k-2^k+2^k=3^k := Nat.sub_add_cancel E
  conv_lhs => rw [ea]
  linear_combination (2^14*2^e.he*3^f.w)*u

private theorem scale {c x y m p : ℕ} (hp : 0 < p) :
    c+p*x ≡ c+p*y [MOD p*m] ↔ x ≡ y [MOD m] := by
  have e : c+p*x ≡ c+p*y [MOD p*m] ↔ p*x ≡ p*y [MOD p*m] := by
    rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add,add_right_inj]
  rw [e]
  unfold Nat.ModEq
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left hp,congrArg (p * ·)⟩

/-- Any exit's CRT in the coordinate `Y'`. -/
theorem coordinate6 (i : Fin 5) (e : Exit) (k z : ℕ) :
    CRTE (families i) e k z ↔
      2^(k+e.he)*Y' (families i) z ≡
        BankRayCoordinate.g (families i) k*(2*value' e) [MOD period (families i) k e.n] := by
  obtain ⟨-,-,-,ha,hv,hs,hb⟩ := data' i
  have rel : G (families i)*BankRayCoordinate.g (families i) k = 1024*3^((families i).w+k) := by
    unfold G BankRayCoordinate.g
    rw [mul_assoc,← pow_add,
      show (families i).v+((families i).w-(families i).v+k)=(families i).w+k by omega]
  have left : numE (families i) e k*buyer (families i) z =
      2^(k+e.he)*common' (families i) + G (families i)*(2^(k+e.he)*Y' (families i) z) := by
    unfold buyer Y' numE clockE
    rw [hs]
    linear_combination (2^(k+e.he))*hb
  have right : loE (families i) e k + den (families i) k e.n*C =
      2^(k+e.he)*common' (families i) +
        G (families i)*(BankRayCoordinate.g (families i) k*(2*value' e)) := by
    rw [lowerG _ e k ha,BankRayCoordinate.D,← mul_assoc (G _),rel,pow_add 3 e.n 5]
    unfold C value'
    ring
  have modulus : den (families i) k e.n*M = G (families i)*period (families i) k e.n := by
    rw [BankRayCoordinate.D,BankRayCoordinate.T,← mul_assoc (G _),rel,pow_add 3 e.n 5,
      pow_add 3 e.n 20]
    unfold M
    ring
  unfold CRTE
  rw [left,right,modulus]
  exact scale (show 0<G (families i) by unfold G; positivity)

/-- Every exit's CRT is a single residue class mod `period`. -/
theorem residue6 (i : Fin 5) (e : Exit) (k : ℕ) :
    ∃ r : ℕ, r < period (families i) k e.n ∧
      ∀ z, CRTE (families i) e k z ↔ z % period (families i) k e.n = r := by
  have co : Nat.Coprime (2^(k+e.he)*2^((families i).h+14)) (period (families i) k e.n) := by
    rw [← pow_add]
    exact (show Nat.Coprime 2 3 by decide).pow _ _
  obtain ⟨r,lt,eq⟩ := BankLinearCRT.linear
    (show 0<period (families i) k e.n by unfold period; positivity)
    co (2^(k+e.he)*X' (families i)) (BankRayCoordinate.g (families i) k*(2*value' e))
  refine ⟨r,lt,fun z => ?_⟩
  have E : 2^(k+e.he)*Y' (families i) z =
      2^(k+e.he)*X' (families i) + 2^(k+e.he)*2^((families i).h+14)*z := by
    unfold Y'
    ring
  rw [coordinate6, E]
  exact eq z

/-- The two-arm identity for any exit with at least one odd letter. -/
theorem relation6 (f : Family) (e : Exit) (k : ℕ) (hn : 1 ≤ e.n)
    (hfam : f.c + 2^f.h + 6*3^f.w = 9*f.a) :
    hiE f e k + numE f e k = 9*loE f e k + den f k e.n := by
  obtain ⟨m,hm⟩ : ∃ m, e.n = m+1 := ⟨e.n-1,by omega⟩
  have E : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  unfold hiE loE offsetE numE clockE den
  rw [hm, Nat.add_sub_cancel]
  have hz : (f.c:ℤ) + 2^f.h + 6*3^f.w = 9*f.a := by exact_mod_cast hfam
  zify [E]
  linear_combination (2^14*2^e.he*2^k : ℤ)*hz

/-! ### Transport -/

theorem transport6 {i : Fin 5} {e : Exit} {k z : ℕ}
    (lowS : Sound e.he e.n e.x)
    (highS : Sound e.he (e.n-1) (2^(e.he+1)+3*e.x+3^(e.n-1)))
    (hn : 1 ≤ e.n)
    (price : numE (families i) e k ≤ den (families i) k e.n)
    (start : loE (families i) e k ≤ numE (families i) e k*(families i).b)
    (ok : CRTE (families i) e k z) :
    ∃ u : ℕ, let D := C+M*u
             let B := buyer (families i) z
             let J := clockE (families i) e k
             old D < old B ∧ shortcutStep^[J] D = B ∧
             shortcutStep^[J] (9*D-1) = 9*B-1 ∧
             ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  obtain ⟨warm,warmUpper,hfam,-,-,-,-⟩ := data' i
  let f := families i
  let B := buyer f z
  have small : loE f e k ≤ numE f e k*B :=
    start.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hq : 0 < den f k e.n := by unfold den; positivity
  have nonzero : 0 < loE f e k := by
    unfold loE offsetE
    positivity
  obtain ⟨u,eq⟩ := BankLinearCRT.extract hq (show C<M by decide) small ok
  let D := C+M*u
  change numE f e k*B = den f k e.n*D + loE f e k at eq
  have db : D < B := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (den f k e.n))
    exact (show den f k e.n*D < numE f e k*B by omega).trans_le
      (Nat.mul_le_mul_right B price)
  have pd : 0<D := by unfold D C; omega
  have cheap : old D < old B := by
    have oldD : old D = Row314CostedPointed.K*D :=
      native (by unfold D C M; omega) (WalletActualPolePrices.unit_237093 u)
    have oldB : old B = Row314CostedPointed.K*B := buyer_native i z
    rw [oldD,oldB]
    exact Nat.mul_lt_mul_of_pos_left db (Nat.succ_pos _)
  have l : Sound (clockE f e k) (f.w+k+e.n+5) (loE f e k) :=
    join (join (join (sound warm) (run k)) lowS)
      (sound (show peel 14 5 1930 = true by decide))
  have r : Sound (clockE f e k) (f.w+k+e.n+5) (hiE f e k) := by
    have R := join (join (join (sound warmUpper) (run k)) highS)
      (sound (show peel 14 5 1229 = true by decide))
    unfold Sound at R
    rw [show f.w+1+k+(e.n-1)+5 = f.w+k+e.n+5 by omega] at R
    exact R
  have left : shortcutStep^[clockE f e k] D = B := l B D eq
  have right : shortcutStep^[clockE f e k] (9*D-1) = 9*B-1 := by
    apply r
    change numE f e k*(9*B-1) = den f k e.n*(9*D-1)+hiE f e k
    have A := relation6 f e k hn hfam
    have eB : 9*B-1+1=9*B := by omega
    have eD : 9*D-1+1=9*D := by omega
    have e1 := congrArg (fun x => numE f e k*x) eB
    have e2 := congrArg (fun x => den f k e.n*x) eD
    nlinarith only [e1,e2,A,eq]
  exact ⟨u,cheap,left,right,fun _ loc => paid pd (by unfold D C M; omega) cheap left right loc⟩

/-! ### The family -/

/-- The six-even exit with parameter `j`. -/
def sixExit (j : ℕ) : Exit := ⟨10+j, 4+j, 135*3^j - 2^(j+4)⟩

/-- **Six-even purchases, every `j` and every shell `k`** under the explicit original
budget `numE ≤ den` and positivity `loE ≤ numE·b`. -/
theorem purchase6_of (i : Fin 5) (j k : ℕ)
    (price : numE (families i) (sixExit j) k ≤ den (families i) k (4+j))
    (start : loE (families i) (sixExit j) k ≤ numE (families i) (sixExit j) k*(families i).b) :
    let f := families i
    let e := sixExit j
    ∃ r : ℕ, r < period f k e.n ∧ (∀ z, CRTE f e k z ↔ z % period f k e.n = r) ∧
      ∀ z, z % period f k e.n = r →
        ∃ u : ℕ, let D := C+M*u
                 let B := buyer f z
                 let J := clockE f e k
                 old D < old B ∧ shortcutStep^[J] D = B ∧
                 shortcutStep^[J] (9*D-1) = 9*B-1 ∧
                 ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  obtain ⟨r,hr,H⟩ := residue6 i (sixExit j) k
  have highS : Sound (sixExit j).he ((sixExit j).n-1)
      (2^((sixExit j).he+1)+3*(sixExit j).x+3^((sixExit j).n-1)) := by
    have h := high j
    rw [← upper_eq j, show 3+j = 4+j-1 by omega] at h
    exact h
  exact ⟨r,hr,H,fun z hz => transport6 (low j) highS (by show 1 ≤ 4+j; omega) price start
    ((H z).mpr hz)⟩

/-- Least shells of the six-even family (source order), independent of `j`. -/
def kmin6 : Fin 5 → ℕ := ![37,42,39,44,40]

theorem bounded : ∀ i : Fin 5, ∀ t : Fin 3, ∀ j : Fin 41,
    numE (families i) (sixExit j) (kmin6 i + t) ≤ den (families i) (kmin6 i + t) (4+j) ∧
    loE (families i) (sixExit j) (kmin6 i + t) ≤
      numE (families i) (sixExit j) (kmin6 i + t)*(families i).b := by
  decide +kernel

/-- **Six-even purchases, unconditional** for `j ≤ 40` and `k = kmin6 i + t`, `t < 3`. -/
theorem purchase6 (i : Fin 5) (t : Fin 3) (j : ℕ) (hj : j ≤ 40) :
    let f := families i
    let e := sixExit j
    let k := kmin6 i + t.val
    ∃ r : ℕ, r < period f k e.n ∧ (∀ z, CRTE f e k z ↔ z % period f k e.n = r) ∧
      ∀ z, z % period f k e.n = r →
        ∃ u : ℕ, let D := C+M*u
                 let B := buyer f z
                 let J := clockE f e k
                 old D < old B ∧ shortcutStep^[J] D = B ∧
                 shortcutStep^[J] (9*D-1) = 9*B-1 ∧
                 ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  obtain ⟨p,s⟩ := bounded i t ⟨j, by omega⟩
  exact purchase6_of i j _ p s

#print axioms low
#print axioms high
#print axioms residue6
#print axioms purchase6_of
#print axioms purchase6
end CollatzConjecture.SixEvenExitFamily
