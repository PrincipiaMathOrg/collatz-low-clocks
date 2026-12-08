import Collatz.Community.Ledger.TriplingClockSevenRetainedEightBooks
import Collatz.Community.Ledger.TriplingClockSevenFourthIntervalBank
import Collatz.Community.Ledger.TriplingClockEightWeakPriceFacts
import Collatz.Community.Ledger.TriplingClockEightHighProfiles
import Collatz.Community.Ledger.TriplingClockTenHalfParent
import Collatz.Community.Ledger.TriplingClockNinePairReduction

/-! A two-gate comparison on the entire clock-eight depth-four, phase-three profile.
At the exceptional ternary price of the first gate, a single alternate gate reaches the
upper cofactor and its lower arm enters the original interval. -/

namespace CollatzConjecture.TriplingClockSevenRetainedEightFourth
open Function TriplingAffinePairRoute TriplingAffineRoute
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private even_price from Collatz.Community.Ledger.TriplingClockTenHalfParent
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
local notation "Z" => TriplingClockSevenFourthPriceBank.rank

private theorem transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s b t j : ℕ} (k : ℕ) (start : shortcutStep^[j] a=b)
    (stride : shortcutSlope j a*(s/2^j)=t) (div : 2^j∣s) :
    P (a+s*k) ↔ P (b+t*k) := by
  apply labels hp
  have re : a+s*k=a+2^j*((s/2^j)*k) := by
    rw [←Nat.mul_assoc,Nat.mul_div_cancel' div]
  rw [re,shortcutIterate_add_pow,start,←Nat.mul_assoc,stride]

private theorem regular {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (k : ℕ) (off : (7030+15552*k)%4782969≠4782952)
    (below : TriplingAgreementBelowWith (Z base) P (33328+73728*k)) :
    P (2083+4608*k) ↔ P (17795+39366*k) := by
  let c:=7030+15552*k
  let d:=586+1296*k
  let B:=33328+73728*k
  have floor : B≤Z base B := (extendedTriplingWeight_ge B).trans
    ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  have cp : Z base c≤c := by
    have ev : c%4=2 := by dsimp [c]; omega
    rw [TriplingClockSevenFourthPriceBank.off _ (by dsimp [c];omega), TriplingClockEightOnePriceBank.off _ (by dsimp [c];omega), TriplingClockEightThirdPriceBank.off _ (by omega),
      TriplingClockEightWeakPriceBank.rank_eq_of_off _ (by omega),
      TriplingClockNineZeroPriceBank.rank_eq_of_off _ (by omega),
      TriplingClockNineWeakPriceBank.rank_eq_of_off _ (by omega),
      TriplingClockTenPolePriceBank.rank_eq_of_even _ (Nat.even_iff.mpr (by omega))]
    apply even_price hb (by omega) (by omega) (by omega) _ off
    dsimp [c]; omega
  have dp : Z base d≤d := by
    have p := TriplingClockSevenFourthPriceBank.prices hb (586,1296) k (by decide +kernel)
    rw [show TriplingClockSevenFourthPriceBank.rule.fee (586,1296)=1 by decide +kernel,one_mul] at p
    exact p
  have ec := below c (by dsimp [c];omega) (by dsimp [c];omega)
    (cp.trans_lt ((show c<B by dsimp [c,B];omega).trans_le floor))
  have ed := below d (by dsimp [d];omega) (by dsimp [d];omega)
    (dp.trans_lt ((show d<B by dsimp [d,B];omega).trans_le floor))
  have upper : P (9*c-1) ↔ P (17795+39366*k) := by
    rw [show 9*c-1=63269+139968*k by dsimp [c];omega]
    exact transfer (j:=5) hp k (by decide +kernel) (by decide +kernel) (by decide)
  have middle : P c ↔ P (9*d-1) := by
    rw [show 9*d-1=5273+11664*k by dsimp [d];omega]
    exact transfer (j:=2) hp k (by decide +kernel) (by decide +kernel) (by decide)
  have lower : P (2083+4608*k) ↔ P (220+486*k) :=
    transfer (j:=8) hp k (by decide +kernel) (by decide +kernel) (by decide)
  have price := TriplingClockSevenFourthPriceBank.prices hb
  have pay (n : ℕ) (pos : 0<n) (cash : 38*n<B) : P n ↔ P 1 :=
    TriplingClockSevenFourthIntervalBank.initial_interval hp price below pos (cash.trans_le floor)
  exact lower.trans ((pay _ (by omega) (by dsimp [B];omega)).trans
    ((pay d (by dsimp [d];omega) (by dsimp [d,B];omega)).symm.trans
      (ed.trans (middle.symm.trans (ec.trans upper)))))

private def poleRoute : Route := .interval (decode "OOHHHHOH")
  (decode "IDIDIIDDDIIDIDIDDIIRHHOHHH")

private theorem pole {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (k : ℕ) (mark : (7030+15552*k)%4782969=4782952)
    (below : TriplingAgreementBelowWith (Z base) P (33328+73728*k)) :
    P (2083+4608*k) ↔ P (17795+39366*k) := by
  let t:=k/19683
  have origin : k=19375+19683*t := by
    have a:=Nat.mod_add_div k 19683
    have b:=Nat.mod_lt k (by decide : 0<19683)
    dsimp [t];omega
  let b:=33328+73728*k
  have floor : b≤Z base b := (extendedTriplingWeight_ge b).trans
    ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  have price := TriplingClockSevenFourthPriceBank.prices hb
  have path := TriplingAffinePairRoute.sound hp price below
    (fun _ pos cash => TriplingClockSevenFourthIntervalBank.initial_interval hp price below pos cash)
    poleRoute (1428513328,1451188224) (89282083,90699264) (762734045,774840978) t
    (show value (1428513328,1451188224) t≤Z base b by
      apply le_trans _ floor
      dsimp [value,b]; omega) (by decide +kernel)
  dsimp only [value] at path
  convert path using 2 <;> omega

private theorem coordinates {u v : ℕ} (odd : Odd v) (adm : (16*u)%9=1)
    (shape : 2187*u=1+256*v) : ∃ k, u=2083+4608*k ∧ v=17795+39366*k := by
  obtain ⟨j,hj⟩:=odd
  have bin : 2187*u ≡ 2187*2083 [MOD 512] := by
    rw [shape,hj]
    change (1+256*(2*j+1))%512=257
    rw [show 1+256*(2*j+1)=257+512*j by ring,Nat.add_mul_mod_self_left]
  have tern : 16*u ≡ 16*2083 [MOD 9] := adm
  have joint := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 512)).mp
    ⟨tern.cancel_left_of_coprime (by decide),bin.cancel_left_of_coprime (by decide)⟩
  change u%4608=2083 at joint
  have origin := Nat.mod_add_div u 4608
  rw [joint] at origin
  refine ⟨u/4608,origin.symm,?_⟩
  clear * -origin shape
  omega

/-- Every positive-cofactor parameter of the physical `(d,D,g)=(4,7,8)` row has agreement
at its own strict parent rank. -/
theorem comparison {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (16*u)%9=1) (shape : 2187*u=1+256*v)
    (below : TriplingAgreementBelowWith (Z base) P (16*u)) : P u ↔ P v := by
  obtain ⟨k,uform,vform⟩ := coordinates odd adm shape
  have bform : 16*u=33328+73728*k := by omega
  rw [bform] at below
  rw [uform,vform]
  by_cases mark : (7030+15552*k)%4782969=4782952
  · exact pole hp hb k mark below
  · exact regular hp hb k mark below

#print axioms comparison
end CollatzConjecture.TriplingClockSevenRetainedEightFourth

namespace CollatzConjecture.TriplingClockSevenRetainedEightHigh
open TriplingAffinePairRoute TriplingAffineRoute TriplingAffinePriceBank Function
open private Certified paired_row from Collatz.Community.Ledger.TriplingClockEightHighProfiles
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
/-- Every physical exponent at least six except the depth-four, exponent-seven
profile has a complete
paired-word proof under the same original-parent rank. -/
theorem comparison {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (positive : 1≤d) (depth : d≤7) (odd : Odd v)
    (high : 6≤D) (away : d≠4 ∨ D≠7) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (shape : 3^D*u=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P (2^d*u)) :
    P u ↔ P v := by
  have price := TriplingClockSevenFourthPriceBank.prices hb
  have budget := (extendedTriplingWeight_ge (2^d*u)).trans
    ((hb.1 _).trans ((TriplingClockEightWeakPriceBank.bounds hb _).1.trans (((TriplingClockEightThirdPriceBank.extends_rank base _).trans (((TriplingClockEightOnePriceBank.extends_rank base _).trans (TriplingClockSevenFourthPriceBank.extends_rank base _)))))))
  exact paired_row hp price checked positive depth odd high away phase adm shape budget
    (fun _ pos small => TriplingClockSevenFourthIntervalBank.initial_interval hp price below pos small) below

/-- Every clock-eight profile in the active positive-depth range with upper depth at least six
preserves both cofactor labels under the original strict parent hypothesis. -/
theorem all_high {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (positive : 1≤d) (depth : d≤7) (odd : Odd v)
    (high : 6≤D) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (shape : 3^D*u=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P (2^d*u)) :
    P u ↔ P v := by
  by_cases away : d≠4 ∨ D≠7
  · exact comparison hp hb positive depth odd high away phase adm shape below
  · have hd : d=4 := by omega
    have hD : D=7 := by omega
    subst d; subst D
    exact TriplingClockSevenRetainedEightFourth.comparison hp hb odd adm shape below

#print axioms comparison
#print axioms all_high
end CollatzConjecture.TriplingClockSevenRetainedEightHigh
