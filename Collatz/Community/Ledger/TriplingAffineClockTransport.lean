import Collatz.Community.Ledger.TriplingAffineClockTwelve

/-! Repricing the checked clock tables. The imported tables fix each word,
cofactor progression and budget. The finite condition rechecks the purchases
under the supplied rule at those same budgets. -/
namespace CollatzConjecture.TriplingAffineClockTransport
open TriplingAffinePriceBank TriplingAffineRoute TriplingDescentWords
open private row Row Row.seed Row.lower Row.upper stride upperSeed upperStride upperFee Eligible checked from
  Collatz.Community.Ledger.TriplingDyadicRankMiddleClocks
open private check paidTree from Collatz.Community.Ledger.TriplingAffineClockTwelve
open private label decode lowerRow lower_data from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

private def passes (r : Rule) (g d e : ℕ) : Prop :=
  let t := row g d e
  accepts (check r) (2^d) (Row.lower t) (Row.seed t) (stride g)=true ∧
    accepts (check r) (upperFee g d e) (Row.upper t) (upperSeed g d e) (upperStride d e)=true
private instance (r : Rule) (g d e : ℕ) : Decidable (passes r g d e) := by
  unfold passes; infer_instance

/-- Purchases in the nonzero-depth clock-thirteen rows, the clocks from
fourteen through twenty-one, the high-clock bank, and the depth-seven gate. -/
def Certified (r : Rule) : Prop :=
  (∀ g : Fin 9, ∀ d : Fin 9, ∀ e : Fin 2,
    Eligible (13+g.val) d.val (2+e.val) → passes r (13+g.val) d.val (2+e.val)) ∧
  (∀ i : Fin 9, ∀ j : Fin 2, i.val≠0 ∨ j.val=1 →
    let t := lowerRow i.val (2+j.val)
    checkExit r t.1 (2^22*9) (2^i.val) 869 (decode t.2)=true) ∧
  checkExit r 15608 177147 6 38 [3,0,0,0,3,5,1,3]=true
instance (r : Rule) : Decidable (Certified r) := by unfold Certified; infer_instance

theorem middle {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices r V) (cert : Certified r)
    {d D g u v : ℕ} (hd : d≤8) (lo : 13≤g) (hi : g≤21) (hv : Odd v)
    (covered : 14≤g ∨ 1≤d) (regular : 1≤d ∨ D=3)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (physical : 3^D*u=1+2^g*v)
    (rank : 2^d*u≤V (2^d*u))
    (interval : ∀ n, 0<n → 38*n<V (2^d*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : (P u ↔ P 1) ∧ (P v ↔ P 1) := by
  let e := D-d
  have he : e=2 ∨ e=3 := by dsimp [e]; omega
  have hD : D=d+e := by dsimp [e];omega
  have useRow := checked ⟨g-13,by omega⟩ ⟨d,by omega⟩ ⟨e-2,by omega⟩
  have useNew := cert.1 ⟨g-13,by omega⟩ ⟨d,by omega⟩ ⟨e-2,by omega⟩
  dsimp only at useRow useNew
  rw [show 13+(g-13)=g by omega,show 2+(e-2)=e by omega] at useRow useNew
  have ok := useRow (show Eligible g d e from ⟨covered,by omega⟩)
  obtain ⟨_,small,r2,gcd2,r9,gcd9,seedShape,fee0,feeStep,_⟩ := ok
  obtain ⟨lower,upper⟩ := useNew (show Eligible g d e from ⟨covered,by omega⟩)
  let a := (Row.seed (row g d e))
  have hbin : 3^(d+e)*u ≡ 3^(d+e)*a [MOD 2^(g+1)] := by
    change (3^(d+e)*u)%2^(g+1)=(3^(d+e)*a)%2^(g+1)
    rw [←hD,physical, hD, r2]
    obtain ⟨k,hk⟩ := hv
    have form : 1+2^g*v=(1+2^g)+2^(g+1)*k := by rw [hk,pow_succ];ring
    have large : 1<2^g := by
      exact (show 1<2^13 by decide).trans_le (Nat.pow_le_pow_right (by decide) lo)
    rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [pow_succ];omega)]
  have h9 : 2^d*u ≡ 2^d*a [MOD 9] := adm.trans r9.symm
  have congr := (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 9 (2^(g+1)) from (by decide : Nat.Coprime 9 2).pow_right _)).mp
      ⟨h9.cancel_left_of_coprime gcd9,hbin.cancel_left_of_coprime gcd2⟩
  change u%stride g=a%stride g at congr
  rw [Nat.mod_eq_of_lt small] at congr
  let k := u/stride g
  have origin : a+stride g*k=u := by change (Row.seed (row g d e))+stride g*(u/stride g)=u;rw [←congr];exact Nat.mod_add_div _ _
  have vOrigin : upperSeed g d e+upperStride d e*k=v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos g)
    apply Nat.add_left_cancel (n:=1)
    calc
      1+2^g*(upperSeed g d e+upperStride d e*k) =
          (1+2^g*upperSeed g d e)+(3^(d+e))*(stride g*k) := by
            unfold upperStride stride;rw [pow_succ];ring
      _ = 3^(d+e)*(a+stride g*k) := by rw [←seedShape];dsimp [a];ring
      _ = 1+2^g*v := by rw [origin,←hD,physical]
  have budget : upperFee g d e*(upperSeed g d e+upperStride d e*k)≤2^d*u := by
    rw [←origin]
    have h := Nat.add_le_add fee0 (Nat.mul_le_mul_right k feeStep)
    simpa only [Nat.mul_add,Nat.mul_assoc,a] using h
  have l := paidTree hp price (j:=k) lower interval (origin ▸ rank) below
  have r := paidTree hp price (j:=k) upper interval (budget.trans rank) below
  exact ⟨by change P (a+stride g*k) ↔ P 1 at l; rwa [origin] at l,
    by rwa [vOrigin] at r⟩

theorem high {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (oracle : Prices r V) (cert : Certified r)
    {d D g u v : ℕ} (hg : 22≤g) (hd : d≤8) (hod : Odd v)
    (adm : (2^d*u)%9=1) (nontriv : d≠0 ∨ D=3)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (rank : 2^d*u≤V (2^d*u))
    (interval : ∀ n,0<n → 38*n<V (2^d*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let j : Fin 2 := ⟨D-(d+2),by omega⟩
  have dj : d+2+j.val=D := by dsimp [j];omega
  let w := lowerRow d (2+j.val)
  have f := lower_data ⟨d,by omega⟩ j (by dsimp only;omega)
  dsimp only at f
  rw [dj] at f
  obtain ⟨small,p9,p2,_,price⟩ := f
  have ready := cert.2.1 ⟨d,by omega⟩ j (by dsimp only;omega)
  dsimp only at ready
  have bin : Nat.ModEq (2^22) (3^D*u) (3^D*w.1) := by
    change (3^D*u)%2^22=(3^D*w.1)%2^22
    rw [shape,show g=22+(g-22) by omega,pow_add,Nat.mul_assoc,Nat.add_mul_mod_self_left,p2]
    decide
  have ter : Nat.ModEq 9 (2^d*u) (2^d*w.1) := adm.trans p9.symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^22) 9)).mp
    ⟨bin.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _),
      ter.cancel_left_of_coprime ((by decide : Nat.Coprime 9 2).pow_right _)⟩
  change u%(2^22*9)=w.1%(2^22*9) at both
  have residue : u%(2^22*9)=w.1 := both.trans (Nat.mod_eq_of_lt small)
  let k := u/(2^22*9)
  have eqn : u=w.1+(2^22*9)*k := (Nat.mod_add_div u _).symm.trans
    (congrArg (fun z => z+(2^22*9)*k) residue)
  have hu : 0<u := by by_contra! z;simp [show u=0 by omega] at shape;omega
  have lo : P u ↔ P 1 := by
    have budget : 2^d*(w.1+(2^22*9)*k)≤V (2^d*u) := by rw [←eqn];exact rank
    obtain ⟨y,hy,py,path⟩ := exit_sound hp oracle ready k budget below
    rw [←eqn] at path py
    exact path.trans (interval _ hy (by omega))
  have scaled : 3^D*(2^d*u)=2^d+2^(d+g)*v := by
    rw [pow_add,show 3^D*(2^d*u)=2^d*(3^D*u) by ring,shape];ring
  have pp := Nat.mul_le_mul_right v
    (price.trans (Nat.pow_le_pow_right (by decide) (show d+22≤d+g by omega)))
  have high : 869*v<2^d*u := by
    apply (Nat.mul_lt_mul_left (by positivity : 0<(3:ℕ)^D)).mp
    rw [scaled,show 3^D*(869*v)=(869*3^D)*v by ring]
    have positive : 0<(2:ℕ)^d := by positivity
    omega
  have up := interval v hod.pos (show 38*v<V (2^d*u) by omega)
  have start := label hp d (2^d*u)
  rw [shortcutFork_halvings] at start
  exact start.trans (lo.trans (up.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by omega) phase shape).symm))

theorem seven {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (oracle : Prices r V) (cert : Certified r)
    {g u v : ℕ} (clock : 8≤g) (adm : (2^7*u)%9=1) (shape : 3^9*u=1+2^g*v)
    (room : 512*u≤V (2^7*u))
    (interval : ∀ n,0<n → 38*n<V (2^7*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^7*u)) : P u ↔ P v := by
  have h := shape
  rw [show g=8+(g-8) by omega, pow_add, Nat.mul_assoc] at h
  change 19683*u=1+256*(2^(g-8)*v) at h
  change (128*u)%9=1 at adm
  have binary : 19683*u ≡ 19683*203 [MOD 256] := by
    change (19683*u)%256=(19683*203)%256
    rw [h, Nat.add_mul_mod_self_left]
  have ternary : 128*u ≡ 128*203 [MOD 9] := adm
  have residue := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 256)).mp
    ⟨ternary.cancel_left_of_coprime (by decide),binary.cancel_left_of_coprime (by decide)⟩
  change u%2304=203 at residue
  let k := u/2304
  have form : u=203+2304*k := (Nat.mod_add_div u 2304).symm.trans
    (congrArg (fun r => r+2304*(u/2304)) residue)
  have x : 15608+177147*k=2^(g-8)*v := by clear * -h form; omega
  have cost : 6*(15608+177147*k)≤512*u := by clear * -form; omega
  obtain ⟨y,hy,price,join⟩ := exit_sound hp oracle cert.2.2 k (cost.trans room) below
  have low := interval u
    (show 0<u by clear * -form; omega) (show 38*u<V (2^7*u) by clear * -form room; omega)
  have high := interval y hy (price.trans_le (cost.trans room))
  rw [x] at join
  exact low.trans (high.symm.trans (join.symm.trans (labels hp (shortcutFork_halvings (g-8) v))))

#print axioms middle
#print axioms high
#print axioms seven
end CollatzConjecture.TriplingAffineClockTransport
