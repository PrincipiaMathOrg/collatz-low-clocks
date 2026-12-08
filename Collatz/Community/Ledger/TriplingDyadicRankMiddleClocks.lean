import Collatz.Community.Ledger.TriplingAffinePriceBank
import Collatz.Community.Ledger.TriplingDyadicRankReduction

/-! Lower and upper affine interval exits for bounded clocks. The ordinary
and paid-route vocabulary comes from TriplingInitialInterval38,
TriplingClockSeventeenDepthZero and TriplingPrunedClockBands. The finite
checks below certify the actual two endpoint routes and their fees for
each profile at the indicated parent. -/
namespace CollatzConjecture.TriplingDyadicRankMiddleClocks
open TriplingAffinePriceBank TriplingAffineRoute TriplingDescentWords
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

private def words : Array String := #[
  "",
  "I",
  "DII",
  "ODDIR",
  "OOHHH",
  "ODDIRH",
  "OHOOOOHHHH",
  "DDIIDIDIDIIR",
  "OHOOOOHHHHOR",
  "OHOHHHOHOOHOH",
  "OOHOOHHHOOHODDIR",
  "OHOHHHOHOOHODDIRH",
  "OOHOOHHHOOHODDIRH",
  "OOHHOOHOHOHOHODDIDDIDIRHOR",
  "OOHHOOHOHOHOHOOOHODDIIRHHOH",
  "OOHHOOHOHOHODDIDDIDROOHHHOHOHHHH",
  "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHHH",
  "OOHHOOHOHOHOHODDIDDIDIRHOHOHOHOHHI",
  "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHHI",
  "OOHHOOHOHOHOHODDIDDIDIRHOHOHOHOHOHH",
  "OOHHOOHOHOHOHGOHHIDIDDIDDDDIIIIRHHHH",
  "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHOHHI",
  "OOHHOOHOHOHOHODDIDDIDIRHOHOHOHOHOHOHH",
  "OOHHOOHOHOHODDIDDIDROOHHHOHGIDDIDIRHOR",
  "OOHHOOHOHOHOHODDIDDIDIRHOHOHOHGHOHHHHI",
  "OOHHOOHOHOHOHODDIDDIDIRHOHOHOHOHOHOHOHH",
  "OOHHOOHOHOHODDIDDIDROOHHHOHOHHODDDDDDIIRHHOHOHH",
  "OOHHOOHOHOHOHODDIDDIDIRHOHOHOHGHOHHHODDIIDDDDDIIRHHOHOHH",
  "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHHODDDDIDIIIDDDIDROOHHOHHHOHOHH"
]

private def w (i : ℕ) : Tree := .leaf (((words[i]?).getD "").toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)

private structure Row where
  seed : ℕ
  lower : Tree
  upper : Tree

private def rows : Array Row := #[
  ⟨0,w 0,w 0⟩,
  ⟨0,w 0,w 0⟩,
  ⟨113171,.two (.two (w 20) (w 23)) (w 23),w 0⟩,
  ⟨125105,w 11,w 0⟩,
  ⟨59569,w 9,w 0⟩,
  ⟨63547,w 12,w 0⟩,
  ⟨30779,w 10,w 0⟩,
  ⟨130409,w 8,w 0⟩,
  ⟨114025,w 6,w 0⟩,
  ⟨147235,w 4,w 0⟩,
  ⟨65315,w 1,w 0⟩,
  ⟨76385,w 1,w 0⟩,
  ⟨109153,w 0,w 0⟩,
  ⟨112843,w 0,w 3⟩,
  ⟨129227,w 0,w 0⟩,
  ⟨32153,w 0,w 3⟩,
  ⟨114073,w 0,w 2⟩,
  ⟨130867,w 0,w 5⟩,
  ⟨0,w 0,w 0⟩,
  ⟨170515,.two (w 26) (.two (w 15) (.two (.two (w 24) (w 27)) (w 14))),w 0⟩,
  ⟨39443,w 13,w 0⟩,
  ⟨198833,w 11,w 0⟩,
  ⟨133297,w 9,w 0⟩,
  ⟨284731,w 12,w 0⟩,
  ⟨251963,w 10,w 0⟩,
  ⟨204137,w 8,w 0⟩,
  ⟨40297,w 6,w 0⟩,
  ⟨220963,w 4,w 0⟩,
  ⟨286499,w 1,w 0⟩,
  ⟨150113,w 1,w 0⟩,
  ⟨182881,w 0,w 0⟩,
  ⟨39115,w 0,w 0⟩,
  ⟨202955,w 0,w 0⟩,
  ⟨253337,w 0,w 1⟩,
  ⟨187801,w 0,w 0⟩,
  ⟨204595,w 0,w 7⟩,
  ⟨0,w 0,w 0⟩,
  ⟨23059,w 17,w 0⟩,
  ⟨481811,w 13,w 0⟩,
  ⟨51377,w 11,w 0⟩,
  ⟨575665,w 9,w 0⟩,
  ⟨432187,w 12,w 0⟩,
  ⟨104507,w 10,w 0⟩,
  ⟨56681,w 8,w 0⟩,
  ⟨187753,w 6,w 0⟩,
  ⟨368419,w 4,w 0⟩,
  ⟨433955,w 1,w 0⟩,
  ⟨297569,w 1,w 0⟩,
  ⟨35425,w 0,w 0⟩,
  ⟨186571,w 0,w 0⟩,
  ⟨55499,w 0,w 0⟩,
  ⟨105881,w 0,w 0⟩,
  ⟨40345,w 0,w 0⟩,
  ⟨57139,w 0,w 0⟩,
  ⟨0,w 0,w 0⟩,
  ⟨317971,.two (w 28) (w 16),w 0⟩,
  ⟨186899,w 13,w 0⟩,
  ⟨936113,w 11,w 0⟩,
  ⟨280753,w 9,w 0⟩,
  ⟨137275,w 12,w 0⟩,
  ⟨399419,w 10,w 0⟩,
  ⟨351593,w 8,w 0⟩,
  ⟨482665,w 6,w 0⟩,
  ⟨73507,w 4,w 0⟩,
  ⟨728867,w 1,w 0⟩,
  ⟨592481,w 1,w 0⟩,
  ⟨330337,w 0,w 0⟩,
  ⟨1071307,w 0,w 0⟩,
  ⟨940235,w 0,w 0⟩,
  ⟨400793,w 0,w 0⟩,
  ⟨925081,w 0,w 0⟩,
  ⟨352051,w 0,w 0⟩,
  ⟨0,w 0,w 0⟩,
  ⟨907795,w 19,w 0⟩,
  ⟨1956371,w 13,w 0⟩,
  ⟨1525937,w 11,w 0⟩,
  ⟨2050225,w 9,w 0⟩,
  ⟨1906747,w 12,w 0⟩,
  ⟨2168891,w 10,w 0⟩,
  ⟨2121065,w 8,w 0⟩,
  ⟨1072489,w 6,w 0⟩,
  ⟨1842979,w 4,w 0⟩,
  ⟨1318691,w 1,w 0⟩,
  ⟨2657,w 1,w 0⟩,
  ⟨2099809,w 0,w 0⟩,
  ⟨1661131,w 0,w 0⟩,
  ⟨350411,w 0,w 0⟩,
  ⟨990617,w 0,w 0⟩,
  ⟨1514905,w 0,w 0⟩,
  ⟨941875,w 0,w 0⟩,
  ⟨0,w 0,w 0⟩,
  ⟨2087443,w 18,w 0⟩,
  ⟨3136019,w 13,w 0⟩,
  ⟨346289,w 11,w 0⟩,
  ⟨870577,w 9,w 0⟩,
  ⟨3086395,w 12,w 0⟩,
  ⟨989243,w 10,w 0⟩,
  ⟨3300713,w 8,w 0⟩,
  ⟨2252137,w 6,w 0⟩,
  ⟨3022627,w 4,w 0⟩,
  ⟨2498339,w 1,w 0⟩,
  ⟨1182305,w 1,w 0⟩,
  ⟨3279457,w 0,w 0⟩,
  ⟨2840779,w 0,w 0⟩,
  ⟨3889355,w 0,w 0⟩,
  ⟨2170265,w 0,w 0⟩,
  ⟨2694553,w 0,w 0⟩,
  ⟨2121523,w 0,w 0⟩,
  ⟨0,w 0,w 0⟩,
  ⟨4446739,w 22,w 0⟩,
  ⟨5495315,w 13,w 0⟩,
  ⟨7424177,w 11,w 0⟩,
  ⟨3229873,w 9,w 0⟩,
  ⟨727099,w 12,w 0⟩,
  ⟨8067131,w 10,w 0⟩,
  ⟨941417,w 8,w 0⟩,
  ⟨9330025,w 6,w 0⟩,
  ⟨663331,w 4,w 0⟩,
  ⟨4857635,w 1,w 0⟩,
  ⟨8260193,w 1,w 0⟩,
  ⟨920161,w 0,w 0⟩,
  ⟨5200075,w 0,w 0⟩,
  ⟨6248651,w 0,w 0⟩,
  ⟨4529561,w 0,w 0⟩,
  ⟨335257,w 0,w 0⟩,
  ⟨9199411,w 0,w 0⟩,
  ⟨0,w 0,w 0⟩,
  ⟨18602515,w 21,w 0⟩,
  ⟨10213907,w 13,w 0⟩,
  ⟨2705585,w 11,w 0⟩,
  ⟨17385649,w 9,w 0⟩,
  ⟨14882875,w 12,w 0⟩,
  ⟨12785723,w 10,w 0⟩,
  ⟨5660009,w 8,w 0⟩,
  ⟨14048617,w 6,w 0⟩,
  ⟨5381923,w 4,w 0⟩,
  ⟨9576227,w 1,w 0⟩,
  ⟨12978785,w 1,w 0⟩,
  ⟨15075937,w 0,w 0⟩,
  ⟨9918667,w 0,w 0⟩,
  ⟨1530059,w 0,w 0⟩,
  ⟨18685337,w 0,w 0⟩,
  ⟨14491033,w 0,w 0⟩,
  ⟨13918003,w 0,w 0⟩,
  ⟨0,w 0,w 0⟩,
  ⟨28039699,w 25,w 0⟩,
  ⟨19651091,w 13,w 0⟩,
  ⟨12142769,w 11,w 0⟩,
  ⟨7948465,w 9,w 0⟩,
  ⟨5445691,w 12,w 0⟩,
  ⟨22222907,w 10,w 0⟩,
  ⟨33971561,w 8,w 0⟩,
  ⟨4611433,w 6,w 0⟩,
  ⟨33693475,w 4,w 0⟩,
  ⟨139043,w 1,w 0⟩,
  ⟨22415969,w 1,w 0⟩,
  ⟨5638753,w 0,w 0⟩,
  ⟨481483,w 0,w 0⟩,
  ⟨29841611,w 0,w 0⟩,
  ⟨28122521,w 0,w 0⟩,
  ⟨23928217,w 0,w 0⟩,
  ⟨23355187,w 0,w 0⟩
]
private def row (g d e : ℕ) : Row := (rows[(g-13)*18+2*d+(e-2)]?).getD ⟨0,w 0,w 0⟩
private def stride (g : ℕ) := 9*2^(g+1)
private def upperSeed (g d e : ℕ) := (3^(d+e)*(row g d e).seed-1)/2^g
private def upperStride (d e : ℕ) := 18*3^(d+e)
private def upperFee (g d e : ℕ) := 2^(g+d)/3^(d+e)
private def check (a s fee : ℕ) (path : List ℕ) := checkExit maskRule a s fee 38 path
private def Good (g d e : ℕ) : Prop :=
  let r := row g d e
  0<r.seed ∧ r.seed<stride g ∧ (3^(d+e)*r.seed)%2^(g+1)=1+2^g ∧
  Nat.Coprime (2^(g+1)) (3^(d+e)) ∧ (2^d*r.seed)%9=1 ∧ Nat.Coprime 9 (2^d) ∧
  3^(d+e)*r.seed=1+2^g*upperSeed g d e ∧
  upperFee g d e*upperSeed g d e≤2^d*r.seed ∧
  upperFee g d e*upperStride d e≤2^d*stride g ∧
  accepts check (2^d) r.lower r.seed (stride g)=true ∧
  accepts check (upperFee g d e) r.upper (upperSeed g d e) (upperStride d e)=true
private instance (g d e : ℕ) : Decidable (Good g d e) := by unfold Good; infer_instance
private def Eligible (g d e : ℕ) := (14≤g ∨ 1≤d) ∧ (1≤d ∨ e=3)
private instance (g d e : ℕ) : Decidable (Eligible g d e) := by unfold Eligible; infer_instance
private theorem checked : ∀ g : Fin 9, ∀ d : Fin 9, ∀ e : Fin 2,
    Eligible (13+g.val) d.val (2+e.val) → Good (13+g.val) d.val (2+e.val) := by decide +kernel

private theorem paidTree {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices maskRule V)
    {B a s j F : ℕ} {t : Tree} (pass : accepts check F t a s=true)
    (interval : ∀ y, 0<y → 38*y<V B → (P y ↔ P 1))
    (budget : F*(a+s*j)≤V B) (below : TriplingAgreementBelowWith V P B) : P (a+s*j) ↔ P 1 := by
  obtain ⟨ax,sx,k,path,physical,test⟩ := covers_tree t a s j pass
  rw [physical] at budget ⊢
  obtain ⟨y,pos,small,link⟩ := exit_sound hp price test k budget below
  exact link.trans (interval y pos (small.trans_le budget))

/-- Both odd cofactors are funded at the original parent of each listed
profile. Clocks 14 through 21 use both phases at positive depth and
phase three at depth zero. Clock 13 uses both phases at positive depth. -/
theorem cofactors {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices maskRule V)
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
  dsimp only at useRow
  rw [show 13+(g-13)=g by omega,show 2+(e-2)=e by omega] at useRow
  have ok := useRow (show Eligible g d e from ⟨covered,by omega⟩)
  obtain ⟨_,small,r2,gcd2,r9,gcd9,seedShape,fee0,feeStep,lower,upper⟩ := ok
  let a := (row g d e).seed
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
  have origin : a+stride g*k=u := by change (row g d e).seed+stride g*(u/stride g)=u;rw [←congr];exact Nat.mod_add_div _ _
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

private theorem plus_prices {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) :
    Prices maskRule (TriplingDyadicRankOddPhase.weightPlus base) := by
  intro x k valid
  have fee := TriplingAffinePriceBank.prices hb x k valid
  apply le_trans _ fee
  let n := value x k
  change TriplingDyadicRankOddPhase.weightPlus base n ≤ TriplingAffinePriceBank.rank base n
  by_cases selected : n%512=0 ∨ n%4=1
  · have marked : mask n := by unfold mask; omega
    simp only [TriplingDyadicRankOddPhase.weightPlus,selected,ite_true,TriplingAffinePriceBank.rank,marked,le_refl]
  · simpa only [TriplingDyadicRankOddPhase.weightPlus,ite_eq_right selected] using
      (TriplingAffinePriceBank.bounds hb n).1

/-- For the rank charging multiples of 512 and parents one modulo four, clocks
at most twelve and depth zero at clock thirteen suffice. The two odd cofactors
are compared under the same rank used by the induction. -/
theorem collatz_of_clocks_to_thirteen_plus {base : ℕ → ℕ}
    (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v, 0<b → b%9=1 → b%4≠1 → d≤8 →
      TriplingFiniteUpperParameters b d u g v → g≤13 → (g=13 → d=0) →
      TriplingAgreementBelowWith (TriplingDyadicRankOddPhase.weightPlus base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingDyadicRankReduction.collatz_of_short_profiles_plus hb _ n pos
  intro b d u g v positive adm off hd pr cap below
  by_cases known : 13≤g ∧ (14≤g ∨ 1≤d)
  · have hp (j : ℕ) : ReachesOne j ↔ ReachesOne (shortcutStep j) := by
      rw [reachesOne_iff_shortcut j,reachesOne_iff_shortcut (shortcutStep j)]
      exact (shortcutReachesOne_step_iff j).symm
    have phase : triplingFiniteUpperPhase d u=d+2 ∨ triplingFiniteUpperPhase d u=d+3 := by
      unfold triplingFiniteUpperPhase; split <;> simp
    have regular : 1≤d ∨ triplingFiniteUpperPhase d u=3 := by
      by_cases positiveDepth : 1≤d
      · exact Or.inl positiveDepth
      · obtain rfl : d=0 := by omega
        have physical : b=u := by simpa only [pow_zero,one_mul] using pr.base
        have other : u%4≠1 := physical ▸ off
        exact Or.inr (by simp [triplingFiniteUpperPhase,other])
    rw [pr.base] at adm below
    have bd := (extendedTriplingWeight_ge (2^d*u)).trans
      ((hb.1 _).trans (TriplingDyadicRankOddPhase.bounds hb _).1)
    obtain ⟨a,c⟩ := cofactors hp (plus_prices hb) hd known.1 cap pr.odd_v known.2 regular phase
      adm pr.upper bd (fun _ p small =>
        TriplingDyadicRankInterval.initial_interval hp (TriplingDyadicRankOddPhase.prices hb) below p small) below
    exact a.trans c.symm
  · exact low b d u g v positive adm off hd pr (by omega) (by omega) below

#print axioms cofactors
#print axioms collatz_of_clocks_to_thirteen_plus
end CollatzConjecture.TriplingDyadicRankMiddleClocks
