import Collatz.Community.Ledger.TriplingAffineTwelveReduction
import Collatz.Community.Ledger.TriplingOddZeroFold

/-! At clock eleven, comparison purchases fund both odd cofactors at positive
depth, except for one profile whose ordinary orbits meet directly. At depth
zero in phase three the original comparison is exactly P(9v) ↔ P(v). -/
namespace CollatzConjecture.TriplingAffineClockEleven
open TriplingAffinePriceBank TriplingAffineRoute TriplingDescentWords
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

private def leaf (s : String) : Tree := .leaf (decode s)
private structure Row where
  seed : ℕ
  lower : Tree
  upper : Tree

private def rows : Array Row := #[
  ⟨21011,.two (.two (leaf "OOHHOOHOHOHHHH") (leaf "OOHHOOHOHOHGIDDDDIIIIRHHHH")) (leaf "OOHHOOHOHOHHODDDDIDIRHOR"),leaf ""⟩,
  ⟨32945,leaf "OHOHHHOHOOHHI",leaf ""⟩,
  ⟨4273,leaf "OHOHHHOHOOHH",leaf ""⟩,
  ⟨8251,leaf "",leaf ""⟩,
  ⟨12347,leaf "OOHOOHHHOOHH",leaf ""⟩,
  ⟨1385,leaf "OHOOOOHHHHI",leaf "DDDIDDDIRHOOHOHHI"⟩,
  ⟨21865,leaf "OHOOOOHHHH",leaf ""⟩,
  ⟨18211,leaf "OOHHH",.two (leaf "DDDIDIDIIGHOHOHOHHOHODDIIIDIDIDDDIDIRHOHOHHOR") (leaf "DDGOOHHIDIIIDIDIDDDIDIRHOHOHHOR")⟩,
  ⟨10019,leaf "I",leaf "DDDIDDDIRHOOHOHH"⟩,
  ⟨21089,leaf "I",leaf "DDDIDDDIRHORH"⟩,
  ⟨16993,leaf "",leaf "DDDIDDDIRHOOHOHHI"⟩,
  ⟨20683,leaf "",leaf "DDDIDDDIRHORH"⟩,
  ⟨203,leaf "",leaf "DDDIDDDIRHOR"⟩,
  ⟨13721,leaf "",leaf "DDDIDDDIRHORHI"⟩
]
private def row (d e : ℕ) : Row := (rows[(d-1)*2+(e-2)]?).getD ⟨0,leaf "",leaf ""⟩
private def stride (g : ℕ) := 9*2^(g+1)
private def upperSeed (g d e : ℕ) := (3^(d+e)*(row d e).seed-1)/2^g
private def upperStride (d e : ℕ) := 18*3^(d+e)
private def upperFee (g d e : ℕ) := 2^(g+d)/3^(d+e)
private def check (r : Rule) (a s fee : ℕ) (path : List ℕ) := checkExit r a s fee 38 path
private def Good (rule : Rule) (g d e : ℕ) : Prop :=
  let r := row d e
  0<r.seed ∧ r.seed<stride g ∧ (3^(d+e)*r.seed)%2^(g+1)=1+2^g ∧
  Nat.Coprime (2^(g+1)) (3^(d+e)) ∧ (2^d*r.seed)%9=1 ∧ Nat.Coprime 9 (2^d) ∧
  3^(d+e)*r.seed=1+2^g*upperSeed g d e ∧
  upperFee g d e*upperSeed g d e≤2^d*r.seed ∧
  upperFee g d e*upperStride d e≤2^d*stride g ∧
  accepts (check rule) (2^d) r.lower r.seed (stride g)=true ∧
  accepts (check rule) (upperFee g d e) r.upper (upperSeed g d e) (upperStride d e)=true
private instance (rule : Rule) (g d e : ℕ) : Decidable (Good rule g d e) := by unfold Good; infer_instance

/-- Whole positive-depth route trees that require a paid path. The omitted
depth-two third phase has a direct ordinary merger. -/
def Certified (r : Rule) : Prop :=
  ∀ d : Fin 7, ∀ e : Fin 2, d.val≠1 ∨ e.val≠1 → Good r 11 (d.val+1) (e.val+2)
instance (r : Rule) : Decidable (Certified r) := by unfold Certified; infer_instance
theorem current_certified : Certified TriplingClockTwelvePriceBank.rule := by decide +kernel

private theorem paidTree {P : ℕ → Prop} {V : ℕ → ℕ} {rule : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices rule V)
    {B a s j F : ℕ} {t : Tree} (pass : accepts (check rule) F t a s=true)
    (interval : ∀ y, 0<y → 38*y<V B → (P y ↔ P 1))
    (budget : F*(a+s*j)≤V B) (below : TriplingAgreementBelowWith V P B) : P (a+s*j) ↔ P 1 := by
  obtain ⟨ax,sx,k,path,physical,test⟩ := covers_tree t a s j pass
  rw [physical] at budget ⊢
  obtain ⟨y,pos,small,link⟩ := exit_sound hp price test k budget below
  exact link.trans (interval y pos (small.trans_le budget))

private theorem paid_row {P : ℕ → Prop} {V : ℕ → ℕ} {rule : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices rule V)
    (cert : Certified rule) {d D u v : ℕ} (pos : 1≤d) (hd : d≤7) (hv : Odd v) (proper : d≠2 ∨ D≠5)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (physical : 3^D*u=1+2^11*v)
    (rank : 2^d*u≤V (2^d*u))
    (interval : ∀ n, 0<n → 38*n<V (2^d*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : (P u ↔ P 1) ∧ (P v ↔ P 1) := by
  let e := D-d
  have he : e=2 ∨ e=3 := by dsimp [e]; omega
  have hD : D=d+e := by dsimp [e];omega
  have ok := cert ⟨d-1,by omega⟩ ⟨e-2,by omega⟩ (by dsimp;omega)
  dsimp only at ok
  rw [show d-1+1=d by omega,show e-2+2=e by omega] at ok
  obtain ⟨_,small,r2,gcd2,r9,gcd9,seedShape,fee0,feeStep,lower,upper⟩ := ok
  let a := (row d e).seed
  have hbin : 3^(d+e)*u ≡ 3^(d+e)*a [MOD 2^(11+1)] := by
    change (3^(d+e)*u)%2^(11+1)=(3^(d+e)*a)%2^(11+1)
    rw [←hD,physical, hD, r2]
    obtain ⟨k,hk⟩ := hv
    have form : 1+2^11*v=(1+2^11)+2^(11+1)*k := by rw [hk,pow_succ];ring
    have large : 1<2^11 := by decide
    rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [pow_succ];omega)]
  have h9 : 2^d*u ≡ 2^d*a [MOD 9] := adm.trans r9.symm
  have congr := (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 9 (2^(11+1)) from (by decide : Nat.Coprime 9 2).pow_right _)).mp
      ⟨h9.cancel_left_of_coprime gcd9,hbin.cancel_left_of_coprime gcd2⟩
  change u%stride 11=a%stride 11 at congr
  rw [Nat.mod_eq_of_lt small] at congr
  let k := u/stride 11
  have origin : a+stride 11*k=u := by change (row d e).seed+stride 11*(u/stride 11)=u;rw [←congr];exact Nat.mod_add_div _ _
  have vOrigin : upperSeed 11 d e+upperStride d e*k=v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 11)
    apply Nat.add_left_cancel (n:=1)
    calc
      1+2^11*(upperSeed 11 d e+upperStride d e*k) =
          (1+2^11*upperSeed 11 d e)+(3^(d+e))*(stride 11*k) := by
            unfold upperStride stride;rw [pow_succ];ring
      _ = 3^(d+e)*(a+stride 11*k) := by rw [←seedShape];dsimp [a];ring
      _ = 1+2^11*v := by rw [origin,←hD,physical]
  have budget : upperFee 11 d e*(upperSeed 11 d e+upperStride d e*k)≤2^d*u := by
    rw [←origin]
    have h := Nat.add_le_add fee0 (Nat.mul_le_mul_right k feeStep)
    simpa only [Nat.mul_add,Nat.mul_assoc,a] using h
  have l := paidTree hp price (j:=k) lower interval (origin ▸ rank) below
  have r := paidTree hp price (j:=k) upper interval (budget.trans rank) below
  exact ⟨by change P (a+stride 11*k) ↔ P 1 at l; rwa [origin] at l,
    by rwa [vOrigin] at r⟩


open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

private theorem ordinary {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (word : String) (a s b t : ℕ)
    (pass : walk (fun _ => false) (a,s) (decode word)=some (b,t)) (k : ℕ) :
    P (a+s*k) ↔ P (b+t*k) := by
  apply walk_label hp _ _ _ _ pass
  intro c cp ca h
  contradiction

private theorem fixed_origin {u v m c a : ℕ} (odd : Odd v) (shape : c*u=1+2048*v)
    (adm : (m*u)%9=1) (ter : (m*a)%9=1) (bin : (c*a)%4096=2049)
    (c9 : Nat.Coprime 9 m) (c2 : Nat.Coprime 4096 c) (lt : a<36864) :
    u=a+36864*(u/36864) := by
  have h9 : m*u ≡ m*a [MOD 9] := adm.trans ter.symm
  obtain ⟨k,hk⟩ := odd
  have f : c*u=2049+4096*k := by clear * -shape hk;omega
  have h2 : c*u ≡ c*a [MOD 4096] := by
    change (c*u)%4096=(c*a)%4096
    rw [f,Nat.add_mul_mod_self_left,bin]
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 4096)).mp
    ⟨h9.cancel_left_of_coprime c9,h2.cancel_left_of_coprime c2⟩
  change u%36864=a%36864 at h
  rw [Nat.mod_eq_of_lt lt] at h
  exact (Nat.mod_add_div u 36864).symm.trans (congrArg (fun x => x+36864*(u/36864)) h)

/-- In the depth-two third phase the twelfth ordinary successor of the lower
cofactor is the first ordinary successor of the upper cofactor. -/
theorem depth_two_merger {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u v : ℕ} (adm : 4*u%9=1) (odd : Odd v) (shape : 243*u=1+2048*v) : P u ↔ P v := by
  let k := u/36864
  have form : u=8251+36864*k := fixed_origin odd shape adm (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have upper : v=979+4374*k := by omega
  rw [form,upper]
  exact (ordinary hp "OOHOOHHHOOHH" 8251 36864 1469 6561 (by decide) k).trans
    (ordinary hp "O" 979 4374 1469 6561 (by decide) k).symm

/-- For every positive depth through seven, the original rank's budget
suffices for the cofactor comparison under a certified price rule. -/
theorem positive {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices r V) (cert : Certified r)
    {d D u v : ℕ} (lo : 1≤d) (hi : d≤7) (odd : Odd v)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (shape : 3^D*u=1+2^11*v)
    (room : 2^d*u≤V (2^d*u)) (interval : ∀ n,0<n → 38*n<V (2^d*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : P u ↔ P v := by
  by_cases special : d=2 ∧ D=5
  · obtain ⟨rfl,rfl⟩ := special
    exact depth_two_merger hp adm odd shape
  obtain ⟨a,b⟩ := paid_row hp prices cert lo hi odd (by omega) phase adm shape room interval below
  exact a.trans b.symm

private theorem zero_coordinates {u v : ℕ} (adm : u%9=1) (odd : Odd v) (shape : 27*u=1+2048*v) :
    u=4627+36864*(u/36864) ∧ v=61+486*(u/36864) := by
  have form := fixed_origin (a:=4627) odd shape (show 1*u%9=1 by simpa using adm)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨form,by omega⟩


open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction

/-- All depths and both physical phases at clock eleven. The extra budget
beyond the masked-parent and raw-parent bounds is confined to the single
zero-depth progression at 4627 modulo 36864. -/
theorem clock_eleven_agreement {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices r V) (cert : Certified r)
    (interval : ∀ {b n},TriplingAgreementBelowWith V P b → 0<n → 38*n<V b → (P n ↔ P 1))
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^11*v)
    (raw : 2^d*u≤V (2^d*u))
    (marked : mask (2^d*u) → 152*(2^d*u)≤V (2^d*u))
    (extra : (2^d*u)%36864=4627 → 5*(2^d*u)≤V (2^d*u))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have pos : 0<u := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at shape; omega
  by_cases mark : mask (2^d*u)
  · exact large hp interval (by positivity) (marked mark) below
  have depth : d≤7 := by
    by_contra! deep
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 deep).trans (dvd_mul_right _ _))))
  have pair : P u ↔ P v := by
    by_cases lo : 1≤d
    · exact positive hp prices cert lo depth odd phase adm shape raw (fun _ pn fee => interval below pn fee) below
    obtain rfl : d=0 := by omega
    simp only [pow_zero,one_mul] at adm mark raw extra below
    have three : D=3 := by
      by_contra no
      have two : D=2 := by clear * -phase no; omega
      rw [two] at shape
      exact mark (Or.inr (Or.inr (show u%4=1 by change 9*u=1+2048*v at shape;clear * -shape;omega)))
    have h : 27*u=1+2048*v := by rw [three] at shape;exact shape
    obtain ⟨form,upper⟩ := zero_coordinates adm odd h
    have big := extra (show u%36864=4627 by clear * -form;omega)
    have left := interval below (show 0<9*v by have := odd.pos; omega)
      (show 38*(9*v)<V u by clear * -form upper big; omega)
    have right := interval below odd.pos (show 38*v<V u by clear * -form upper raw;omega)
    have merge := (labels hp (TriplingOddZeroFold.odd_merger 2 odd h)).trans (hp (9*v)).symm
    exact merge.trans (left.trans right.symm)
  exact (labels hp (shortcutFork_halvings d u)).trans
    (pair.trans (triplingUpperHalving_upperLabel hp pos (by decide : 2≤11) phase shape).symm)

/-- Under the current rank, the depth-zero third phase is the only
clock-eleven comparison in the remaining global hypothesis. -/
theorem collatz_of_zero_and_lower {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤11 → (g=11 → d=0) →
      (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (TriplingClockTwelvePriceBank.rank base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingAffineTwelveReduction.collatz_of_clocks_to_eleven hb _ n pos
  intro b d u g v pb adm off narrow depth pr cap seven below
  by_cases hit : 1≤d ∧ g=11
  · obtain ⟨p,rfl⟩ := hit
    rw [pr.base] at adm below
    have prices := TriplingClockTwelvePriceBank.prices hb
    exact positive reachesStep prices current_certified p depth pr.odd_v (phase d u) adm pr.upper
      ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans (TriplingClockTwelvePriceBank.bounds hb _).1))
      (fun _ pn fee => TriplingClockTwelvePriceBank.initial_interval reachesStep prices below pn fee) below
  exact low b d u g v pb adm off narrow depth pr cap (by omega) seven below

#print axioms current_certified
#print axioms depth_two_merger
#print axioms positive
#print axioms clock_eleven_agreement
#print axioms collatz_of_zero_and_lower
end CollatzConjecture.TriplingAffineClockEleven
