import Collatz.Community.Ledger.TriplingAffinePriceReduction

/-! Clock twelve compares both physical cofactors at the same parent.
The zero-depth third phase has a single, uniformly priced comparison path. -/
namespace CollatzConjecture.TriplingAffineClockTwelve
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
  ⟨2579,.two (leaf "OOHHOOHOHOHODDIDDIDROOHHHOHHH") (leaf "OOHHOOHOHOHGIDDDDIIIIRHHHH"),leaf ""⟩,
  ⟨14513,leaf "OHOHHHOHOOHODDIRH",leaf ""⟩,
  ⟨22705,.two (leaf "OHOHHHOHOOHODDIIDGOHHHHHHI") (.two (leaf "OHOHHHOHOOHOOHH") (leaf "OHOHHHOHOOHODDIIDGOHHIDIIGHOHOHHOHHIDIDDDDDIDIIDROOOOOHODDIIIIRHHHH")),leaf ""⟩,
  ⟨26683,leaf "OOHOOHHHOOHODDIRH",leaf ""⟩,
  ⟨67643,leaf "OOHOOHHHOOHODDIR",leaf ""⟩,
  ⟨19817,leaf "OHOOOOHHHHI",leaf ""⟩,
  ⟨3433,leaf "OHOOOOHHHH",leaf ""⟩,
  ⟨36643,leaf "OOHHH",leaf "I"⟩,
  ⟨28451,leaf "I",leaf ""⟩,
  ⟨39521,leaf "I",leaf "II"⟩,
  ⟨72289,leaf "",leaf ""⟩,
  ⟨2251,leaf "",leaf "IIDIDIDIIII"⟩,
  ⟨18635,leaf "",leaf "I"⟩,
  ⟨69017,leaf "",leaf "IIDIDIDIIR"⟩,
  ⟨3481,leaf "",leaf "II"⟩,
  ⟨20275,leaf "",leaf "IIDIDIDIIR"⟩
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

/-- The two finite affine route banks checked for a given comparison price rule. -/
def Certified (r : Rule) : Prop :=
  (∀ d : Fin 8, ∀ e : Fin 2, Good r 12 (d.val+1) (e.val+2)) ∧
  checkExit r 59923 73728 3 38 (decode "OOHHOOHOHOHODDIDDIDROOHHHOHHI")=true
instance (r : Rule) : Decidable (Certified r) := by unfold Certified; infer_instance

theorem mask_certified : Certified maskRule := by decide +kernel

private theorem paidTree {P : ℕ → Prop} {V : ℕ → ℕ} {rule : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices rule V)
    {B a s j F : ℕ} {t : Tree} (pass : accepts (check rule) F t a s=true)
    (interval : ∀ y, 0<y → 38*y<V B → (P y ↔ P 1))
    (budget : F*(a+s*j)≤V B) (below : TriplingAgreementBelowWith V P B) : P (a+s*j) ↔ P 1 := by
  obtain ⟨ax,sx,k,path,physical,test⟩ := covers_tree t a s j pass
  rw [physical] at budget ⊢
  obtain ⟨y,pos,small,link⟩ := exit_sound hp price test k budget below
  exact link.trans (interval y pos (small.trans_le budget))

/-- Each positive-depth row at clock twelve, with both physical phases and all cofactors. -/
theorem positive {P : ℕ → Prop} {V : ℕ → ℕ} {rule : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices rule V)
    (cert : Certified rule) {d D u v : ℕ} (pos : 1≤d) (hd : d≤8) (hv : Odd v)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (physical : 3^D*u=1+2^12*v)
    (rank : 2^d*u≤V (2^d*u))
    (interval : ∀ n, 0<n → 38*n<V (2^d*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : (P u ↔ P 1) ∧ (P v ↔ P 1) := by
  let e := D-d
  have he : e=2 ∨ e=3 := by dsimp [e]; omega
  have hD : D=d+e := by dsimp [e];omega
  have ok := cert.1 ⟨d-1,by omega⟩ ⟨e-2,by omega⟩
  dsimp only at ok
  rw [show d-1+1=d by omega,show e-2+2=e by omega] at ok
  obtain ⟨_,small,r2,gcd2,r9,gcd9,seedShape,fee0,feeStep,lower,upper⟩ := ok
  let a := (row d e).seed
  have hbin : 3^(d+e)*u ≡ 3^(d+e)*a [MOD 2^(12+1)] := by
    change (3^(d+e)*u)%2^(12+1)=(3^(d+e)*a)%2^(12+1)
    rw [←hD,physical, hD, r2]
    obtain ⟨k,hk⟩ := hv
    have form : 1+2^12*v=(1+2^12)+2^(12+1)*k := by rw [hk,pow_succ];ring
    have large : 1<2^12 := by decide
    rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [pow_succ];omega)]
  have h9 : 2^d*u ≡ 2^d*a [MOD 9] := adm.trans r9.symm
  have congr := (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 9 (2^(12+1)) from (by decide : Nat.Coprime 9 2).pow_right _)).mp
      ⟨h9.cancel_left_of_coprime gcd9,hbin.cancel_left_of_coprime gcd2⟩
  change u%stride 12=a%stride 12 at congr
  rw [Nat.mod_eq_of_lt small] at congr
  let k := u/stride 12
  have origin : a+stride 12*k=u := by change (row d e).seed+stride 12*(u/stride 12)=u;rw [←congr];exact Nat.mod_add_div _ _
  have vOrigin : upperSeed 12 d e+upperStride d e*k=v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 12)
    apply Nat.add_left_cancel (n:=1)
    calc
      1+2^12*(upperSeed 12 d e+upperStride d e*k) =
          (1+2^12*upperSeed 12 d e)+(3^(d+e))*(stride 12*k) := by
            unfold upperStride stride;rw [pow_succ];ring
      _ = 3^(d+e)*(a+stride 12*k) := by rw [←seedShape];dsimp [a];ring
      _ = 1+2^12*v := by rw [origin,←hD,physical]
  have budget : upperFee 12 d e*(upperSeed 12 d e+upperStride d e*k)≤2^d*u := by
    rw [←origin]
    have h := Nat.add_le_add fee0 (Nat.mul_le_mul_right k feeStep)
    simpa only [Nat.mul_add,Nat.mul_assoc,a] using h
  have l := paidTree hp price (j:=k) lower interval (origin ▸ rank) below
  have r := paidTree hp price (j:=k) upper interval (budget.trans rank) below
  exact ⟨by change P (a+stride 12*k) ↔ P 1 at l; rwa [origin] at l,
    by rwa [vOrigin] at r⟩

/-- On the whole depth-zero third phase, a threefold budget pays both
labels. The single comparison gate is 50563 + 62208k. -/
theorem zero {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices r V) (cert : Certified r)
    {B v : ℕ} (adm : B%9=1) (odd : Odd v) (shape : 27*B=1+4096*v)
    (room : 3*B≤V B) (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P B) : (P B ↔ P 1) ∧ (P v ↔ P 1) := by
  have ov := Nat.odd_iff.mp odd
  let k := B/73728
  have form : B=59923+73728*k := by dsimp [k];omega
  have budget : 3*(59923+73728*k)≤V B := by rw [←form];exact room
  obtain ⟨y,hy,fee,join⟩ := exit_sound hp prices cert.2 k budget below
  rw [←form] at join fee
  exact ⟨join.trans (interval _ hy (fee.trans_le room)),interval v odd.pos (by omega)⟩

/-- Under the committed rank the only required clock-twelve comparison has depth zero. -/
theorem collatz_of_zero_and_lower {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v, 0<b → b%9=1 → b%4≠1 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤12 → (g=12 → d=0) →
      (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (rank base) ReachesOne b → (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (positiveInput : 0<n) : ReachesOne n := by
  apply TriplingAffinePriceReduction.collatz_of_short_profiles hb _ n positiveInput
  intro b d u g v pos adm off depth pr clock seven below
  by_cases use12 : 1≤d ∧ g=12
  · obtain ⟨p,rfl⟩ := use12
    rw [pr.base] at adm below
    have room := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (bounds hb _).1)
    obtain ⟨lhs,rhs⟩ := positive reachesStep (prices hb) mask_certified p (by omega) pr.odd_v
      (phase d u) adm pr.upper room (fun _ hy fee => initial_interval reachesStep (prices hb) below hy fee) below
    exact lhs.trans rhs.symm
  exact low b d u g v pos adm off depth pr clock (by omega) seven below

#print axioms mask_certified
#print axioms positive
#print axioms zero
#print axioms collatz_of_zero_and_lower
end CollatzConjecture.TriplingAffineClockTwelve
