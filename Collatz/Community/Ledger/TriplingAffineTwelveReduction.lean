import Collatz.Community.Ledger.TriplingAffineClockTransport
import Collatz.Community.Ledger.TriplingClockTwelvePriceBank
import Collatz.Community.Ledger.TriplingClockThirteenPriceTransfer

namespace CollatzConjecture.TriplingAffineTwelveReduction
open TriplingAffinePriceBank
set_option maxHeartbeats 1200000
open private from_shallow reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction

private theorem large {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (interval : ∀ {b n}, TriplingAgreementBelowWith V P b → 0<n → 38*n<V b → (P n ↔ P 1))
    {b : ℕ} (pos : 0<b) (budget : 152*b≤V b) (below : TriplingAgreementBelowWith V P b) :
    P b ↔ P (9*b-1) := by
  have low := interval below pos (show 38*b<V b by omega)
  have high := interval below (show 0<4*b-1 by omega) (show 38*(4*b-1)<V b by omega)
  have odd₁ : ¬Even (4*b-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff];omega
  have odd₂ : ¬Even (6*b-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff];omega
  have s : shortcutStep (4*b-1)=6*b-1 := by rw [shortcutStep,ite_eq_right odd₁];omega
  have t : shortcutStep (6*b-1)=9*b-1 := by rw [shortcutStep,ite_eq_right odd₂];omega
  have left := hp (4*b-1)
  have right := hp (6*b-1)
  rw [s] at left
  rw [t] at right
  exact low.trans (high.symm.trans (left.trans right))

private theorem twelve_residue {u v : ℕ} (adm : u%9=1) (odd : Odd v)
    (shape : 27*u=1+4096*v) : u%73728=59923 := by
  have bin : 27*u ≡ 27*59923 [MOD 8192] := by
    obtain ⟨k,hk⟩ := odd
    have form : 27*u=4097+8192*k := by omega
    change (27*u)%8192=(27*59923)%8192
    rw [form,Nat.add_mul_mod_self_left]
  have ter : u ≡ 59923 [MOD 9] := adm
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 8192)).mp
    ⟨ter,bin.cancel_left_of_coprime (by decide)⟩

private theorem dispatch {V : ℕ → ℕ} {r : Rule} (price : Prices r V)
    (rates : TriplingAffineClockTransport.Certified r)
    (interval : ∀ {b n}, TriplingAgreementBelowWith V ReachesOne b → 0<n → 38*n<V b →
      (ReachesOne n ↔ ReachesOne 1)) (base : ∀ b, b≤V b)
    (marked : ∀ b, mask b ∨ b%512=192 → 152*b≤V b)
    (quarter : ∀ b,b%512=384 → 4*b≤V b)
    (twelve : ∀ {d D u v : ℕ},Odd v → (2^d*u)%9=1 → (D=d+2 ∨ D=d+3) →
      3^D*u=1+2^12*v → TriplingAgreementBelowWith V ReachesOne (2^d*u) →
      (ReachesOne (2^d*u) ↔ ReachesOne (9*(2^d*u)-1)))
    (thirteen : ∀ {b v},b%9=1 → Odd v → 3^3*b=1+2^13*v →
      TriplingAgreementBelowWith V ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤11 → (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith V ReachesOne b → (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply from_shallow (W:=V) _ _ n pos
  · intro b pos deep below
    have div : 256∣b := (by decide : 256∣512).trans deep
    exact large reachesStep interval pos (marked _ (Or.inl (Or.inl (Nat.mod_eq_zero_of_dvd div)))) below
  · intro b d u g v pos adm hd pr below
    obtain rfl : b=2^d*u := pr.base
    let B := 2^d*u
    by_cases selected : mask B ∨ B%512=192
    · exact large reachesStep interval pos (marked _ selected) below
    have off : B%4≠1 := fun h => selected (Or.inl (Or.inr (Or.inr h)))
    have narrow : B%512≠192 := fun h => selected (Or.inr h)
    have depth : d≤7 := by
      by_contra! big
      apply selected
      apply Or.inl (Or.inl ?_)
      exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 big).trans (dvd_mul_right _ _))
    have ph := phase d u
    have regular : 1≤d ∨ triplingFiniteUpperPhase d u=3 := by
      by_cases hd' : 1≤d
      · exact Or.inl hd'
      · obtain rfl : d=0 := by omega
        have off' : u%4≠1 := by simpa only [B,pow_zero,one_mul] using off
        exact Or.inr (by simp [triplingFiniteUpperPhase,off'])
    have isSeven (eq7 : d=7) : triplingFiniteUpperPhase d u=9 := by
      subst d
      by_contra no
      have p10 : triplingFiniteUpperPhase 7 u=10 := by clear * -ph no; omega
      have upper := pr.upper
      rw [p10,show g=2+(g-2) by have hg := pr.halving_ge; clear * -hg; omega,pow_add,Nat.mul_assoc] at upper
      change 59049*u=1+4*(2^(g-2)*v) at upper
      exact selected (Or.inl (Or.inr (Or.inl (show 128*u%512=128 by clear * -upper; omega))))
    by_cases seven : d=7 ∧ 8≤g
    · obtain ⟨rfl,cap⟩ := seven
      have upper : 3^9*u=1+2^g*v := (isSeven rfl) ▸ pr.upper
      have class7 : 128*u%512=384 := by
        rw [show g=2+(g-2) by clear * -cap; omega,pow_add,Nat.mul_assoc] at upper
        change 19683*u=1+4*(2^(g-2)*v) at upper
        clear * -upper; omega
      have room : 512*u≤V (2^7*u) := (show 512*u≤4*(2^7*u) by omega).trans (quarter _ class7)
      exact (triplingFiniteUpper_comparison reachesStep pr).mpr
        (TriplingAffineClockTransport.seven reachesStep price rates cap adm upper room
          (fun _ p fee => interval below p fee) below)
    by_cases high : 22≤g
    · exact TriplingAffineClockTransport.high reachesStep price rates high hd pr.odd_v adm
        (by clear * -regular; omega) ph pr.upper (base _) (fun _ p fee => interval below p fee) below
    by_cases zero13 : d=0 ∧ g=13
    · obtain ⟨rfl,rfl⟩ := zero13
      have p3 : triplingFiniteUpperPhase 0 u=3 := by clear * -regular; omega
      simp only [pow_zero,one_mul] at adm below ⊢
      exact thirteen adm pr.odd_v (p3 ▸ pr.upper) below
    by_cases g12 : g=12
    · subst g
      exact twelve pr.odd_v adm ph pr.upper below
    apply (triplingFiniteUpper_comparison reachesStep pr).mpr
    by_cases mid : 13≤g
    · obtain ⟨a,c⟩ := TriplingAffineClockTransport.middle reachesStep price rates hd mid
        (by clear * -high; omega) pr.odd_v (by clear * -mid zero13; omega) regular ph adm pr.upper (base _)
        (fun _ p fee => interval below p fee) below
      exact a.trans c.symm
    exact low _ d u g v pos adm off narrow depth pr (by omega)
      (fun h => ⟨isSeven h,by omega⟩) below

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem transport : TriplingAffineClockTransport.Certified TriplingClockTwelvePriceBank.rule := by
  refine ⟨?_,TriplingClockTwelvePriceBank.high_words,?_⟩ <;> decide +kernel

set_option maxRecDepth 20000 in
private theorem clock_twelve : TriplingAffineClockTwelve.Certified TriplingClockTwelvePriceBank.rule := by
  decide +kernel

private theorem masked (base : ℕ → ℕ) (b : ℕ) (selected : mask b) :
    152*b≤TriplingClockTwelvePriceBank.rank base b :=
  (show 152*b≤TriplingAffinePriceBank.rank base b by simp [TriplingAffinePriceBank.rank,selected]).trans
    (TriplingClockTwelvePriceBank.extends_rank base b)

open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

/-- The full physical twelfth clock at the amended rank, for both phases,
every depth, and every shortcut-invariant predicate. -/
theorem clock_twelve_agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^12*v)
    (below : TriplingAgreementBelowWith (TriplingClockTwelvePriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have prices := TriplingClockTwelvePriceBank.prices hb
  have interval {b n : ℕ} (paid : TriplingAgreementBelowWith (TriplingClockTwelvePriceBank.rank base) P b)
      (pos : 0<n) (fee : 38*n<TriplingClockTwelvePriceBank.rank base b) : P n ↔ P 1 :=
    TriplingClockTwelvePriceBank.initial_interval hp prices paid pos fee
  have pos : 0<u := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at shape; omega
  by_cases mark : mask (2^d*u)
  · exact large hp interval (by positivity) (masked base _ mark) below
  have depth : d≤7 := by
    by_contra! hi
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hi).trans (dvd_mul_right _ _))))
  have ends : (P u ↔ P 1) ∧ (P v ↔ P 1) := by
    by_cases positive : 1≤d
    · have raw := (extendedTriplingWeight_ge (2^d*u)).trans
        ((hb.1 _).trans (TriplingClockTwelvePriceBank.bounds hb _).1)
      exact TriplingAffineClockTwelve.positive hp prices clock_twelve positive
        (by omega) odd ph adm shape raw (fun _ pn fee => interval below pn fee) below
    obtain rfl : d=0 := by omega
    simp only [pow_zero,one_mul] at mark adm below
    have three : D=3 := by
      by_contra no
      have two : D=2 := by clear * -ph no; omega
      rw [two] at shape
      exact mark (Or.inr (Or.inr (show u%4=1 by change 9*u=1+4096*v at shape;clear * -shape;omega)))
    have h : 27*u=1+4096*v := by rw [three] at shape; exact shape
    exact TriplingAffineClockTwelve.zero hp prices clock_twelve adm odd h
      (TriplingClockTwelvePriceBank.clock_twelve_budget base (twelve_residue adm odd h))
      (fun _ pn fee => interval below pn fee) below
  exact (labels hp (shortcutFork_halvings d u)).trans
    (ends.1.trans (ends.2.symm.trans (triplingUpperHalving_upperLabel hp pos (by decide : 2≤12) ph shape).symm))

/-- For the rank that raises the full clock-twelve zero-depth progression
and residue 192 modulo 512, only clocks two through eleven require a
cofactor comparison. At depth seven the remaining phase is nine and the
remaining clocks are at most seven. -/
theorem collatz_of_clocks_to_eleven {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤11 → (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (TriplingClockTwelvePriceBank.rank base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have price := TriplingClockTwelvePriceBank.prices hb
  apply dispatch price transport (TriplingClockTwelvePriceBank.initial_interval reachesStep price)
    (fun b => (extendedTriplingWeight_ge b).trans ((hb.1 b).trans (TriplingClockTwelvePriceBank.bounds hb b).1))
    _ _ (clock_twelve_agreement reachesStep hb)
    (TriplingClockThirteenPriceTransfer.physical reachesStep hb) low n pos
  · intro b selected
    rcases selected with old|extra
    · exact masked base b old
    · exact TriplingClockTwelvePriceBank.residue192_budget base extra
  · intro b residue
    apply le_trans _ (TriplingClockTwelvePriceBank.extends_rank base b)
    unfold TriplingAffinePriceBank.rank
    split
    · exact (Nat.mul_le_mul_right b (by decide : 4≤152)).trans (le_max_right ..)
    · rw [ite_eq_left (Or.inr residue)]
      exact le_max_right ..

#print axioms clock_twelve_agreement
#print axioms collatz_of_clocks_to_eleven
end CollatzConjecture.TriplingAffineTwelveReduction
