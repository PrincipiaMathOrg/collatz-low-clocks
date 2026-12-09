-- Source by @kolpakovalexander (findings note n-7fbff9e226). Changed only: two imports and one `open` added so that `interval_route_sound_of_budget` resolves.
import Collatz.Community.Ledger.TriplingClockThirteenSingleGateBands
import Collatz.Community.Ledger.TriplingOriginalBudgetBridge
import Collatz.Community.Ledger.TriplingInitialInterval38

/-! Remove both ternary price exceptions from selected single-gate bands.
The small comparison from the original route is used whenever its weight is
light. Each exceptional parameter class has a separately checked route under
the same original-parent budget. -/
namespace CollatzConjecture.TriplingClockThirteenFilledBands
open Function TriplingAffineRoute TriplingClockThirteenSingleGateBands
open TriplingOriginalBudgetBridge

structure Repair where
  atIndex : ℕ
  factor : ℕ
  word : String

structure Filled where
  original : Fin 86
  phase : ℕ
  first : Repair
  second : Repair

private def digits (w : String) := w.toList.map (fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)

private def allowed (δ f : ℕ) : Prop :=
  (δ=2 ∧ (f=4 ∨ f=8)) ∨ (δ=3 ∧ (f=2 ∨ f=4))
private instance (δ f : ℕ) : Decidable (allowed δ f) := by unfold allowed;infer_instance

private def step (r : Entry) := 262144*r.modulus
private def indexPeriod (r : Entry) := 4782969/(Nat.gcd 4782969 r.child.stride)
private def seed (r : Entry) (p : Repair) := r.seed+step r*p.atIndex
private def period (r : Entry) := step r*indexPeriod r
private def siteSeed (r : Entry) (p : Repair) := seed r p/p.factor-1
private def siteStride (r : Entry) (p : Repair) := period r/p.factor

private def Repair.Valid (p : Repair) (r : Entry) (δ charge : ℕ) : Prop :=
  p.atIndex< indexPeriod r ∧ r.child.value p.atIndex%4782969=charge ∧ allowed δ p.factor ∧
  0<p.factor ∧ 0<seed r p/p.factor ∧ p.factor*(seed r p/p.factor)=seed r p ∧
  p.factor*(period r/p.factor)=period r ∧
  checkIntervalRoute (siteSeed r p) (siteStride r p) p.factor 38 (digits p.word)=true
private instance (p : Repair) (r : Entry) (δ c : ℕ) : Decidable (p.Valid r δ c) := by
  unfold Repair.Valid;infer_instance

def Filled.Valid (z : Filled) : Prop :=
  let r := entry z.original
  0<r.modulus ∧ r.seed<step r ∧ r.seed%262144=0 ∧ r.seed%r.modulus=r.residue ∧
  Nat.gcd 262144 r.modulus=1 ∧ allowed z.phase r.factor ∧
  z.first.Valid r z.phase 1 ∧ z.second.Valid r z.phase 4782952
instance (z : Filled) : Decidable z.Valid := by unfold Filled.Valid;infer_instance

private theorem strip {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (e u : ℕ) : P (2^e*u) ↔ P u := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

private theorem sourceLabels {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B d δ f u v : ℕ} (depth : 18≤d) (base : B=2^d*u) (hu : 0<u)
    (physical : 3^(d+δ)*u=1+2^13*v) (odd : Odd v)
    (phase : (δ=2 ∧ (f=4 ∨ f=8)) ∨ (δ=3 ∧ (f=2 ∨ f=4))) :
    P (9*B-1) ↔ P (B/f-1) := by
  have actual : d+δ=d+2 ∨ d+δ=d+3 := by rcases phase with h|h <;> omega
  have top := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) actual physical
  rw [←base] at top
  have key {s p : ℕ} (small : s≤d) (two : f=2^s) (ex : d-s+p=d+δ) (offset : p=4 ∨ p=5) :
      P (B/f-1) ↔ P v := by
    have fact : B=2^s*(2^(d-s)*u) := by rw [base,←Nat.mul_assoc,←pow_add,show s+(d-s)=d by omega]
    have z : B/f=2^(d-s)*u := by rw [two,fact,Nat.mul_div_cancel_left _ (by positivity)]
    rw [z]
    rw [←ex] at physical
    rcases offset with rfl|rfl
    · exact TriplingClockThirteenPhaseThreeBand.triplingClockThirteenFourDonorLabel hp hu odd physical
    · exact TriplingClockThirteenPhaseTwoBand.triplingClockThirteenFiveDonorLabel hp hu odd physical
  apply top.trans
  apply Iff.symm
  rcases phase with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact key (s:=2) (p:=4) (by omega) rfl (by omega) (.inl rfl)
  · exact key (s:=3) (p:=5) (by omega) rfl (by omega) (.inr rfl)
  · exact key (s:=1) (p:=4) (by omega) rfl (by omega) (.inl rfl)
  · exact key (s:=2) (p:=5) (by omega) rfl (by omega) (.inr rfl)


private theorem repaired {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B d δ u v k charge : ℕ} {p : Repair} {r : Entry}
    (depth : 18≤d) (base : B=2^d*u) (hu : 0<u)
    (physical : 3^(d+δ)*u=1+2^13*v) (odd : Odd v) (valid : p.Valid r δ charge)
    (coord : r.seed+step r*k=B) (hit : r.child.value k%4782969=charge)
    (below : TriplingAgreementBelowWith W P B) : P (9*B-1) ↔ P 1 := by
  obtain ⟨small,test,phase,fpos,zpos,zbase,zstep,pass⟩ := valid
  have eq : r.child.seed+r.child.stride*k ≡ r.child.seed+r.child.stride*p.atIndex [MOD 4782969] :=
    hit.trans test.symm
  have mod := Nat.ModEq.cancel_left_div_gcd (by decide : 0<4782969)
    (Nat.ModEq.add_left_cancel' r.child.seed eq)
  change k%indexPeriod r=p.atIndex%indexPeriod r at mod
  rw [Nat.mod_eq_of_lt small] at mod
  let j := k/indexPeriod r
  have rep : p.atIndex+indexPeriod r*j=k := by dsimp only [j];rw [←mod,Nat.mod_add_div]
  have bnew : seed r p+period r*j=B := by
    dsimp only [seed,period]
    rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,rep,coord]
  have qcoord : p.factor*(seed r p/p.factor+siteStride r p*j)=B := by
    dsimp only [siteStride]
    rw [Nat.mul_add,←Nat.mul_assoc,zbase,zstep,bnew]
  have val : siteSeed r p+siteStride r p*j=B/p.factor-1 := by
    have eq' : seed r p/p.factor+siteStride r p*j=B/p.factor := by
      rw [←qcoord,Nat.mul_div_cancel_left _ fpos]
    dsimp only [siteSeed]
    clear * - eq' zpos;omega
  have cap : p.factor*(siteSeed r p+siteStride r p*j)≤B := by
    rw [val,←qcoord,Nat.mul_div_cancel_left _ fpos]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  obtain ⟨y,yp,fee,route⟩ := TriplingOriginalBudgetBridge.interval_route_sound_of_budget hp hw pass j (cap.trans rank) below
  have pay := TriplingInitialInterval38.initial_interval hp hw below yp (fee.trans_le (cap.trans rank))
  rw [val] at route
  exact (sourceLabels hp depth base hu physical odd phase).trans (route.trans pay)

/-- A validated pair of exception repairs removes the ternary budget guard
from its entire original band. -/
theorem wholeBand {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {z : Filled} (valid : z.Valid)
    {B d u v : ℕ} (depth : 18≤d) (base : B=2^d*u)
    (physical : 3^(d+z.phase)*u=1+2^13*v) (odd : Odd v)
    (band : B%(entry z.original).modulus=(entry z.original).residue)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  let r := entry z.original
  obtain ⟨mp,sm,bin,ter,cp,phase,first,second⟩ := valid
  have hu : 0<u := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at physical;omega
  have twos : B%262144=0 := by
    have rel : B=262144*(2^(d-18)*u) := by
      rw [base]
      nth_rw 1 [show d=18+(d-18) by omega]
      rw [pow_add];ring
    rw [rel,Nat.mul_mod_right]
  have eq2 : B ≡ r.seed [MOD 262144] := twos.trans bin.symm
  have eq3 : B ≡ r.seed [MOD r.modulus] := band.trans ter.symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨eq2,eq3⟩
  change B%step r = r.seed%step r at both
  rw [Nat.mod_eq_of_lt sm] at both
  let k := B/step r
  have coord : r.seed+step r*k=B := by dsimp only [k];rw [←both,Nat.mod_add_div]
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have small : 38*u<B := by
    rw [base];exact Nat.mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by decide : 38<2^18) (Nat.pow_le_pow_right (by decide) depth)) hu
  have lo := TriplingInitialInterval38.initial_interval hp hw below hu (small.trans_le rank)
  have low : P B ↔ P 1 := by rw [base];exact (strip hp d u).trans lo
  by_cases one : r.child.value k%4782969=1
  · exact low.trans (repaired hp hw depth base hu physical odd first coord one below).symm
  by_cases minus : r.child.value k%4782969=4782952
  · exact low.trans (repaired hp hw depth base hu physical odd second coord minus below).symm
  exact originalAgreement hp hw depth base physical odd ⟨z.original,band,phase,one,minus⟩ below

private def band19Phase2 : Filled := ⟨2,2,⟨411326,8,"DDDDDIIDDDIIDIRHOHHHOHOHOHHHHOOHHOOHOHOHOHOH"⟩,⟨73501,4,"ODDIDDDDDIIDDIIDIDIIIIIRHHHHHOHOOHOOHOOHOOHOOHOOOOHOHHOHHHOHO"⟩⟩
set_option maxHeartbeats 3000000 in
private theorem band19Phase2Valid : band19Phase2.Valid := by decide +kernel
theorem entire19Phase2 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B d u v : ℕ} (depth : 18≤d) (base : B=2^d*u)
    (physical : 3^(d+2)*u=1+2^13*v) (odd : Odd v) (band : B%243=19)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) :=
  wholeBand hp hw band19Phase2Valid depth base physical odd band below

#print axioms entire19Phase2
private def band136Phase3 : Filled := ⟨4,3,⟨355862,4,"OODDDDIDIIDIRHOHHHHOHHOHOOHOHOHOHOHOH"⟩,⟨18037,2,"DIDDDDDDIIIDIIDIIDIIIRHHHOHHOHOOHOOHOOHOOOHOHOOOOHOHHOHHHOHO"⟩⟩
set_option maxHeartbeats 3000000 in
private theorem band136Phase3Valid : band136Phase3.Valid := by decide +kernel
theorem entire136Phase3 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B d u v : ℕ} (depth : 18≤d) (base : B=2^d*u)
    (physical : 3^(d+3)*u=1+2^13*v) (odd : Odd v) (band : B%243=136)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) :=
  wholeBand hp hw band136Phase3Valid depth base physical odd band below

#print axioms entire136Phase3
private def band136Phase2 : Filled := ⟨5,2,⟨355862,4,"OODDDDIDIIDIRHOHHHHOHHOHOOHOHOHOHOHOH"⟩,⟨452670,4,"ODGOHHIDIIDDDIRHORHOHHOHOOHOHOHOHOHOH"⟩⟩
set_option maxHeartbeats 3000000 in
private theorem band136Phase2Valid : band136Phase2.Valid := by decide +kernel
theorem entire136Phase2 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B d u v : ℕ} (depth : 18≤d) (base : B=2^d*u)
    (physical : 3^(d+2)*u=1+2^13*v) (odd : Odd v) (band : B%243=136)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) :=
  wholeBand hp hw band136Phase2Valid depth base physical odd band below

#print axioms entire136Phase2
#print axioms wholeBand
end CollatzConjecture.TriplingClockThirteenFilledBands
