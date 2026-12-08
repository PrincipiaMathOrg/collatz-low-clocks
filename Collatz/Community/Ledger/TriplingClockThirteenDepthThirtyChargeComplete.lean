import Collatz.Community.Ledger.TriplingClockThirteenHundredAdaptiveThirty
import Collatz.Community.Ledger.TriplingClockFourCofactors

namespace CollatzConjecture.TriplingClockThirteenDepthThirtyChargeComplete
open Function TriplingClockThirteenHundredAdaptiveThirty
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

private theorem label {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {x y r : ℕ} (eqn : shortcutStep^[r] x=y) : P x ↔ P y := by
  subst y
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

/-- Once the positive head has twenty factors of two, its ordinary orbit
enters the paid initial interval at the original physical parent. -/
private theorem positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (tail : 2^20 ∣ head j)
    (below : TriplingAgreementBelowWith W P (parent j)) : P (head j+2) ↔ P 1 := by
  obtain ⟨m,hm⟩ := tail
  have form : head j+2=2+2^20*m := by omega
  have step : shortcutStep^[20] (head j+2)=2+3^10*m := by
    rw [form,shortcutIterate_add_pow,
      show shortcutStep^[20] 2=2 by decide,
      show shortcutSlope 20 2=3^10 by decide]
  have price : 38*(2+3^10*m)<parent j := by
    have ratio : 16*head j ≤ 7*parent j := by
      change 16*(523938358771670766123+984770902183611232881*j) ≤ 7*(1208721165976009179136+2271857773302207479808*j)
      rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right j (by decide))
    have mp : 0 < m := by
      have pos : 0 < head j := by unfold head;omega
      rw [hm] at pos
      clear * - pos
      norm_num1 at pos
      omega
    rw [hm] at ratio
    generalize parent j=b at ratio ⊢
    clear * - ratio mp
    norm_num1 at ratio ⊢
    omega
  exact (label hp step).trans (TriplingInitialInterval38.initial_interval hp hw below
    (by omega) (price.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

private structure Row where
  seed : ℕ
  offset : ℕ
  route : String
  deriving Inhabited

private def rows : Array Row := #[
  ⟨2,2,"OOIIIDIDDIRHOOOOOOHDIIIIIIDDIDIDDIDIIIIIIIIII"⟩,
  ⟨3,2,"HHHDDDIDIDDIRHOOOOOHOOIIDIIIIIDDIDIDDIDIIIIIIIIII"⟩,
  ⟨9,2,"HOOHDIIDIDIDDIRHOOOOOHHOOIIIDIIIII"⟩,
  ⟨29,8,"HHHHH"⟩,
  ⟨53,8,"HHHOOHDIIDIDIIIII"⟩,
  ⟨5,8,"HHHOHHOI"⟩,
  ⟨229,8,"HHHOHOOOIIIDIDIDIIIII"⟩,
  ⟨293,8,"HHHOHOHHH"⟩,
  ⟨165,8,"HHHOHOHOOHDIIDIDIDIDIIIII"⟩,
  ⟨421,2,"HOHOHOHOHHH"⟩,
  ⟨4005,8,"HHHOHOHOHOOOIII"⟩,
  ⟨5029,2,"HOHOHOHOHOHHOI"⟩,
  ⟨11173,8,"HHHOHOHOHOHOOH"⟩,
  ⟨31653,2,"HOHOHOHOHOHOHHH"⟩,
  ⟨56229,8,"HHHOHOHOHOHOHOOOII"⟩,
  ⟨72613,2,"HOHOHOHOHOHOHOHHO"⟩,
  ⟨170917,8,"HHHOHOHOHOHOHOHOOH"⟩,
  ⟨498597,2,"HOHOHOHOHOHOHOHOHHH"⟩,
  ⟨891813,2,"HOHOHOHOHOHOHOHOHOOH"⟩,
  ⟨105381,2,"HOHOHOHOHOHOHOHOHOHHO"⟩
]
private def row (h : Fin 20) := rows[h.val]!
private def period (h : Fin 20) := 2^h.val*4
private def parentForm (a : Row) (h : Fin 20) : TriplingClockFourCofactors.Form :=
  (parent a.seed,2271857773302207479808*period h)
private def startForm (a : Row) (h : Fin 20) : TriplingClockFourCofactors.Form :=
  (head a.seed+a.offset,984770902183611232881*period h)
private def word (a : Row) := a.route.toList.map fun c => match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def valid (h : Fin 20) : Prop := let a := row h
  a.seed < period h ∧ (a.offset=2 ∨ a.offset=8) ∧
  Nat.gcd (period h) (3^h.val*984770902183611232881)=1 ∧
  3^h.val*head a.seed ≡ 2^h.val [MOD period h] ∧
  TriplingClockFourCofactors.checkRelativeRoute (parentForm a h) (startForm a h) 38 (word a)=true
private instance (h : Fin 20) : Decidable (valid h) := by unfold valid;infer_instance
private theorem checked : ∀ h : Fin 20, valid h := by decide +kernel

private theorem finitePaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (parent j))
    (h : Fin 20) {w : ℕ} (shape : head j=2^h.val*w) (phase : (3^h.val*w)%4=1) :
    P (head j+2) ↔ P 1 := by
  let a := row h
  obtain ⟨small,choice,coprime,reference,route⟩ := checked h
  have pw : 3^h.val*w ≡ 1 [MOD 4] := phase
  have actual : 3^h.val*head j ≡ 2^h.val [MOD period h] := by
    rw [shape,show 3^h.val*(2^h.val*w)=2^h.val*(3^h.val*w) by ring]
    simpa only [period,Nat.mul_one] using pw.mul_left' (2^h.val)
  have eq : 3^h.val*head j ≡ 3^h.val*head a.seed [MOD period h] := actual.trans reference.symm
  unfold head at eq
  simp only [Nat.mul_add,←Nat.mul_assoc] at eq
  have same := Nat.ModEq.cancel_left_of_coprime coprime (Nat.ModEq.add_left_cancel' _ eq)
  have rem : j%period h=a.seed := Eq.trans same (Nat.mod_eq_of_lt small)
  let t := j/period h
  have expr : j=a.seed+period h*t := by rw [←rem];exact (Nat.mod_add_div ..).symm
  have b : TriplingClockFourCofactors.value (parentForm a h) t=parent j := by
    change 1208721165976009179136+2271857773302207479808*a.seed+
      2271857773302207479808*period h*t = 1208721165976009179136+2271857773302207479808*j
    rw [expr];ring
  have x : TriplingClockFourCofactors.value (startForm a h) t=head j+a.offset := by
    unfold TriplingClockFourCofactors.value startForm head;dsimp only;rw [expr];ring
  obtain ⟨y,pos,cost,hit⟩ := TriplingClockFourCofactors.relative_route_sound hp hw
    (parent:=parentForm a h) (start:=startForm a h) (fee:=38) (w:=word a) route t (by rwa [b])
  rw [b] at cost;rw [x] at hit
  have paid := hit.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (cost.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  rcases choice with c|c
  · simpa only [show a.offset=2 from c] using paid
  · rw [show a.offset=8 from c] at paid
    exact (adaptiveEndpoints hp hw j below).2.2.2.2.1.trans paid

/-- The whole depth-thirty charge progression, with the original comparison budget. -/
theorem triplingClockThirteenDepthThirtyChargeEveryParent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (parent j)) :
    P (parent j) ↔ P (9*parent j-1) := by
  obtain ⟨h,w,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (show head j≠0 by unfold head;omega)
  by_cases high : 20≤h
  · exact adaptiveOfOtherHead hp hw j below (positiveTail hp hw j
      (shape ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 high) w) below)
  by_cases good : (3^h*w)%4=3
  · exact adaptiveLeftPhase hp hw j below shape odd good
  have ow : (3^h*w)%2=1 := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul odd)
  exact adaptiveOfOtherHead hp hw j below (finitePaid hp hw j below ⟨h,by omega⟩ shape (by dsimp only;omega))

private theorem depthThirtyPhysicalCoordinate {B u v : ℕ} (base : B=2^30*u)
    (physical : 3^32*u=1+2^13*v) (odd : Odd v) (ray : B%129140163=48427570) :
    B=1208721165976009179136+2271857773302207479808*(B/2271857773302207479808) := by
  have eq : 3^32*u ≡ 3^32*8577 [MOD 16384] := by
    change (3^32*u)%16384=8193
    rw [physical]
    obtain ⟨t,ht⟩ := odd
    clear * - ht;omega
  have ue := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 (3^32)) eq
  have binary : B ≡ 1208721165976009179136 [MOD 17592186044416] := by
    rw [base]
    exact (ue.mul_left' (2^30)).trans (by decide)
  have trit : B ≡ 1208721165976009179136 [MOD 129140163] := ray
  have comb := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 17592186044416 129140163)).mp ⟨binary,trit⟩
  change B%2271857773302207479808=1208721165976009179136 at comb
  change B=1208721165976009179136+2271857773302207479808*(B/2271857773302207479808)
  rw [←comb,Nat.mod_add_div]

/-- On the physical (d,D,g)=(30,32,13) ray with the specified charge, every
odd upper cofactor is included. -/
theorem triplingClockThirteenDepthThirtyPhysicalChargeComplete {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B u v : ℕ} (base : B=2^30*u) (physical : 3^32*u=1+2^13*v) (odd : Odd v)
    (charge : B%129140163=48427570) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  let j := B/2271857773302207479808
  have eq : B=parent j := depthThirtyPhysicalCoordinate base physical odd charge
  rw [eq] at below ⊢
  exact triplingClockThirteenDepthThirtyChargeEveryParent hp hw j below

#print axioms triplingClockThirteenDepthThirtyChargeEveryParent
#print axioms triplingClockThirteenDepthThirtyPhysicalChargeComplete
end CollatzConjecture.TriplingClockThirteenDepthThirtyChargeComplete
