import Collatz.Community.Ledger.ExpandingPeriodThreeMeetings
import Collatz.Community.Ledger.RankedTowerClockMeetings

/-! At every positive binary grade and every lap count there are arbitrarily
many distinct physical prices, in one common interval of a sufficiently large
budget, with exact first synchronized period-three meetings. -/
namespace CollatzConjecture.ExpandingPeriodThreePlacement
open Function ExpandingPeriodThreeMeetings

set_option maxHeartbeats 500000
open PhysicalBinaryRank (EarlierSparse threeCap threeDen threeCovered Tower)
open SameCofactorTowerGap (Gap)
open AdjacentTowerPayments (Funded UpperUnpaid)

private abbrev scale (m : ℕ) : ℕ := 2^(15+3*m)

private theorem address (s m v : ℕ) (positive : 0<v) :
    ∃ r : ℕ, ∀ w : ℕ, w ≡ r [MOD 2^(3*m+21)] →
      ∃ u : ℕ, 0<u ∧ 3^(s+2)*w+111 = scale m*u ∧ u ≡ v [MOD 16] := by
  let A := 3^(s+2)
  let M := scale m*16
  let b := scale m*v-111
  have Mpow : M=2^(19+3*m) := by
    dsimp only [M,scale]
    rw [show 19+3*m=(15+3*m)+4 by omega,pow_add (2:ℕ) (15+3*m) 4]
    rfl
  have cop : A.Coprime M := by
    rw [Mpow]
    exact (by decide : Nat.Coprime 3 2).pow _ _
  let z := Nat.chineseRemainder cop 0 b
  obtain ⟨r, hr⟩ := Nat.modEq_zero_iff_dvd.mp z.prop.1
  change z.val=A*r at hr
  have fixed : A*r ≡ b [MOD M] := by
    rw [←hr]; exact z.prop.2
  have enough : 111  ≤  scale m*v := by
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 7 ≤ 15+3*m by omega)
    change 128 ≤ scale m at h
    exact (by omega : 111 ≤ scale m).trans (Nat.le_mul_of_pos_right _ positive)
  have add : b+111=scale m*v := Nat.sub_add_cancel enough
  refine ⟨r, ?_⟩
  intro w same
  have wd : w ≡ r [MOD M] := same.of_dvd (by rw [Mpow]; exact pow_dvd_pow 2 (by omega))
  have congr : A*w+111 ≡ scale m*v [MOD M] := by
    rw [←add]
    exact ((wd.mul_left A).trans fixed).add_right 111
  have d : scale m ∣ A*w+111 := Nat.modEq_zero_iff_dvd.mp
    ((congr.of_dvd (dvd_mul_right (scale m) 16)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (scale m) v)))
  obtain ⟨u,hu⟩ := d
  have pos : 0<u := by
    by_contra! h
    have : u=0 := by omega
    rw [this,Nat.mul_zero] at hu
    omega
  have uc : u ≡ v [MOD 16] := by
    apply Nat.ModEq.mul_left_cancel' (show scale m ≠ 0 by dsimp [scale]; positivity)
    change A*w+111 ≡ scale m*v [MOD M] at congr
    rw [←hu]
    exact congr
  exact ⟨u,pos,hu,uc⟩

/-- The full original price tests and the two exact ordinary meetings. -/
structure Paid (B s m w : ℕ) : Prop where
  ternary : w%3=1
  odd : Odd w
  crest : (3^(s+2)*w)%16=1
  near : (3^s*w)%4=1
  band_lo : B<8*(2^s*w)
  band_hi : 4*(2^s*w) ≤ B
  sparse_price : 2*(2^s*w) ≤ B
  three_price : threeDen B*(2^s*w) ≤ threeCap B
  sparse_open : ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w))
  three_open : ¬threeCovered B (2^s*w)
  misses_wall : ¬2^(4*s+13) ∣ 3^(s+4)*w-1
  sparse_unpaid : UpperUnpaid (fun n => 196609*n ≤ B) s w
  three_unpaid : UpperUnpaid (fun n => 1024*n<B) s w
  no_funded : ∀ pay : ℕ → Prop, ¬Funded pay s w
  both : ∃ z, TowerClockChart.Both (3^(s+2)*w) (19+3*m) z

theorem Paid.labels {B s m w : ℕ} (paid : Paid B s m w)
    (P : ℕ→Prop) (inv : ∀ n,P n↔P (shortcutStep n)) :
    Tower P s w ∧ Gap P (s+2) 2 w := by
  obtain ⟨_,meet⟩ := paid.both
  exact RankedTowerClockMeetings.labels_of_both meet P inv

theorem many (B s m N : ℕ) (grade : 1 ≤ s)
    (room : 8*(2^s*(3*2^(3*m+21)))*(N+1)  ≤  B) :
    ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i<N, Paid B s m (f i) := by
  obtain ⟨v,vp,_,_,phase⟩ := phase_witness m
  obtain ⟨r,receives⟩ := address s m v vp
  obtain ⟨f,mono,located⟩ := TowerClockPlacement.many B s (3*m) r N room
  refine ⟨f,mono,?_⟩
  intro i hi
  let w := f i
  let c := 3^(s+2)*w
  have loc : TowerClockPlacement.Placed B s (3*m) r w := located i hi
  obtain ⟨u,up,entry,uc⟩ := receives w loc.dyadic
  change c+111=scale m*u at entry
  have form : c=2^(15+3*m)*u-111 := by change c=scale m*u-111; omega
  have phaseEq : 3^(7+2*m)*v ≡ 15 [MOD 16] := phase
  have ph : 3^(7+2*m)*u % 16 = 15 := (uc.mul_left (3^(7+2*m))).trans phaseEq
  have pay := canonical_meeting m u c up form ph
  have first := canonical_first m u c up form ph
  have crt : c%16=1 := by
    have d : 16 ∣ scale m := pow_dvd_pow 2 (show 4 ≤ 15+3*m by omega)
    obtain ⟨k,hk⟩ := d.trans (dvd_mul_right (scale m) u)
    rw [←entry] at hk
    omega
  have near : (3^s*w)%4=1 := by
    have eq : c=9*(3^s*w) := by dsimp [c]; ring
    omega
  have odd : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra! ev
    have h : w=2*(w/2) := by omega
    have : c=2*(3^(s+2)*(w/2)) :=
      (congrArg (3^(s+2)*·) h).trans (by ring)
    omega
  obtain ⟨sfee,slimit,tlimit⟩ := TowerClockUnpaid.physical_prices loc
  have tfee : threeDen B*(2^s*w) ≤ threeCap B := by
    have h := loc.below
    by_cases a : B%144=91
    · simp [threeDen,threeCap,a]
      omega
    · by_cases b : B%288=244 <;> simp [threeDen,threeCap,a,b] <;> omega
  have mix : 3^(s+4)*w=9*c := by dsimp [c];ring
  let y := (9*c-1)/8
  have exitMass : 3^(s+4)*w=1+2^3*y := by rw [mix]; dsimp [y]; omega
  have exitOdd : Odd y := Nat.odd_iff.mpr (by dsimp [y]; omega)
  have sized : B  ≤  c-1 := TowerClockPlacement.crest_above loc
  have above : B<y := by dsimp [y]; omega
  have powerRate := Nat.pow_le_pow_left (by decide : 2 ≤ 3) s
  have mulRate := Nat.mul_le_mul_right w powerRate
  have crestForm : c=9*(3^s*w) := by dsimp [c];ring
  have cash : 9*(2^s*w) ≤ 8*(y+1) := by dsimp [y];omega
  have growth : 2^3*2^s < 81*3^s := by
    have pp : 0<(3:ℕ)^s := by positivity
    omega
  have unpaid {pay : ℕ→Prop} (off : ¬pay y) : UpperUnpaid pay s w :=
    fun _ => ⟨3,y,by decide,exitOdd,exitMass,cash,off,growth,by omega⟩
  have noWall : ¬2^(4*s+13) ∣ 3^(s+4)*w-1 := by
    intro wall
    have divides : (16:ℕ) ∣ 2^(4*s+13) := pow_dvd_pow 2 (show 4 ≤ 4*s+13 by omega)
    obtain ⟨k,hk⟩ := divides.trans wall
    rw [mix] at hk
    omega
  refine {
    ternary := loc.unit
    odd := odd
    crest := crt
    near := near
    band_lo := loc.above
    band_hi := loc.below
    sparse_price := sfee
    three_price := tfee
    sparse_open := ?_
    three_open := Nat.not_lt.mpr tlimit
    misses_wall := noWall
    sparse_unpaid := unpaid (by omega)
    three_unpaid := unpaid (by omega)
    no_funded := ?_
    both := ?_ }
  · rintro (old|early)
    · exact Nat.not_le_of_lt slimit old
    · exact TowerClockUnpaid.no_sparse_double grade early.1
  · intro pay
    rintro ⟨q,t,receipt,_,_⟩
    have mass := receipt.2.2
    rw [mix] at mass
    omega
  · refine ⟨shortcutStep^[19+3*m] (c-1),⟨rfl,pay.1.symm,?_⟩,⟨rfl,pay.2.symm,?_⟩⟩
    · exact fun j hj => (first j hj).1
    · exact fun j hj => (first j hj).2

/-- With the physical parent chosen inside the original sparse residual, the
grade, lap count, and requested number of distinct cofactors are independent. -/
theorem cofinal_sparse (s m N bound : ℕ) (grade : 1 ≤ s) :
    ∃ B>bound, TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
      ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i<N, Paid B s m (f i) := by
  let room := 8*(2^s*(3*2^(3*m+21)))*(N+1)
  obtain ⟨B,gt,sparse,r4,_⟩ := WidePaidMixedClocks.cofinal (N:=0) (bound:=max bound room)
  exact ⟨B,(le_max_left bound room).trans_lt gt,sparse,r4,
    many B s m N grade ((le_max_right bound room).trans gt.le)⟩

end CollatzConjecture.ExpandingPeriodThreePlacement
