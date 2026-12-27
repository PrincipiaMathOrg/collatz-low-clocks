import Collatz.Community.Ledger.OriginalSparsePhaseZeroBudget
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice

/-! On actual row 18717, the remaining unnormalized merged comparison has a
paid affine left side and a sharp odd-count obstruction on its right side. -/
namespace CollatzConjecture.OriginalSparsePhaseZeroResidual

open Function GapCriterionAncestor OneFamilyChainEndToEnd
open TriplingOneFamilySparseRequests FullHorizonOccupancy
open OriginalSparseSharpSourcePrice (row18717 row18717_exact)
open OriginalSparseSourceWallet (label_of_sourceWallet sourceWallet_of_fee)
open OriginalSparseFirstFailure (Sparse)
open OriginalSparsePhaseZeroBudget

abbrev sourceAt (t : ℕ) : ℕ := 113994523+107495424*t
abbrev parentAt (t : ℕ) : ℕ := 196608*sourceAt t+212362
abbrev crestAt (t : ℕ) : ℕ := 410843669+3^18*t

/-- The phase-zero merged row, with the factor of three removed from its
odd cofactor. `smallerSide` states the merged parity and names the endpoint. -/
structure PhaseZero (t k q s : ℕ) : Prop where
  live : Live (source row18717 t)
  length : 2≤k
  odd : q%2=1
  crest : crestAt t+1=2^k*(3*q)
  smallerSide : 4*s+1=3^(k-1)*q

private theorem price_eq (t : ℕ) : parent row18717 t=parentAt t := by
  change 22412235390346+21134460321792*t=196608*(113994523+107495424*t)+212362
  ring

theorem sparse {t k q s : ℕ} (h : PhaseZero t k q s) : Sparse (parentAt t) := by
  have spec := (row18717_exact h.live).2.1
  rw [price_eq] at spec
  exact spec

private theorem twice_power {k : ℕ} (hk : 1≤k) : (2:ℕ)^k=2^(k-1)*2 := by
  conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]

private theorem crest_mod_nine (t : ℕ) : (crestAt t+1)%9=6 := by
  change (410843669+3^18*t+1)%9=6
  rw [show (3:ℕ)^18=387420489 by decide]
  omega

/-- Every actual phase-zero merged exit in the original coordinates has
an exact smaller-side representative in the normalized coordinates above. -/
theorem phase_of_merged {t k Q₀ : ℕ} (live : Live (source row18717 t))
    (hk : 2≤k) (odd : Q₀%2=1) (crest : crestAt t+1=2^k*Q₀)
    (merged : (3^(k-1)*Q₀)%4=3) : ∃ q s, Q₀=3*q ∧ PhaseZero t k q s := by
  have div : (3:ℕ)∣2^k*Q₀ := by
    rw [←crest]
    have := crest_mod_nine t
    omega
  have dq : 3∣Q₀ := by
    rcases Nat.prime_three.dvd_mul.mp div with bad | dq
    · exact False.elim ((by decide : ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow bad))
    · exact dq
  obtain ⟨q,hq⟩ := dq
  have phase : (3^(k-1)*q)%4=1 := by
    rw [hq,show 3^(k-1)*(3*q)=3*(3^(k-1)*q) by ring,Nat.mul_mod] at merged
    omega
  refine ⟨q,(3^(k-1)*q)/4,hq,⟨live,hk,by omega,crest.trans ?_,by omega⟩⟩
  rw [hq]

/-- The cofactor really is a ternary unit. The full crest has valuation one. -/
theorem q_unit {t k q s : ℕ} (h : PhaseZero t k q s) : q%3≠0 := by
  intro divisible
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero divisible
  have crest := h.crest
  rw [hu, show 2^k*(3*(3*u))=9*(2^k*u) by ring] at crest
  have congr := crest_mod_nine t
  rw [crest, Nat.mul_mod] at congr
  norm_num at congr

/-- The explicit smaller left donor fits the physical tariff. -/
theorem left_donor_price {t k q s : ℕ} (h : PhaseZero t k q s) :
    0<2^(k-1)*q-1 ∧ 196609*(2^(k-1)*q-1)<parentAt t := by
  let w := 2^(k-1)*q-1
  have pow : 2≤(2:ℕ)^(k-1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (by have := h.length; omega : 1≤k-1)
  have qpos : 0<q := by have := h.odd; omega
  have enough : 2≤2^(k-1)*q :=
    pow.trans (Nat.le_mul_of_pos_right _ qpos)
  have wp : 0<w := by dsimp [w]; omega
  have crest := h.crest
  rw [twice_power (by have := h.length; omega),
    show 2^(k-1)*2*(3*q)=6*(2^(k-1)*q) by ring] at crest
  have smaller : 4*crestAt t≤15*sourceAt t := by
    change 4*(410843669+3^18*t)≤15*(113994523+107495424*t)
    rw [show (3:ℕ)^18=387420489 by decide]
    omega
  have wallet : 24*w≤15*sourceAt t := by dsimp [w]; omega
  exact ⟨wp,by change 196609*w<196608*sourceAt t+212362; omega⟩

/-- The established first 30 steps of the upper arm join the exact split donor. -/
theorem upper_representative {t k q s : ℕ} (h : PhaseZero t k q s) :
    shortcutStep^[32+k] (9*parentAt t-1)=9*s+2 := by
  have qpos : 0<q := by have := h.odd; omega
  have kpos : 1≤k := by have := h.length; omega
  have upper30 : shortcutStep^[30] (9*parentAt t-1)=2^k*(3*q)-2 := by
    rw [show shortcutStep^[30] (9*parentAt t-1)=410843668+3^18*t from
      AdjacentMergeRow18717.upper_thirty t]
    have crest := h.crest
    change 410843669+3^18*t+1=2^k*(3*q) at crest
    omega
  have mid := (AdjacentMergeRow18717.adjacent_values k (3*q) k
    (by omega) kpos le_rfl).1
  rw [Nat.sub_self,pow_zero,mul_one,show 3^(k-1)*(3*q)=3^k*q by
    conv_rhs => rw [show k=(k-1)+1 by omega, pow_succ]
    ring] at mid
  have coalesce : shortcutStep^[k] (2^k*(3*q)-2)=shortcutStep^[k] (2^k*q-1) :=
    mid.trans (AdjacentMergeRow18717.odd_run k q qpos).symm
  rw [show 32+k=(2+k)+30 by omega,iterate_add_apply shortcutStep (2+k) 30,upper30,
    iterate_add_apply shortcutStep 2 k,coalesce,←iterate_add_apply shortcutStep 2 k,
    show 2+k=k+2 by omega]
  exact (split_donors h.length h.smallerSide).2

/-- Exact pointwise callback at the literal original `Below`, with its left
label already paid even when the representative itself exceeds the wallet. -/
theorem original_callback {t k q s : ℕ} (h : PhaseZero t k q s)
    {P : ℕ → Prop} (hp : ∀ x, P x↔P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (parentAt t)) :
    (P s↔P 1) ∧ (Q P (parentAt t)↔(P s↔P (9*s+2))) := by
  have sB := sparse h
  have ⟨pos,fee⟩ := left_donor_price h
  have left := label_iterate hp (k+1) (2^(k-1)*q-1)
  rw [(split_donors h.length h.smallerSide).1] at left
  have paidS : P s↔P 1 :=
    left.symm.trans (label_of_sourceWallet hp sB below pos (sourceWallet_of_fee fee.le))
  let m := 91298593+86093442*t
  have mp : 0 < m := by dsimp [m]; omega
  have mfee : 196609*m≤parentAt t := by dsimp [m,parentAt,sourceAt]; omega
  have low := label_iterate hp 29 (parentAt t)
  rw [show shortcutStep^[29] (parentAt t)=m from AdjacentMergeRow18717.lower_twentynine t] at low
  have paidB := low.trans (label_of_sourceWallet hp sB below mp (sourceWallet_of_fee mfee))
  have upper := label_iterate hp (32+k) (9*parentAt t-1)
  rw [upper_representative h] at upper
  refine ⟨paidS, ?_⟩
  change (P (parentAt t) ↔ P (9*parentAt t-1)) ↔ _
  constructor
  · intro callback
    exact (paidS.trans paidB.symm).trans (callback.trans upper)
  · intro callback
    exact (paidB.trans paidS.symm).trans (callback.trans upper.symm)

/-- The exact inverse minimum is above the source and hence unaffordable. -/
theorem odd_budget_unaffordable {t k q s j y : ℕ} (h : PhaseZero t k q s)
    (hit : shortcutStep^[j] y=9*s+2) (budget : od j y≤k+1) :
    2^k*q-1≤y ∧ parentAt t<196609*y := by
  have bound := min_of_odd_budget h.length (split_endpoint_shape h.length h.smallerSide) hit budget
  have crest := h.crest
  rw [show 2^k*(3*q)=3*(2^k*q) by ring] at crest
  change 410843669+3^18*t+1=3*(2^k*q) at crest
  rw [show (3:ℕ)^18=387420489 by decide] at crest
  have wide : sourceAt t<2^k*q-1 := by change 113994523+107495424*t<_; omega
  exact ⟨bound,by change 196608*sourceAt t+212362<196609*y; omega⟩

private theorem exponent_cancel {a b u w : ℕ} (ab : a≤b) (same : 3^a*u=3^b*w) :
    u=3^(b-a)*w := by
  have split : (3:ℕ)^b=3^a*3^(b-a) := by conv_lhs => rw [show b=a+(b-a) by omega,pow_add]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^a)
  rw [same,split,Nat.mul_assoc]

private theorem three_dvd_pow {j : ℕ} (pj : 1≤j) : (3:ℕ)∣3^j := by
  simpa only [pow_one] using pow_dvd_pow 3 pj

/-- The exact shell hypothesis of `SevenModNineResidualOneClock.phase_one_residual`
never holds for this same paid-side representative. -/
theorem outside_seven_shell {t k q s : ℕ} (h : PhaseZero t k q s)
    {L r u w : ℕ} (hL : 1≤L) (hr : 2≤r)
    (hs : 4*s+1=3^(r-2)*w) : 9^L*u≠1+2^r*w := by
  intro shell
  let a := r-2
  let b := k-1
  have same : 3^a*w=3^b*q := hs.symm.trans h.smallerSide
  have nine : 9∣1+2^r*w := by
    rw [←shell]
    have div : (9:ℕ)∣9^L := by simpa only [pow_one] using pow_dvd_pow 9 hL
    exact div.trans (dvd_mul_right _ _)
  rcases lt_trichotomy a b with low | eq | high
  · have wEq := exponent_cancel low.le same
    have dvd : 3∣w := by rw [wEq]; exact (three_dvd_pow (by omega)).trans (dvd_mul_right _ _)
    obtain ⟨v,hv⟩ := dvd
    have three : 3∣1+2^r*w := (by decide : (3:ℕ)∣9).trans nine
    rw [hv,show 2^r*(3*v)=3*(2^r*v) by ring] at three
    omega
  · have wEq : w=q := by
      have t := exponent_cancel eq.le same
      simpa only [show b-a=0 by omega,pow_zero,one_mul] using t
    have rEq : r=k+1 := by dsimp [a,b] at eq; have := h.length; omega
    have crest := h.crest
    rw [show 2^k*(3*q)=3*(2^k*q) by ring] at crest
    have price : 1+2^r*w=273895781+258280326*t := by
      rw [rEq,wEq,pow_succ,show 2^k*2*q=2*(2^k*q) by ring]
      change 410843669+3^18*t+1=3*(2^k*q) at crest
      rw [show (3:ℕ)^18=387420489 by decide] at crest
      omega
    rw [price] at nine
    omega
  · have qEq := exponent_cancel high.le same.symm
    have div : 3∣q := by rw [qEq]; exact (three_dvd_pow (by omega)).trans (dvd_mul_right _ _)
    exact q_unit h (Nat.mod_eq_zero_of_dvd div)

#print axioms phase_of_merged
#print axioms upper_representative
#print axioms original_callback
#print axioms odd_budget_unaffordable
#print axioms outside_seven_shell

end CollatzConjecture.OriginalSparsePhaseZeroResidual
