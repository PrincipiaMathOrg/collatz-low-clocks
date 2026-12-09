import Collatz.Community.Ledger.ClockTwo4510FoldedGateReceiver

namespace CollatzConjecture.ClockTwo4510ThirdClockSignedReturn

open Function
set_option maxHeartbeats 650000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem successorDivisor {k h u w l : ℕ}
    (depth : 2*l+1≤k+2) (phase : 2*3^(2*l) ∣ h+1)
    (third : 9*(3^k*u)=1+2^h*w) : 3^(2*l+1) ∣ w+2 := by
  let p := 2*l+1
  have pos : 0<p := by dsimp [p];omega
  have one : 1<3^p := one_lt_pow₀ (by decide) pos.ne'
  have cop : Nat.Coprime 2 (3^p) := (Nat.coprime_pow_right_iff pos 2 3).mpr (by decide)
  have tot : Nat.totient (3^p)=2*3^(2*l) := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) pos]
    simp [p,Nat.mul_comm]
  have residue : 2^(h+1) ≡ 1 [MOD 3^p] := by
    change 2^(h+1)%(3^p)=1%(3^p)
    rw [Nat.pow_totient_mod one cop,tot,Nat.mod_eq_zero_of_dvd phase,pow_zero]
  have eq := (residue.mul_right w).add_right 2
  have div : 3^p ∣ 2*(1+2^h*w) := by
    rw [←third,show 2*(9*(3^k*u))=3^(k+2)*(2*u) by rw [pow_add];ring]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ depth) _
  rw [show 2*(1+2^h*w)=2^(h+1)*w+2 by rw [pow_succ];ring] at div
  simpa using (eq.dvd_iff (dvd_refl _)).mp div

/-- An odd third-clock endpoint shares its next shortcut with 3w+1.
The ternary clock supplies signed −5 periods leading to that representative. -/
theorem ofSignedFiveSuccessorClocks {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i k h u v w j l : ℕ) (hu : Odd u) (hv : 0<v) (hh : 2≤h) (odd : Odd w)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (depth : 2*l+1≤k+2) (phase : 2*3^(2*l) ∣ h+1)
    (cost : 228*8^(l+1)*3^(2*i+k+12) ≤ 9^(l+1)*2^(3*i+k+h+18))
    (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    let B := 18445726+18874368*j
    let y := 9632+19683*(2001+2048*j)
    (∃ n, 0<n ∧ 38*n<B ∧ shortcutStep^[3*(l+1)] n=3*w+1) ∧
    (P w ↔ P 1) ∧ (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  dsimp only
  let B := 18445726+18874368*j
  let X := 3^(2*i+k+12)
  let D := 2^(3*i+k+h+18)
  have scaled : D*w<X*(B+6) :=
    ClockTwo4510FoldedGateReceiver.physicalRatioBound i k h u v w j shape inner third
  obtain ⟨q,hq⟩ := successorDivisor depth phase third
  have qpos : 0<q := by by_contra! hz; rw [show q=0 by omega,mul_zero] at hq;omega
  have nine : 3^(2*(l+1))=9^(l+1) := by rw [pow_mul];rfl
  have factor : 9^(l+1)*q=3*(w+2) := by
    rw [←nine,show 2*(l+1)=(2*l+1)+1 by omega,pow_succ,hq];ring
  have coefficient : 228*8^(l+1)*X≤9^(l+1)*D := cost
  have smaller : 8^(l+1)≤9^(l+1) := Nat.pow_le_pow_left (by decide) _
  have scalePrice : 228*8^(l+1)*w < 9^(l+1)*(B+6) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    calc
      _ = 228*8^(l+1)*(D*w) := by ring
      _ < 228*8^(l+1)*(X*(B+6)) := Nat.mul_lt_mul_of_pos_left scaled (by positivity)
      _ = (228*8^(l+1)*X)*(B+6) := by ring
      _ ≤ (9^(l+1)*D)*(B+6) := Nat.mul_le_mul_right _ coefficient
      _ = _ := by ring
  have big : B+462 < 2*B := by dsimp [B];omega
  have raw : 38*(8^(l+1)*q)<B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*9^(l+1))
    calc
      _ = 76*8^(l+1)*(9^(l+1)*q) := by ring
      _ = 228*8^(l+1)*w+456*8^(l+1) := by rw [factor];ring
      _ < 9^(l+1)*(B+6)+456*9^(l+1) :=
        Nat.add_lt_add_of_lt_of_le scalePrice (Nat.mul_le_mul_left _ smaller)
      _ = 9^(l+1)*(B+462) := by ring
      _ < 9^(l+1)*(2*B) := Nat.mul_lt_mul_of_pos_left big (by positivity)
      _ = _ := by ring
  have visit := shortcut_signedFive_periods_of_positive (n:=l+1) (by omega) qpos
  have eight : 2^(3*(l+1))=8^(l+1) := by rw [pow_mul];rfl
  rw [eight,nine,factor,show 3*(w+2)-5=3*w+1 by omega] at visit
  let n := 8^(l+1)*q-5
  have low : 8≤8^(l+1) := Nat.pow_le_pow_right (by decide : 0<8) (show 1≤l+1 by omega)
  have npos : 0<n := by
    have := Nat.le_mul_of_pos_right (8^(l+1)) qpos
    dsimp [n];omega
  have fee : 38*n<B := by dsimp [n];omega
  have base := TriplingInitialInterval38.initial_interval hp hw below npos
    (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have link : shortcutStep w=shortcutStep (3*w+1) := by
    obtain ⟨z,hz⟩ := odd
    have nw : ¬Even w := by rw [hz];simp
    have ev : Even (3*w+1) := by rw [hz];exact ⟨3*z+2,by omega⟩
    simp [shortcutStep,nw,ev]
  have first := hp w
  rw [link] at first
  have path := label hp (3*(l+1)) n
  rw [show shortcutStep^[3*(l+1)] n=3*w+1 from visit] at path
  have paid := (first.trans (hp (3*w+1)).symm).trans (path.symm.trans base)
  have geom := ClockTwo4510ThirdClockNeighbor.originalThirdClock i k h u v w j
    (by obtain ⟨z,hz⟩ := hu;omega) hv hh shape inner third
  have lower := label hp (3*i+k+h+18) (18445726+18874368*j)
  rw [geom] at lower
  have upper := (ClockTwo4510LastExit.lowLadderPaidLower hp hw j below).2.2.1
  have orig := (lower.trans paid).trans upper.symm
  have bc : 4510+9216*(2001+2048*j)=18445726+18874368*j := by omega
  have phases := ClockTwo4510NestedExit.lowLadderNestedOriginalComparison hp hw i k u v j
    hu hv shape inner (bc.symm ▸ below)
  dsimp only at phases
  rw [bc] at phases
  exact ⟨⟨n,npos,fee,visit⟩,paid,orig,phases.2.2.1.mpr (phases.2.1.mp orig)⟩

#print axioms ofSignedFiveSuccessorClocks

private theorem signedGrowth (a : ℕ) :
    6156*(2*(121+a)+1)*8^(121+a) ≤ 9^(121+a) := by
  induction a with
  | zero => decide
  | succ a ih =>
    let j := 121+a
    have step : (2*j+3)*8≤(2*j+1)*9 := by dsimp [j];omega
    change 6156*(2*(j+1)+1)*8^(j+1)≤9^(j+1)
    rw [pow_succ,pow_succ]
    calc
      _ = (6156*8^j)*((2*j+3)*8) := by ring
      _ ≤ (6156*8^j)*((2*j+1)*9) := Nat.mul_le_mul_left _ step
      _ = (6156*(2*j+1)*8^j)*9 := by ring
      _ ≤ _ := Nat.mul_le_mul_right 9 ih

/-- This entire clock regime may have a physical endpoint of order r times
the parent. The donor still lies in the original interval. -/
theorem nearMinusOneBounds (r k h X D : ℕ) (hr : 240≤r) (rk : r≤k)
    (clock : h+1=2*3^r) (cap : X≤27*(r+2)*D) :
    2*(r/2)+1≤k+2 ∧ 2*3^(2*(r/2)) ∣ h+1 ∧
    228*8^(r/2+1)*X ≤ 9^(r/2+1)*D := by
  have phase : 2*3^(2*(r/2)) ∣ h+1 := by
    rw [clock]
    exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))
  let q := r/2+1
  have iq : 121+(q-121)=q := by dsimp [q];omega
  have large := signedGrowth (q-121)
  rw [iq] at large
  have small : r+2≤2*q+1 := by dsimp [q];omega
  refine ⟨by omega,phase,?_⟩
  calc
    _ ≤ (228*8^q)*(27*(r+2)*D) := Nat.mul_le_mul_left _ cap
    _ = (6156*8^q)*(r+2)*D := by ring
    _ ≤ (6156*8^q)*(2*q+1)*D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
    _ = (6156*(2*q+1)*8^q)*D := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ large

/-- Every physical lift of the near-minus-one clock and linear price
envelope meets an affordable positive source after its next shortcut. -/
theorem ofNearMinusOneClocks {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (r i k h u v w j : ℕ) (hu : Odd u) (hv : 0<v) (odd : Odd w)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (hr : 240≤r) (rk : r≤k) (clock : h+1=2*3^r)
    (cap : 3^(2*i+k+12) ≤ 27*(r+2)*2^(3*i+k+h+18))
    (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    let B := 18445726+18874368*j
    let y := 9632+19683*(2001+2048*j)
    (∃ n, 0<n ∧ 38*n<B ∧ shortcutStep^[3*(r/2+1)] n=3*w+1) ∧
    (P w ↔ P 1) ∧ (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  obtain ⟨depth,phase,cost⟩ := nearMinusOneBounds r k h _ _ hr rk clock cap
  have hpow : (3:ℕ)≤3^r := by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤r by omega)
  exact ofSignedFiveSuccessorClocks hp hw i k h u v w j (r/2) hu hv (by omega) odd
    shape inner third depth phase cost below

#print axioms ofNearMinusOneClocks

end CollatzConjecture.ClockTwo4510ThirdClockSignedReturn
