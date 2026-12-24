import Collatz.Community.Ledger.OriginalTransientUpperCycleTerminal

/-! # The one-block bank at the 328-step return

A bank address must satisfy congruences at both the stationary signed center
and the positive rational image of the terminal center 10. Their sizes are
incompatible with the paper tariff, up to the terminal's known ternary precision.
-/
namespace CollatzConjecture.OriginalTransientUpperBankCore

open OriginalTransientUpperCycleTerminal (Run)
open OriginalTransientUpperCycleChart (den intercept mass)
open private atPair from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
set_option Elab.async false
set_option maxRecDepth 4000
set_option exponentiation.threshold 2000

abbrev A : ℕ := 2^328
abbrev Q : ℕ := 3^207
private abbrev signedBank : ℕ := 6*intercept+den

/-- Numerator of the positive rational parent reached j edges before 10. -/
def reference : ℕ → ℕ
  | 0 => 10
  | j+1 => Q*reference j+intercept*A^j

def bankNumerator (j : ℕ) := 6*reference j-A^j

private theorem ref_bounds (j : ℕ) : 10*A^j ≤ reference j ∧ reference j ≤ 10*(4*A)^j := by
  induction j with
  | zero => simp [reference]
  | succ j ih =>
    have up : Q ≤ 2*A := by decide +kernel
    have low : A ≤ Q := by decide +kernel
    have fee : intercept ≤ 20*A := by decide +kernel
    constructor
    · calc
        10*A^(j+1) = A*(10*A^j) := by rw [pow_succ];ring
        _ ≤ Q*reference j := Nat.mul_le_mul low ih.1
        _ ≤ _ := Nat.le_add_right ..
    · change Q*reference j+intercept*A^j ≤ _
      calc
        _ ≤ (2*A)*reference j+(20*A)*A^j := Nat.add_le_add (Nat.mul_le_mul_right _ up) (Nat.mul_le_mul_right _ fee)
        _ ≤ (2*A)*reference j+(2*A)*reference j := by
          rw [show (20*A)*A^j=(2*A)*(10*A^j) by ring]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih.1) _
        _ = (4*A)*reference j := by ring
        _ ≤ (4*A)*(10*(4*A)^j) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by rw [pow_succ];ring

private theorem bank_add (j : ℕ) : bankNumerator j+A^j=6*reference j :=
  Nat.sub_add_cancel (by have := (ref_bounds j).1;omega)

theorem numerator_bound (j : ℕ) : bankNumerator j+A^j ≤ 2^(330*j+6) := by
  have eqn : 4*A=2^330 := by decide +kernel
  rw [bank_add,pow_add,pow_mul,←eqn]
  have cap:=Nat.mul_le_mul_left 6 (ref_bounds j).2
  rw [show (2:ℕ)^6=64 by decide]
  nlinarith only [cap,Nat.zero_le ((4*A)^j)]

theorem numerator_unit (j : ℕ) : Nat.Coprime 3 (bankNumerator j) := by
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro divides
  have twice : 3 ∣ 6*reference j := (by decide : 3∣6).mul_right _
  rw [←bank_add] at twice
  have tu : 3 ∣ A^j := by omega
  have cp : Nat.gcd 3 (A^j)=1 := (((by decide : Nat.Coprime 3 2).pow_right 328).pow_right j)
  have absurd:=Nat.dvd_gcd (dvd_refl 3) tu
  rw [cp] at absurd
  exact (by decide : ¬3∣1) absurd

private theorem centered {H j P Z : ℕ} (way : Run H j P Z) : A^j*mass P=Q^j*mass Z := by
  induction way with
  | zero => simp
  | @succ j P C Z _ edge _ ih =>
    have hop:=OriginalTransientUpperCycleChart.Edge.centered edge
    calc
      _ = A^j*(A*mass P) := by rw [pow_succ,Nat.mul_assoc]
      _ = Q*(A^j*mass C) := by rw [←hop];ring
      _ = Q*(Q^j*mass Z) := by rw [ih]
      _ = _ := by rw [pow_succ];ring

private theorem bank_stationary {H j P Z : ℕ} (way : Run H j P Z) :
    3^(207*j) ∣ den*(6*P-1)+signedBank := by
  have eqn:=centered way
  have dmass : 3^(207*j)∣mass P := by
    apply (((by decide : Nat.Coprime 3 2).pow (207*j) 328).pow_right j).dvd_of_dvd_mul_left
    rw [eqn,pow_mul]
    exact dvd_mul_right ..
  have pl:=way.first.large
  have pp : 6*P-1+1=6*P := by omega
  have eb : den*(6*P-1)+signedBank=6*mass P := calc
    _ = den*((6*P-1)+1)+6*intercept := by unfold signedBank;ring
    _ = _ := by rw [pp];unfold mass;ring
  rw [eb]
  exact dmass.mul_left _

private theorem center_address {H j P Z b : ℕ} (way : Run H j P Z) (near : Z ≡ 10 [MOD 3^b]) :
    A^j*P ≡ reference j [MOD 3^b] := by
  induction way with
  | zero => simpa [reference] using near
  | @succ j P C Z _ edge _ ih =>
    have step : A*P=Q*C+intercept := edge.symm
    have eqn : A^(j+1)*P=Q*(A^j*C)+intercept*A^j := by
      rw [pow_succ,Nat.mul_assoc,step];ring
    rw [eqn,reference]
    exact ((ih near).mul_left Q).add_right _

private theorem raw_address {H j P Z b : ℕ} (way : Run H j P Z) (near : Z ≡ 10 [MOD 3^b]) :
    A^j*(6*P-1) ≡ bankNumerator j [MOD 3^b] := by
  have pl:=way.first.large
  apply Nat.ModEq.add_right_cancel' (A^j)
  rw [bank_add,show A^j*(6*P-1)+A^j=6*(A^j*P) from calc
    _ = A^j*((6*P-1)+1) := by ring
    _ = _ := by rw [show 6*P-1+1=6*P by omega];ring]
  exact (center_address way near).mul_left 6

private theorem stationary_word {H j P Z h d : ℕ} (way : Run H j P Z)
    (capacity : h ≤ 207*j) (div : 3^h ∣ 2^d*(6*P-1)+1) :
    3^h ∣ 2^d*signedBank-den := by
  have left:=((pow_dvd_pow 3 capacity).trans (bank_stationary way)).mul_left (2^d)
  have right:=div.mul_left den
  have diff : 2^d*(den*(6*P-1)+signedBank)-den*(2^d*(6*P-1)+1)=2^d*signedBank-den := by
    rw [show 2^d*(den*(6*P-1)+signedBank)=den*(2^d*(6*P-1))+2^d*signedBank by ring,
      show den*(2^d*(6*P-1)+1)=den*(2^d*(6*P-1))+den by ring, Nat.add_sub_add_left]
  exact diff ▸ Nat.dvd_sub left right

private theorem positive_word {H j P Z b d : ℕ} (way : Run H j P Z) (near : Z ≡ 10 [MOD 3^b])
    (div : 3^b ∣ 2^d*(6*P-1)+1) : 3^b ∣ bankNumerator j*2^d+A^j := by
  have same := ((raw_address way near).mul_right (2^d)).add_right (A^j)
  have left : 3^b ∣ (A^j*(6*P-1))*2^d+A^j := by
    rw [show (A^j*(6*P-1))*2^d+A^j=A^j*(2^d*(6*P-1)+1) by ring]
    exact div.mul_left _
  exact Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr left))

/-- The exact fixed-center valuation is at most six in this whole finite
range. The lower bound on the gain already requires more. -/
private theorem finite_stationary (d : Fin 410) : ¬3^7 ∣ 2^d.val*signedBank-den := by decide +revert +kernel

private theorem odd_required {d h : ℕ} (rate : 1000*2^(h+d)<3^h) : 7 ≤ h := by
  have base : 2^h ≤ 2^(h+d) := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! small
  interval_cases h <;> norm_num at base rate <;> omega

private theorem even_cap {d h : ℕ} (rate : 2^(h+d)<3^h) : 5*d<3*h := by
  have cap : (3^h)^5 ≤ ((2:ℕ)^8)^h := by
    rw [←pow_mul,Nat.mul_comm h 5,pow_mul]
    exact Nat.pow_le_pow_left (by decide) h
  have exp := (Nat.pow_lt_pow_left rate (by decide : (5:ℕ)≠0)).trans_le cap
  rw [←pow_mul,←pow_mul] at exp
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp exp
  omega

/-- For every actual bank word, once its odd exponent is within the
known terminal precision, its address and the paper tariff conflict. -/
theorem no_short_word {H j P Z b h d : ℕ} (way : Run H j P Z) (near : Z ≡ 10 [MOD 3^b])
    (within : h ≤ b) (div : 3^h ∣ 2^d*(6*P-1)+1) (rate : 1000*2^(h+d)<3^h) : False := by
  have raw : 2^(h+d)<3^h := by omega
  have split:=even_cap raw
  have required:=odd_required rate
  have signedWidth : signedBank < 2^340 := by decide +kernel
  have signedPos : den < 2^d*signedBank := (by decide +kernel : den<signedBank).trans_le
    (Nat.le_mul_of_pos_left _ (by positivity))
  have source_pos : 0 < bankNumerator j*2^d+A^j := by positivity
  have atSource:=positive_word way (near.of_dvd (pow_dvd_pow 3 within)) div
  have growth : h<330*j+6 := by
    have hi : bankNumerator j*2^d+A^j ≤ 2^(330*j+6+d) := calc
      _ ≤ bankNumerator j*2^d+A^j*2^d := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ = (bankNumerator j+A^j)*2^d := by ring
      _ ≤ _ := by rw [pow_add];exact Nat.mul_le_mul_right _ (numerator_bound j)
    have ne:=(Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
      (raw.trans_le ((Nat.le_of_dvd source_pos atSource).trans hi))
    omega
  by_cases short : h ≤ 207*j
  · have st:=stationary_word way short div
    have low:=(Nat.le_of_dvd (by omega : 0<2^d*signedBank-den) st).trans (Nat.sub_le ..)
    have limit : 2^(h+d)<2^(340+d) := calc
      _ < 3^h := raw
      _ ≤ 2^d*signedBank := low
      _ ≤ 2^340*2^d := (Nat.mul_comm ..).le.trans (Nat.mul_le_mul_right _ signedWidth.le)
      _ = _ := (pow_add ..).symm
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp limit
    exact finite_stationary ⟨d,by omega⟩ ((pow_dvd_pow 3 required).trans st)
  · by_cases tiny : j=0
    · omega
    have st:=stationary_word way (h:=207*j) le_rfl ((pow_dvd_pow 3 (by omega : 207*j ≤ h)).trans div)
    by_cases narrow : j ≤ 2
    · exact finite_stationary ⟨d,by omega⟩ ((pow_dvd_pow 3 (by omega : 7 ≤ 207*j)).trans st)
    have lo : 2^(328*j) ≤ 3^(207*j) := by
      rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide +kernel) j
    have hi : 2^d*signedBank-den < 2^(d+340) := (Nat.sub_le ..).trans_lt
      (by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left signedWidth (by positivity))
    have exp := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
      ((lo.trans (Nat.le_of_dvd (by omega : 0<2^d*signedBank-den) st)).trans_lt hi)
    omega

/-- A historical bank hit would have to violate at least one of the
specified finite high-exponent congruence exclusions. -/
theorem bank {H j P Z b D : ℕ} (way : Run H j P Z) (near : Z ≡ 10 [MOD 3^b])
    (room : (P+1).log2 ≤ D) (clear : ∀ d ≤ D, ¬3^b ∣ bankNumerator j*2^d+A^j) :
    TriplingExactWordDecision.bank P (6*P-1)=false := by
  cases check : TriplingExactWordDecision.bank P (6*P-1) with
  | false => rfl
  | true =>
    simp only [TriplingExactWordDecision.bank,List.any_eq_true,List.mem_range] at check
    obtain ⟨d,clock,h,_,witness⟩:=check
    let u:=(2^d*(6*P-1)+1)/3^h
    let y:=2^h*u-1
    have facts : 0<u ∧ 0<y ∧ y+1=2^h*u ∧ 3^h*u=2^d*(6*P-1)+1 ∧ 196609*y≤P := by
      simpa only [atPair,decide_eq_true_eq,y,u] using witness
    obtain ⟨up,yp,one,two,fee⟩:=facts
    have rate : 1000*2^(h+d)<3^h := by
      apply Nat.lt_of_mul_lt_mul_right (a:=u)
      calc
        _ = 2^d*(1000*(y+1)) := by rw [one,pow_add];ring
        _ ≤ 2^d*(6*P-1) := Nat.mul_le_mul_left _ (by omega)
        _ < _ := by omega
    have div : 3^h ∣ 2^d*(6*P-1)+1 := ⟨u,two.symm⟩
    by_cases short : h ≤ b
    · exact (no_short_word way near short div rate).elim
    · exact (clear d (by omega) (positive_word way near ((pow_dvd_pow 3 (by omega : b ≤ h)).trans div))).elim

#print axioms no_short_word
#print axioms bank
end CollatzConjecture.OriginalTransientUpperBankCore
