import Collatz.Community.Ledger.PreparedActualTiltCylinderNow
import Collatz.Community.Ledger.PreparedExactWalletNow
import Collatz.Community.Ledger.PurePreparedDensityFiniteNow

namespace CollatzConjecture.PureHybridLowerTiltCylinderNow
open Function Classical TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open PurePreparedLowerAnyClock (W any_clock_lower any_clock_label)
open PreparedActualTiltCylinderNow
open PurePreparedDensityFiniteNow (nDepth)
open private small_form large_form pow_floor from Collatz.Community.Ledger.PreparedExactWalletNow
noncomputable section
set_option maxHeartbeats 5000000

private abbrev grade := PurePreparedDensityFiniteNow.grade

theorem lower_tilt_cylinders (m H b₀ r N n : ℕ) (bias : ℝ) (hn : 4 ≤ n)
    (hr : n ≤ a r) (hN : N%2=1) (hH : 0 < H) (hB : 157≤b₀) (hb : 0<bias) (hb' : bias≤1/512)
    (hclock : 16*((9*(m+3)+(n-4):ℕ):ℝ)≤bias*(H:ℝ))
    (hsize : 256≤bias^2*(H:ℝ)) :
    ∃ R : Finset ℕ, (∀ j ∈ R, j < 2^(8*(m+3)+(H+b₀))) ∧
      3/(64*(2:ℝ)^b₀*(1+bias^2)^H)≤1-(R.card:ℝ)/(2:ℝ)^(8*(m+3)+(H+b₀)) ∧
      ∀ i : ℕ, i%2^(8*(m+3)+(H+b₀)) ∉ R →
        shortcutStep^[m+3+(8*(m+3)+(H+b₀))] (3^(a (grade m r N i)-4)-1) =
        shortcutStep^[m+3+(8*(m+3)+(H+b₀))] (3^(a (grade m r N i)-n)-1) := by
  obtain ⟨R,hR,hB,hgood⟩ := prepared_tilt_cylinders
    (3^66) ((3^66-1)/8) (a r-4) (a r-n) 1 1 m (n-4) 0 N H b₀ bias
    (by decide +kernel) (by decide +kernel)
    (by
      have hh : 0 < (3:ℕ)^(a r-4) := by positivity
      omega)
    (by
      have hh : 0 < (3:ℕ)^(a r-n) := by positivity
      omega)
    (by decide) (by decide) (by omega) (by omega) hN hH hB hb hb' hclock hsize
  refine ⟨R,hR,hB,?_⟩
  intro i hi
  have he1 : a (grade m r N i)-4=a r-4+66*(2^m*(0+N*i)) := by
    have hg : grade m r N i=r+2^m*(N*i) := by unfold grade PurePreparedDensityFiniteNow.grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have he2 : a (grade m r N i)-n=a r-n+66*(2^m*(0+N*i)) := by
    have hg : grade m r N i=r+2^m*(N*i) := by unfold grade PurePreparedDensityFiniteNow.grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have e1 : (3:ℕ)^(a (grade m r N i)-4)-1 =
      3^(a r-4)*(3^66)^(2^m*(0+N*i))-1 := by rw [he1,pow_add,pow_mul]
  have e2 : (3:ℕ)^(a (grade m r N i)-n)-1 =
      3^(a r-n)*(3^66)^(2^m*(0+N*i))-1 := by rw [he2,pow_add,pow_mul]
  rw [e1,e2]
  exact hgood i hi

private theorem lower_band (t d : ℕ) (hroom : nDepth d+64≤a t) :
    B t<2^(d+7)*C (a t-nDepth d) := by
  let n := nDepth d
  let e := a t-n
  have he : 64≤e := by dsimp [e,n];omega
  have ev : e%2=0 := by dsimp [e,n,nDepth];unfold a;omega
  have hf := pow_floor he
  have hL : (2:ℕ)^(e+12)≤C e := by
    rw [pow_add]
    norm_num
    by_cases h : e%6=0
    · have hform := small_form e he h
      omega
    · have hform := large_form e he ev h
      omega
  have hnd : n≤d+19 := by dsimp [n,nDepth];omega
  have hex : a t≤d+7+(e+12) := by dsimp [e];omega
  have hp := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hex
  rw [pow_add (2:ℕ) (d+7) (e+12)] at hp
  have hm := Nat.mul_le_mul_left (2^(d+7)) hL
  change 2^a t-12<2^(d+7)*C e
  have hp0 : 12<(2:ℕ)^a t :=
    (by decide : 12<(2:ℕ)^4).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold a;omega))
  omega

/-- Actual positive exact-W1 lower donor on every good whole
cylinder, with both sides of its dyadic price band and the actual
physical donor simulation clock. The upper family may be supplied
independently; this is not an ordinary upper return. -/
theorem paid_lower_tilt (d m H b₀ r N : ℕ) (bias : ℝ) (hd : 2≤d)
    (hr : nDepth d+64≤a r) (hN : N%2=1) (hH : 0<H) (hB : 157≤b₀)
    (hb : 0<bias) (hb' : bias≤1/512)
    (hclock : 16*((9*(m+3)+(nDepth d-4):ℕ):ℝ)≤bias*(H:ℝ))
    (hsize : 256≤bias^2*(H:ℝ)) :
    let Q := 8*(m+3)+(H+b₀)
    let L := m+3+Q
    ∃ R : Finset ℕ, (∀ j∈R, j<2^Q) ∧
      3/(64*(2:ℝ)^b₀*(1+bias^2)^H)≤1-(R.card:ℝ)/(2:ℝ)^Q ∧
      ∀ i : ℕ, i%2^Q∉R →
        let t := grade m r N i
        let e := a t-nDepth d
        0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
        2^d*C e<B t ∧ B t<2^(d+7)*C e ∧
        (∃ j : ℕ, j+d+2≤a t+L ∧
          shortcutStep^[j] (C e)=shortcutStep^[a t+L] (B t)) ∧
        (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
          TriplingAgreementBelowWith W P (B t) → (P (B t)↔P 1)) := by
  let n := nDepth d
  let Q := 8*(m+3)+(H+b₀)
  let L := m+3+Q
  have hn : 4≤n := by dsimp [n,nDepth];omega
  have hroom : n≤a r := by omega
  obtain ⟨R,hR,hMass,hgood⟩ :=
    lower_tilt_cylinders m H b₀ r N n bias hn hroom hN hH hB hb hb' hclock hsize
  refine ⟨R,hR,hMass,?_⟩
  intro i hi
  let t := grade m r N i
  let e := a t-n
  have hge : a r≤a t := by dsimp [t,grade,PurePreparedDensityFiniteNow.grade,a];omega
  have hrT : nDepth d+64≤a t := hr.trans hge
  have he : 64≤e := by dsimp [e,n];omega
  have ev : e%2=0 := by dsimp [e,n,nDepth];unfold a;omega
  have hx : e+e%2=e := by omega
  have room : e+e%2+18+d≤a t := by
    rw [hx]
    have hrt := hrT
    dsimp [nDepth] at hrt
    dsimp [e,n,nDepth]
    omega
  have floor : 64≤e+e%2 := by omega
  have hit : shortcutStep^[L] (3^(a t-4)-1)=shortcutStep^[L] (3^e-1) := hgood i hi
  obtain ⟨pos,unit,fee,shrink,_,contact⟩ :=
    any_clock_lower t e L L d hd floor room hit
  change 0<C (e+e%2) at pos
  change C (e+e%2)%9=1 at unit
  change W (C (e+e%2))=81000*C (e+e%2) at fee
  change 2^d*C (e+e%2)<B t at shrink
  change shortcutStep^[((if (e+e%2)%6=0 then 21 else 28)+
    (e+e%2)+L+(if e%2=0 then 0 else 2-L)-
    (if (e+e%2)%6=0 then 8 else 12))] (C (e+e%2))=
    shortcutStep^[a t+L+(if e%2=0 then 0 else 2-L)] (B t) at contact
  rw [hx] at pos unit fee shrink contact
  simp only [ev,if_true,add_zero] at contact
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  have hp : cl≤pl+16 := by dsimp [cl,pl];split_ifs <;> decide
  have hj : cl+e+L-pl+d+2≤a t+L := by rw [hx] at room;omega
  have feeP : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
  have ht : C e<B t := by
    have hpow : 1≤(2:ℕ)^d := by have := Nat.two_pow_pos d;omega
    have hm := Nat.mul_le_mul_right (C e) hpow
    simp only [one_mul] at hm
    exact hm.trans_lt shrink
  have cash : W (C (e+e%2))<W (B t) := by
    rw [hx,fee,feeP]
    omega
  refine ⟨pos,unit,fee,shrink,lower_band t d hrT,⟨cl+e+L-pl,hj,contact⟩,?_⟩
  intro P inv below
  exact any_clock_label inv t e L L d hd floor room hit below cash

#print axioms lower_tilt_cylinders
#print axioms paid_lower_tilt
end
end CollatzConjecture.PureHybridLowerTiltCylinderNow
