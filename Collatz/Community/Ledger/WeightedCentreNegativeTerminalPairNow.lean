import Collatz.Community.Ledger.WeightedCentreNegativeCycleLinearNow
import Collatz.Community.Ledger.WeightedCentreNegativeTerminalNow

namespace CollatzConjecture.WeightedCentreNegativeTerminalPairNow
open Function
open WeightedCentrePhysicalPhaseRebaseNow WeightedCentreGradeDigitLiftNow
open WeightedCentreNegativeCycleIterNow WeightedCentreNegativeCycleLinearNow
open WeightedCentreNegativeTerminalNow
open OriginalDirectSixRowsNow (C X row)
open DirectJointCentreNow (A s)
open UniversalIntegerRelay (W)
set_option maxHeartbeats 7000000

def extra (r : Bool) : ℕ := if r then 5 else 7

private theorem keep_cash (p J d k : ℕ) (hc : 2^(d+J)<3^p) :
    2^(d+(J+3*k))<3^(p+2*k) := by
  have hp : (8:ℕ)^k≤9^k := by gcongr <;> decide
  calc
    _ = 2^(d+J)*8^k := by rw [show d+(J+3*k)=d+J+3*k by omega,pow_add,pow_mul] <;> rfl
    _ < 3^p*8^k := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ ≤ 3^p*9^k := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [pow_add,pow_mul] <;> rfl

/-- Fixed, explicit short terminal branches after the actual paired
negative-cycle pump. All chosen indices in the last cylinder have
two distinct same-row actual donors, exact W1, and literal original
caller-zero contacts. No finite asymptotic cash error is required. -/
theorem terminal_pair {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hD : ∀ v,P.y v=P.x v+3)
    (hf : ∀ v,0<f v) (hg : ∀ v,g v=9*f v-1)
    (r : Bool) (dL dU : ℕ) :
    let D := max (dL+E r) (dU+Eupper r)
    let n := 6*(D+J+1)
    let k := extra r
    ∃ a b l : ℕ, a<9^n ∧ b<9^k ∧ l<3^s r ∧
      ∀ v : ℕ,
        let i := a+9^n*(b+9^k*(l+3^s r*v))
        ∃ zL zU : ℕ,
          (0<C r zL ∧ C r zL%576=row r ∧ C r zL%9=1 ∧ W (C r zL)=81000*C r zL) ∧
          (0<C r zU ∧ C r zU%576=row r ∧ C r zU%9=1 ∧ W (C r zU)=81000*C r zU) ∧
          C r zU<C r zL ∧ 2^dL*C r zL<f i ∧ 2^dU*C r zU<f i ∧
          shortcutStep^[J+3*n+6+H r] (C r zL)=f i ∧
          shortcutStep^[J+3*n+3*k+6] (C r zU)=g i := by
  dsimp only
  let D := max (dL+E r) (dU+Eupper r)
  let n := 6*(D+J+1)
  let k := extra r
  obtain ⟨a,ha,Q,hQ,_,hc⟩ := pump_linear P hD D
  change a<9^n at ha
  change 2^(D+(J+3*n))<3^(q+2*n+2) at hc
  obtain ⟨b,hb,R,hR,hstep⟩ := pump_iter Q hQ k
  change b<9^k at hb
  obtain ⟨l,hl,hphase⟩ := quotient_lift (q+2*n+2*k) (s r) R.w R.d R.y R.wunit R.affineY (A r)
  refine ⟨a,b,l,ha,hb,hl,?_⟩
  intro v
  let u := l+3^s r*v
  let j := b+9^k*u
  let i := a+9^n*j
  let x := Q.x j
  let y := R.y u
  have hid : 9^k*(R.x u+10)=8^k*(x+10) := hstep u
  have hcop : Nat.Coprime (9^k) (8^k) := ((by decide : Nat.Coprime 9 8).pow_left _).pow_right _
  have hdiv : 9^k ∣ 8^k*(x+10) := ⟨R.x u+10,hid.symm⟩
  have hd : 9^k ∣ x+10 := hcop.dvd_of_dvd_mul_left hdiv
  have hrdiv : 3^(s r+O r) ∣ 9^k := by cases r <;> decide +kernel
  obtain ⟨w,hw⟩ := hrdiv.trans hd
  obtain ⟨zL,lpos,lres,lu,lf,lhit,lorder,lsize⟩ := lower_attach r x w hw
  have hy : y%3^s r=A r := by
    have hp := hphase v
    change y%3^s r=A r%3^s r at hp
    have hA : A r<3^s r := by cases r <;> decide +kernel
    rwa [Nat.mod_eq_of_lt hA] at hp
  obtain ⟨zU,upos,ures,uu,uf,uhit,uX,usize⟩ := upper_attach r y hy
  have h8 : (8:ℕ)^k≤9^k := by gcongr <;> decide
  have hm : 9^k*(R.x u+10)≤9^k*(x+10) :=
    hid.le.trans (Nat.mul_le_mul_right _ h8)
  have hle : R.x u+10≤x+10 := by
    by_contra! bad
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left bad (by positivity))) hm
  have hyx : y≤x+3 := by
    change R.y u≤x+3
    rw [hR]
    omega
  have horder : C r zU<C r zL := price_order r _ _ (by rw [uX];omega)
  have hL' : 2^(dL+E r+(J+3*n))<3^(q+2*n+2) := by
    apply lt_of_le_of_lt _ hc
    apply Nat.pow_le_pow_right (by decide)
    have hd := le_max_left (dL+E r) (dU+Eupper r)
    dsimp [D]
    omega
  have hkeep := keep_cash (q+2*n+2) (J+3*n) D k hc
  have hU' : 2^(dU+Eupper r+(J+3*n+3*k))<3^(q+2*n+2*k+2) := by
    rw [show q+2*n+2*k+2=q+2*n+2+2*k by omega]
    apply lt_of_le_of_lt _ hkeep
    apply Nat.pow_le_pow_right (by decide)
    have hd := le_max_right (dL+E r) (dU+Eupper r)
    dsimp [D]
    omega
  have lcontact : shortcutStep^[J+3*n] x=f i := Q.contactX j
  have ucontact : shortcutStep^[J+3*n+3*k] y=g i := R.contactY u
  have hL := contact_cash (q+2*n+2) (J+3*n) dL (E r) x (f i) (C r zL)
    (Q.countX j) lcontact lsize hL' (hf i)
  have hcU : shortcutOddCount (J+3*n+3*k) y=(q+2*n+2*k+2)+2 := by
    have h := R.countY u
    change shortcutOddCount (J+3*n+3*k) y=q+2*n+2*k+4 at h
    simpa only [Nat.add_assoc] using h
  have hU := upper_cash (q+2*n+2*k+2) (J+3*n+3*k) dU (Eupper r) y (f i) (C r zU)
    hcU (ucontact.trans (hg i)) usize hU' (hf i)
  refine ⟨zL,zU,⟨lpos,lres,lu,lf⟩,⟨upos,ures,uu,uf⟩,horder,hL,hU,?_,?_⟩
  · change shortcutStep^[J+3*n+6+H r] (C r zL)=f i
    rw [show J+3*n+6+H r=J+3*n+(6+H r) by omega,iterate_add_apply,lhit,lcontact]
  · change shortcutStep^[J+3*n+3*k+6] (C r zU)=g i
    rw [iterate_add_apply,uhit,ucontact]

#print axioms terminal_pair
end CollatzConjecture.WeightedCentreNegativeTerminalPairNow
