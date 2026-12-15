import Collatz.Community.Ledger.Ray40Depth8430Purchases

namespace CollatzConjecture.Ray40Depth8430SlopeBand

open Function

private theorem above_cap_from_thirteen :
    (10199358519 : ℕ)*2^20 < 10000000000*3^13 := by decide

private theorem check_band :
    ∀ (β : Fin 21) (o : Fin 13),
      (2^β.val < 3^o.val ∧
       10000000000*3^o.val < 10199358519*2^β.val) ↔ β.val=19 ∧ o.val=12 := by
  decide +kernel

/-- Through twenty, the strict charged band above unit slope contains
exactly the dyadic denominator clock 19 and ternary exponent 12. -/
theorem superunit_band {β o : ℕ} (clock : β≤20) :
    (2^β < 3^o ∧ 10000000000*3^o < 10199358519*2^β) ↔ β=19 ∧ o=12 := by
  constructor
  · intro band
    have exponent : o≤12 := by
      by_contra! large
      have tooHigh : 10199358519*2^β < 10000000000*3^o := calc
        _ ≤ 10199358519*2^20 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) clock)
        _ < 10000000000*3^13 := above_cap_from_thirteen
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) large)
      exact (Nat.not_lt_of_ge tooHigh.le) band.2
    exact (check_band ⟨β,Nat.lt_succ_of_le clock⟩ ⟨o,Nat.lt_succ_of_le exponent⟩).mp band
  · rintro ⟨rfl,rfl⟩
    decide

private theorem slope_ternary (n x : ℕ) : ∃ o, shortcutSlope n x=3^o := by
  induction n generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨o,e⟩ := ih (shortcutStep x)
    change ∃ o', (if Even x then 1 else 3) * shortcutSlope n (shortcutStep x)=3^o'
    rw [e]
    split
    · exact ⟨o,by simp only [one_mul]⟩
    · exact ⟨o+1,(pow_succ' (3 : ℕ) o).symm⟩

/-- The same band test applies to the slope of either forward endpoint:
the input coefficient is one at the lower arm and three at the upper. -/
theorem forward_superunit_band {β x b : ℕ} (clock : β≤20) (scale : b=1 ∨ b=3) :
    (2^β < b*shortcutSlope β x ∧
      10000000000*(b*shortcutSlope β x)<10199358519*2^β) ↔
      β=19 ∧ b*shortcutSlope β x=3^12 := by
  obtain ⟨o,exp⟩ := slope_ternary β x
  have power : ∃ a, b*shortcutSlope β x=3^a := by
    rcases scale with rfl|rfl
    · exact ⟨o,by rw [one_mul,exp]⟩
    · exact ⟨o+1,by rw [exp,pow_succ']⟩
  obtain ⟨a,ee⟩ := power
  rw [ee,superunit_band clock]
  constructor
  · rintro ⟨when,rfl⟩
    exact ⟨when,rfl⟩
  · rintro ⟨when,eq⟩
    exact ⟨when,(Nat.pow_right_injective (by decide : 1 < (3 : ℕ))) eq⟩


/-- For a sufficiently large cofactor, the physical charged-size bound
also bounds the exact leading rational coefficient of a bounded forward word. -/
theorem charged_forward_slope {i q b c : ℕ} (clock : i≤20) (large : 2^75≤q)
    (size : 10000000000*(shortcutStep^[i]) (b*q+c)<10199358519*q) :
    let a := q%2^20
    10000000000*(shortcutSlope i (b*a+c)*b)<10199358519*2^i := by
  let M : ℕ := 10199358519
  let F : ℕ := 10000000000
  let a := q%2^20
  let z := q/2^20
  let E : ℕ := 2^(20-i)
  let S := shortcutSlope i (b*a+c)*b
  have address : q=a+2^20*z := (Nat.mod_add_div q (2^20)).symm
  have small : a<2^20 := Nat.mod_lt q (by decide)
  have wide : M*a<z := by unfold M; omega
  have power : (2 : ℕ)^20=2^i*E := by
    unfold E
    rw [← pow_add,Nat.add_sub_of_le clock]
  have form : (shortcutStep^[i]) (b*q+c) =
      (shortcutStep^[i]) (b*a+c)+(S*E)*z := by
    have input : b*q+c=b*a+c+2^i*(b*E*z) := by
      rw [address,power]
      ring
    rw [input,shortcutIterate_add_pow]
    unfold S
    ring
  change F*S < M*2^i
  by_contra! high
  have different : M*2^i ≠ F*S := by
    intro eq
    have prime : Nat.Prime 5 := by decide
    have divisible : 5∣M*2^i := by
      rw [eq]
      exact dvd_mul_of_dvd_left (by decide : 5∣F) _
    exact prime.not_dvd_mul (by decide : ¬(5∣M))
      (fun h => (by decide : ¬(5∣(2 : ℕ))) (prime.dvd_of_dvd_pow h)) divisible
  have next : M*2^i+1 ≤ F*S := Nat.succ_le_of_lt (lt_of_le_of_ne high different)
  have expanded : M*2^20+1 ≤ (F*S)*E := calc
    _ ≤ M*2^20+E := Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
    _ = (M*2^i+1)*E := by rw [power]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ next
  have contradict : M*q ≤ F*(shortcutStep^[i]) (b*q+c) := calc
    _ = M*a+(M*2^20)*z := by rw [address]; ring
    _ ≤ z+(M*2^20)*z := Nat.add_le_add_right wide.le _
    _ = (M*2^20+1)*z := by ring
    _ ≤ ((F*S)*E)*z := Nat.mul_le_mul_right _ expanded
    _ = F*((S*E)*z) := by ring
    _ ≤ _ := by rw [form]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  exact (Nat.not_lt_of_ge contradict) size

/-- If a forward helper on either input arm is below the charged size
cutoff and its affine slope is above one, its clock and ternary factor are forced. -/
theorem charged_superunit_forward {i q b c : ℕ} (clock : i≤20) (large : 2^75≤q)
    (scale : b=1 ∨ b=3)
    (size : 10000000000*(shortcutStep^[i]) (b*q+c)<10199358519*q)
    (above : 2^i < b*shortcutSlope i (b*(q%2^20)+c)) :
    i=19 ∧ b*shortcutSlope i (b*(q%2^20)+c)=3^12 := by
  have cap := charged_forward_slope clock large size
  apply (forward_superunit_band clock scale).mp
  exact ⟨above,by simpa only [Nat.mul_comm b] using cap⟩

#print axioms superunit_band
#print axioms forward_superunit_band
#print axioms charged_forward_slope
#print axioms charged_superunit_forward
end CollatzConjecture.Ray40Depth8430SlopeBand


namespace CollatzConjecture.Ray40Clock19Crossed

open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A)
open Row314CostedPointed (K)
open Row314CommonRank (parent)
open Row314PaidCrossed (PaidCrossed)
open Row314ResidualBuyerRank (Source)
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private cofinal_dyadic from Collatz.Community.Ledger.Ray40ShortReturnCandidate

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

/-- Clock-nineteen crossed residues and their helper bases. -/
inductive Phase : ℕ → ℕ → Prop
  | phase5457 : Phase 5457 5536
  | phase109021 : Phase 109021 110512
  | phase307517 : Phase 307517 311716

private theorem phase_data {a c : ℕ} (phase : Phase a c) :
    a < 2^19 ∧ a%2=1 ∧ 0<c ∧ c%9=1 ∧
      2^19*c ≤ 3^12*a+2384831 ∧
      (shortcutStep^[19]) (a+1)+1=9*c ∧ shortcutSlope 19 (a+1)=3^14 ∧
      (shortcutStep^[19]) (3*a+2)=c ∧ shortcutSlope 19 (3*a+2)=3^11 := by
  cases phase <;> decide +kernel

/-- Both exact contacts hold on the whole dyadic class. -/
theorem crossed_contacts {a c : ℕ} (phase : Phase a c) (t : ℕ) :
    let q := a+2^19*t
    let d := c+3^12*t
    (shortcutStep^[19]) (1+q)=9*d-1 ∧ (shortcutStep^[19]) (2+3*q)=d := by
  let q := a+2^19*t
  let d := c+3^12*t
  obtain ⟨_,_,_,_,_,l,sl,r,sr⟩ := phase_data phase
  constructor
  · have start : 1+q=a+1+2^19*t := by unfold q; ring
    rw [start,shortcutIterate_add_pow,sl]
    omega
  · have start : 2+3*q=3*a+2+2^19*(3*t) := by unfold q; ring
    rw [start,shortcutIterate_add_pow,r,sr]
    ring

private theorem closed_margin :
    152*A*(3^12*3^4215+2384831) < 2^19*2^30*5387*4^4215 := by
  decide +kernel

private theorem fee_fits {a c v w t : ℕ} (phase : Phase a c) (wp : 0<w)
    (chart : terminal v=1+4^4215*w) (addr : 3^4215*w=a+2^19*t) :
    old (c+3^12*t)<old (buyer v) := by
  let d := c+3^12*t
  obtain ⟨_,_,_,_,cap,_,_,_,_⟩ := phase_data phase
  have wd : 2^19*d ≤ (3^12*3^4215+2384831)*w := calc
    _ = 2^19*c+3^12*(2^19*t) := by unfold d; ring
    _ ≤ (3^12*a+2384831)+3^12*(2^19*t) := Nat.add_le_add_right cap _
    _ = 3^12*(a+2^19*t)+2384831 := by ring
    _ = 3^12*(3^4215*w)+2384831 := by rw [← addr]
    _ ≤ 3^12*(3^4215*w)+2384831*w :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ wp) _
    _ = _ := by ring
  have bsize : 5387*(4^4215*w)<buyer v := by
    apply lt_of_le_of_lt _ (Ray40IntervalGeometry.large_buyer v)
    rw [chart]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  apply Nat.lt_of_mul_lt_mul_left (a := (2 : ℕ)^19)
  calc
    _ ≤ 2^19*(K*152*A*d) := Nat.mul_le_mul_left _ (Ray40PricedSelectorFork.old_le d)
    _ = K*(152*A*(2^19*d)) := by ring
    _ ≤ K*(152*A*((3^12*3^4215+2384831)*w)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ wd)
    _ = K*((152*A*(3^12*3^4215+2384831))*w) := by ring
    _ < K*((2^19*2^30*5387*4^4215)*w) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right closed_margin wp) (Nat.succ_pos _)
    _ = K*((2^19*2^30)*(5387*(4^4215*w))) := by ring
    _ ≤ K*((2^19*2^30)*buyer v) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bsize.le)
    _ = _ := by rw [old_buyer]; ring

/-- Each of the three named dyadic classes has a paid crossed witness
at the original tariff and the literal buyer. -/
theorem paid {a c v w h t : ℕ} (phase : Phase a c) (wp : 0<w)
    (chart : terminal v=1+4^4215*w) (addr : 3^4215*w=a+2^19*t)
    (caller : parent h=buyer v) : PaidCrossed old h := by
  let d := c+3^12*t
  obtain ⟨_,_,positive,unit,_,_,_,_,_⟩ := phase_data phase
  have positiveD : 0<d := positive.trans_le (Nat.le_add_right _ _)
  have unitD : d%9=1 := by
    unfold d
    rw [show (3 : ℕ)^12=9*59049 by decide,Nat.mul_assoc,Nat.add_mul_mod_self_left,unit]
  have fee : old d<old (parent h) := by rw [caller]; exact fee_fits phase wp chart addr
  obtain ⟨lo,hi⟩ := Ray40IntervalGeometry.deep_endpoints (by decide : 0<(4215 : ℕ)) chart
  obtain ⟨left,right⟩ := crossed_contacts phase t
  refine .inr ⟨d,positiveD,unitD,fee,⟨19+(33+2*4215),0,?_⟩,⟨19+(33+2*4215),0,?_⟩⟩
  · rw [caller,iterate_add_apply,lo,iterate_zero_apply,addr]
    exact left
  · rw [caller,iterate_add_apply,hi,iterate_zero_apply,pow_succ',Nat.mul_assoc,addr]
    exact right

theorem no_source {a c v w h t : ℕ} (phase : Phase a c) (wp : 0<w)
    (chart : terminal v=1+4^4215*w) (addr : 3^4215*w=a+2^19*t)
    (caller : parent h=buyer v) : ¬Source h :=
  fun source => source.crossed (paid phase wp chart addr caller)

/-- Every named residue is realized by arbitrarily large original ray buyers. -/
theorem cofinal {a c : ℕ} (phase : Phase a c) (N : ℕ) :
    ∃ v w h t : ℕ, N≤v ∧ 0<w ∧ terminal v=1+4^4215*w ∧ w%2=1 ∧
      3^4215*w=a+2^19*t ∧ parent h=buyer v ∧ PaidCrossed old h := by
  obtain ⟨small,odd,_,_,_,_,_,_,_⟩ := phase_data phase
  obtain ⟨v,w,big,wp,chart,wOdd,residue⟩ :=
    cofinal_dyadic (k := 4215) (m := 19) (r := a) (by decide) odd N
  let q := 3^4215*w
  let t := q/2^19
  have remain : q%2^19=a :=
    (show q%2^19=a%2^19 from residue).trans (Nat.mod_eq_of_lt small)
  have qEq : q=a+2^19*t := calc
    _ = q%2^19+2^19*t := (Nat.mod_add_div q (2^19)).symm
    _ = _ := congrArg (fun b => b+2^19*t) remain
  let h := buyer v/288
  have caller : parent h=buyer v := by
    change 82+288*(buyer v/288)=buyer v
    have row : buyer v%288=82 := by unfold buyer; omega
    simpa only [row] using Nat.mod_add_div (buyer v) 288
  exact ⟨v,w,h,t,big,wp,chart,wOdd,qEq,caller,paid phase wp chart qEq caller⟩

#print axioms crossed_contacts
#print axioms paid
#print axioms no_source
#print axioms cofinal
end CollatzConjecture.Ray40Clock19Crossed
