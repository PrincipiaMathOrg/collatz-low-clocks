import Collatz.Community.Ledger.Row224HeightTenCriterion

namespace CollatzConjecture.Row224HeightTenSurvivorCofinal

open Function
open private odd_lead from Collatz.Community.Ledger.Row224HeightTenRoutes

set_option exponentiation.threshold 20000
set_option maxRecDepth 15000

def exponent (s : ℕ) := 835+13122*s
def parent (s : ℕ) := 2^(exponent s)-12268

private theorem full (s : ℕ) : parent s + 12268 = 2^(exponent s) := by
  apply Nat.sub_add_cancel
  exact (by decide : 12268 ≤ (2:ℕ)^835).trans
    (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega))


abbrev period : ℕ := 2^31*3^9

private theorem power_phase (s : ℕ) : (2:ℕ)^(exponent s)%period=2^835%period := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [show exponent (s+1)=exponent s+13122 by unfold exponent; omega,
      pow_add,Nat.mul_mod,ih]
    decide +kernel

/-- The cofinal parents preserve both the full ternary residue and all low
binary digits needed by the checked return menu. -/
theorem parent_congr (s : ℕ) : parent s ≡ parent 0 [MOD period] := by
  apply Nat.ModEq.add_right_cancel' 12268
  rw [full s,full 0]
  exact power_phase s

theorem cofinal (M : ℕ) : ∃ s, M<parent s := by
  refine ⟨M+12269, ?_⟩
  have h := Nat.lt_two_pow_self (n:=exponent (M+12269))
  have eqn := full (M+12269)
  unfold exponent at *
  omega

private def seed := (2:ℕ)^64-12268
private abbrev T := shortcutStep

private theorem lifts (s j : ℕ) (hj : j≤64) :
    ∃ m, parent s = seed+2^j*m ∧
      T^[j] (parent s)=T^[j] seed+shortcutSlope j seed*m ∧
      T^[j] (9*parent s-1)=T^[j] (9*seed-1)+9*shortcutSlope j (9*seed-1)*m := by
  let v := 2^(exponent s-64)-1
  have pos := Nat.two_pow_pos (exponent s-64)
  have e : 64+(exponent s-64)=exponent s := by unfold exponent; omega
  have form : parent s=seed+2^64*v := by
    have power : (2:ℕ)^64*(v+1)=2^(exponent s) := by
      rw [show v+1=2^(exponent s-64) by dsimp [v]; omega, ← pow_add, e]
    rw [Nat.mul_add, Nat.mul_one] at power
    have h := full s
    unfold seed
    omega
  let m := 2^(64-j)*v
  have f : parent s = seed+2^j*m := by
    dsimp only [m]; rw [←Nat.mul_assoc, ←pow_add, Nat.add_sub_of_le hj, form]
  refine ⟨m,f,?_,?_⟩
  · rw [f,shortcutIterate_add_pow]
  · have u : 9*parent s-1=(9*seed-1)+2^j*(9*m) := by
      rw [f, Nat.mul_add, show 9*(2^j*m)=2^j*(9*m) by ring]
      have p : 0<9*seed := by decide
      omega
    rw [u, shortcutIterate_add_pow]
    ring

private def prefixCheck (j : ℕ) : Bool :=
  let x := T^[j] seed
  let y := T^[j] (9*seed-1)
  let l := shortcutSlope j seed
  let r := 9*shortcutSlope j (9*seed-1)
  decide (2<y ∧ seed≤2^64*y ∧ 2^j≤2^64*r ∧
    ((x<y ∧ l≤r) ∨ (y<x ∧ r≤l)))

private theorem prefix_ok : (List.range 65).all prefixCheck = true := by decide +kernel

private theorem early (s j : ℕ) (hj : j≤64) :
    let b := parent s
    let y := T^[j] (9*b-1)
    2<y ∧ b≤2^64*y ∧ T^[j] b ≠ y := by
  obtain ⟨m,f,lo,hi⟩ := lifts s j hj
  obtain ⟨pos,base,slope,order⟩ := of_decide_eq_true
    (List.all_eq_true.mp prefix_ok j (List.mem_range.mpr (by omega)))
  dsimp only
  rw [lo,hi]
  refine ⟨by omega,?_,?_⟩
  · rw [f,Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right m slope)
  · rcases order with ⟨x,h⟩ | ⟨x,h⟩
    · exact (Nat.add_lt_add_of_lt_of_le x (Nat.mul_le_mul_right m h)).ne
    · exact (Nat.add_lt_add_of_lt_of_le x (Nat.mul_le_mul_right m h)).ne'

private theorem at64 (s : ℕ) :
    T^[64] (parent s) < T^[64] (9*parent s-1) ∧
    T^[64] (9*parent s-1)+1=2^(exponent s-64)*(9*3^42) := by
  obtain ⟨m,form,lo,hi⟩ := lifts s 64 (by decide)
  have ord : T^[64] seed < T^[64] (9*seed-1) := by decide +kernel
  have coeff : shortcutSlope 64 seed ≤ 9*shortcutSlope 64 (9*seed-1) := by decide +kernel
  constructor
  · rw [lo,hi]; exact Nat.add_lt_add_of_lt_of_le ord (Nat.mul_le_mul_right m coeff)
  · have sum := full s
    rw [form, show seed+2^64*m+12268=2^64*(m+1) by unfold seed; omega,
      show exponent s=64+(exponent s-64) by unfold exponent; omega, pow_add] at sum
    have hm := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 64) sum
    rw [hi,←hm]
    have one : T^[64] (9*seed-1)+1=9*3^42 := by decide +kernel
    have many : 9*shortcutSlope 64 (9*seed-1)=9*3^42 := by decide +kernel
    rw [many,Nat.add_mul]
    omega

theorem bounds (s j : ℕ) (hj : j ≤ max 768 (parent s).log2) :
    let b := parent s
    let y := shortcutStep^[j] (9*b-1)
    2<y ∧ b≤2^64*y ∧ shortcutStep^[j] b ≠ y := by
  by_cases small : j≤64
  · exact early s j small
  have pos : 0<parent s := by
    have bal := full s
    have size : (2:ℕ)^835 ≤ 2^(exponent s) :=
      Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)
    have init : 12268 < (2:ℕ)^835 := by decide +kernel
    omega
  have log : (parent s).log2<exponent s := (Nat.log2_lt pos.ne').mpr (by have h:=full s; omega)
  have cap : j ≤ exponent s := hj.trans (max_le (by unfold exponent; omega) log.le)
  obtain ⟨lead,form⟩ := at64 s
  obtain ⟨lt,grow⟩ := odd_lead _ _ _ _ (by decide) form lead (j-64) (by omega)
  rw [← iterate_add_apply, ← iterate_add_apply, show j-64+64=j by omega] at lt
  rw [← iterate_add_apply, show j-64+64=j by omega] at grow
  obtain ⟨yp,old,_⟩ := early s 64 (by decide)
  exact ⟨yp.trans_le grow,old.trans (Nat.mul_le_mul_left _ grow),lt.ne⟩

#print axioms parent_congr
#print axioms cofinal
#print axioms bounds

end CollatzConjecture.Row224HeightTenSurvivorCofinal

namespace CollatzConjecture.Row224HeightTenSurvivorDonor

open Function EvenCoverActualParent
open private donor314 from Collatz.Community.Ledger.Row224HeightTenCriterion
open private sourcePrice from Collatz.Community.Ledger.Row224Height10SingleGate

def parent (q : ℕ) : ℕ := 2147471380+19327352832*q

def donor (q : ℕ) : ℕ := 1572850+14155776*q

private theorem meetings (q : ℕ) :
    shortcutStep^[25] (parent q)=shortcutStep^[13] (donor q) ∧
    shortcutStep^[31] (9*parent q-1)=shortcutStep^[19] (9*donor q-1) := by
  have loB : parent q=2147471380+2^25*(576*q) := by unfold parent; omega
  have loC : donor q=1572850+2^13*(1728*q) := by unfold donor; omega
  have hiB : 9*parent q-1=19327242419+2^31*(81*q) := by unfold parent; omega
  have hiC : 9*donor q-1=14155649+2^19*(243*q) := by unfold donor; omega
  constructor
  · rw [loB,loC,shortcutIterate_add_pow,shortcutIterate_add_pow]
    simp only [show shortcutStep^[25] 2147471380=1259705 by decide +kernel,
      show shortcutStep^[13] 1572850=1259705 by decide +kernel,
      show shortcutSlope 25 2147471380=19683 by decide +kernel,
      show shortcutSlope 13 1572850=6561 by decide +kernel]
    ring
  · rw [hiB,hiC,shortcutIterate_add_pow,shortcutIterate_add_pow]
    simp only [show shortcutStep^[31] 19327242419=177146 by decide +kernel,
      show shortcutStep^[19] 14155649=177146 by decide +kernel,
      show shortcutSlope 31 19327242419=19683 by decide +kernel,
      show shortcutSlope 19 14155649=6561 by decide +kernel]
    ring

private theorem price (q : ℕ) : W (donor q) < W (parent q) := by
  let i := 5461+49152*q
  have formC : donor q=82+288*i := by unfold donor i; omega
  have low : ¬2^22∣46+162*i := by
    intro h
    obtain ⟨m,hm⟩ := (by decide : (16:ℕ)∣2^22).trans h
    dsimp only [i] at hm
    omega
  have eight : 8∣46+162*i := by
    refine ⟨110591+995328*q,?_⟩
    unfold i
    omega
  have phase : i%4≠3 := by unfold i; omega
  have wC := donor314 i low eight phase
  rw [←formC] at wC
  have formB : parent q=Row224Height10SingleGate.B (29126+2^18*q) := by
    unfold parent Row224Height10SingleGate.B
    omega
  have wB : 81000*parent q≤W (parent q) := by rw [formB]; exact sourcePrice _
  calc
    W (donor q) = 243000 * donor q := wC
    _ < 81000 * parent q := by unfold donor parent; omega
    _ ≤ W (parent q) := wB

/-- One low row-314 donor pays this full height-ten binary cylinder at W1. -/
theorem callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (q : ℕ) (below : TriplingAgreementBelowWith W P (parent q)) :
    P (parent q) ↔ P (9*parent q-1) := by
  have along (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨l,r⟩ := meetings q
  have step : P (donor q) ↔ P (9*donor q-1) :=
    below _ (by unfold donor; omega) (by unfold donor; omega) (price q)
  have lc := along 13 (donor q)
  have rp := along 31 (9*parent q-1)
  rw [←l] at lc
  rw [r] at rp
  exact ((along 25 (parent q)).trans lc.symm).trans
    (step.trans ((along 19 (9*donor q-1)).trans rp.symm))

def Selected (k : ℕ) : Prop := k%67108864=7456497

instance (k : ℕ) : Decidable (Selected k) := by unfold Selected; infer_instance

theorem callback_index {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ) (hit : Selected k)
    (below : TriplingAgreementBelowWith W P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  change k%67108864=7456497 at hit
  let q := k/67108864
  have shape : 244+288*k=parent q := by unfold parent q; omega
  rw [shape] at below ⊢
  exact callback hp q below

#print axioms callback_index

end CollatzConjecture.Row224HeightTenSurvivorDonor

namespace CollatzConjecture.Row224HeightTenCriterion

open Function TriplingNineStackedThree EvenCoverActualParent
open ExactEvenGateCriterion (accepts)
open ExactEvenGatePrice (rate last)
open Row224LowerTwoRun (Test)
open Row224HeightTenExactResidual (SingleGate survivor survivorIndex survivorParameter
  survivor_facts not_exact_of_floor)
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option exponentiation.threshold 1024
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

/-- Every member of the signed family survives the three-route criterion
at every dyadic depth and is admitted by the fourth donor test. -/
theorem progression_gain (s : ℕ) :
    ∃ k t, Row224HeightTenSurvivorCofinal.parent s=244+288*k ∧
      k=241+256*t ∧ t%27=22 ∧
      2^10 ∣ 56+72*k ∧ ¬2^11 ∣ 56+72*k ∧ ¬2^19 ∣ 56+72*k ∧
      accepts (244+288*k)=false ∧ SeparateWalletCriterion.passes (244+288*k)=false ∧
      ¬Test (244+288*k) ∧ SingleGate k=false ∧ (∀ d, ¬Extra d k) ∧
      Row224HeightTenSurvivorDonor.Selected k := by
  let B := Row224HeightTenSurvivorCofinal.parent s
  have base : Row224HeightTenSurvivorCofinal.parent 0=survivor := by decide +kernel
  have all : B ≡ survivor [MOD 2^31*3^9] := by
    simpa only [base,B,Row224HeightTenSurvivorCofinal.period]
      using Row224HeightTenSurvivorCofinal.parent_congr s
  obtain ⟨b₀, t₀, _, _, _, _, _, _, _, _, _, _, t₀mod, _, _⟩ := survivor_facts
  have raw : B%73728=69652 :=
    Eq.trans (all.of_dvd (by decide : (73728:ℕ)∣2^31*3^9))
      (by decide +kernel : survivor%73728=69652)
  let t := B/73728
  have bform : B=69652+73728*t := by
    simpa only [t,raw] using (Nat.mod_add_div B 73728).symm
  let k := 241+256*t
  have form : B=244+288*k := by dsimp [k]; omega
  have tc := all.of_dvd (by decide : (73728*2187:ℕ)∣2^31*3^9)
  rw [bform,t₀] at tc
  have teq : t%2187=survivorParameter%2187 :=
    Nat.ModEq.mul_left_cancel' (by decide : (73728:ℕ)≠0)
      (Nat.ModEq.add_left_cancel' 69652 tc)
  have tres : t%2187=1399 := teq.trans t₀mod
  have t27 : t%27=22 := by omega
  have t9 : t%9=4 := by omega
  have kc := all.of_dvd (by decide : (288*67108864:ℕ)∣2^31*3^9)
  rw [form,b₀] at kc
  have kphase : k ≡ survivorIndex [MOD 67108864] :=
    Nat.ModEq.mul_left_cancel' (by decide : (288:ℕ)≠0) (Nat.ModEq.add_left_cancel' 244 kc)
  have k₁ : k%1048576≠426481 := by
    have h := kphase.of_dvd (by decide : (1048576:ℕ)∣67108864)
    exact fun e => (by decide +kernel : survivorIndex%1048576≠426481) (Eq.trans h.symm e)
  have k₂ : k%16777216≠15733489 := by
    have h := kphase.of_dvd (by decide : (16777216:ℕ)∣67108864)
    exact fun e => (by decide +kernel : survivorIndex%16777216≠15733489) (Eq.trans h.symm e)
  have newDonor : Row224HeightTenSurvivorDonor.Selected k :=
    Eq.trans kphase (by decide +kernel : survivorIndex%67108864=7456497)
  have k₃ : k%2304≠497 := by dsimp [k]; omega
  have phase12 : k%12=5 := by dsimp [k]; omega
  have calcHeight : 56+72*k=2^10*(17+18*t) := by dsimp [k]; omega
  have height : 2^10∣56+72*k := ⟨_,calcHeight⟩
  have exactHeight : ¬2^11∣56+72*k := by rw [calcHeight]; omega
  have lo : ¬2^19∣56+72*k := fun h => exactHeight ((by decide : (2:ℕ)^11∣2^19).trans h)
  have no39 : ¬2^39∣56+72*k := fun h => lo ((by decide : (2:ℕ)^19∣2^39).trans h)
  have rankForm : W B=81000*B := by
    rw [form]
    change ThreeLow224RankWindow.W 1 (244+288*k)=_
    rw [scaled224 1 k no39,low224 k lo,residueRank_224,
      ite_eq_right (by omega : k%12≠9),Nat.mul_one,←Nat.mul_assoc]
  have nc : ∀ j ≤ max 768 B.log2, EvenCoverParentDensity.contact B j=false := by
    intro j hj
    obtain ⟨above, _, different⟩ := Row224HeightTenSurvivorCofinal.bounds s j hj
    unfold EvenCoverParentDensity.contact
    rw [decide_eq_false_iff_not]
    exact fun h => h.elim different (fun h => h.elim
      (fun e => (Nat.not_lt_of_ge e.2.le) above)
      (fun e => (Nat.not_lt_of_ge (e.2.le.trans (by decide))) above))
  have floor : ∀ j ≤ max 768 B.log2, W B≤rate*last (shortcutStep^[j] (9*B-1)) := by
    intro j hj
    let y := shortcutStep^[j] (9*B-1)
    obtain ⟨above, bound, _⟩ := Row224HeightTenSurvivorCofinal.bounds s j hj
    change 2<y at above
    have endpoint : y≤last y := by unfold last; omega
    rw [rankForm]
    calc
      81000*B ≤ 81000*(2^64*y) := Nat.mul_le_mul_left _ bound
      _ = (81000*2^64)*y := by rw [Nat.mul_assoc]
      _ ≤ rate*y := Nat.mul_le_mul_right _ (by decide +kernel)
      _ ≤ rate*last y := Nat.mul_le_mul_left _ endpoint
  have bot : Bottom B := by rw [form]; exact Or.inl (by omega)
  obtain ⟨miss,sepMiss⟩ := not_exact_of_floor bot nc floor
  have rejectDonor : ¬Test B := by
    intro hit
    have bad := Row224InverseTerminal.test_phase hit.1
    have phase := all.of_dvd (by decide : (729:ℕ)∣2^31*3^9)
    exact (by decide +kernel : survivor%729≠514) (Eq.trans phase.symm bad)
  have noSingle : SingleGate k=false := by
    cases h : SingleGate k
    · rfl
    · exfalso
      unfold SingleGate at h
      split at h
      · obtain ⟨p, _, yes⟩ := List.any_eq_true.mp h
        have addr := of_decide_eq_true yes
        have ratio : (k-241)/256=t := by dsimp [k]; omega
        rw [ratio] at addr
        have red := Nat.mod_mod_of_dvd t (dvd_mul_right 9 (2^p.1))
        rw [addr,t9] at red
        omega
      · exact Bool.noConfusion h
  have noTernary : ¬Row224HeightTenTernaryWallet.SelectedIndex k := by
    rintro ⟨_, selected⟩
    have ratio : k/256=t := by dsimp [k]; omega
    rw [ratio,← Row224HeightTenTernaryWallet.selected_period t,tres] at selected
    exact (by decide +kernel : ¬Row224HeightTenTernaryWallet.Selected 1399) selected
  have noExtra (d : ℕ) : ¬Extra d k := by
    rintro (ternary | returns | dyadic)
    · exact noTernary ternary
    · exact returns.elim k₁ k₂
    · exact k₃ dyadic.1
  rw [form] at miss sepMiss rejectDonor
  exact ⟨k,t,form,rfl,t27,height,exactHeight,lo,miss,sepMiss,rejectDonor,noSingle,noExtra,newDonor⟩

/-- Arbitrarily large callers receive the fourth-route gain. -/
theorem unbounded_remaining (M : ℕ) :
    ∃ k t, M<244+288*k ∧ k=241+256*t ∧ t%27=22 ∧
      2^10 ∣ 56+72*k ∧ ¬2^11 ∣ 56+72*k ∧ ¬2^19 ∣ 56+72*k ∧
      accepts (244+288*k)=false ∧ SeparateWalletCriterion.passes (244+288*k)=false ∧
      ¬Test (244+288*k) ∧ SingleGate k=false ∧ (∀ d, ¬Extra d k) ∧
      Row224HeightTenSurvivorDonor.Selected k := by
  obtain ⟨s,large⟩ := Row224HeightTenSurvivorCofinal.cofinal M
  obtain ⟨k,t,form,rest⟩ := progression_gain s
  exact ⟨k,t,form ▸ large,rest⟩

#print axioms progression_gain
#print axioms unbounded_remaining

end CollatzConjecture.Row224HeightTenCriterion

namespace CollatzConjecture.Row224HeightTenDonorCriterion

open Function EvenCoverActualParent
open ExactEvenGateCriterion (accepts)
open Row224LowerTwoRun (Test)
open Row224HeightTenExactResidual (SingleGate survivorIndex)
open Row224HeightTenCriterion (Extra Target target_iff)
open Row224HeightTenSurvivorDonor (Selected)

set_option exponentiation.threshold 1024
set_option maxRecDepth 15000

/-- The fourth height-ten purchase, added to the previous three-route
criterion, with the same wallet and the same normal forms. -/
def Remaining (d : ℕ) (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) → ¬Test (244+288*k) →
    ¬SingleGate k → ¬Extra d k → ¬Selected k →
    TriplingAgreementBelowWith W P (244+288*k) → Target P k) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
    ¬accepts (82+288*h) → TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))

theorem criterion (d : ℕ) {P : ℕ→Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ n, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining d P := by
  rw [Row224HeightTenCriterion.criterion d hp]
  constructor
  · rintro ⟨lo,mid,hi⟩
    exact ⟨fun k guard wallet donor single extra _ => lo k guard wallet donor single extra,mid,hi⟩
  · rintro ⟨lo,mid,hi⟩
    refine ⟨?_,mid,hi⟩
    intro k guard wallet donor single extra below
    by_cases new : Selected k
    · exact (target_iff hp k below).mpr
        (Row224HeightTenSurvivorDonor.callback_index hp k new below)
    · exact lo k guard wallet donor single extra new below

theorem collatz_iff_remaining (d : ℕ) :
    (∀ n, 0<n → ReachesOne n) ↔ Remaining d ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  constructor
  · intro global
    apply (criterion d inv).mp
    intro n hn _
    exact iff_of_true (global n hn) (global (9*n-1) (by omega))
  · intro residual n hn
    have agreement := (criterion d inv).mpr residual
    exact TriplingNineStackedThree.collatz_of
      (fun b pos unit _ _ _ => agreement b pos unit) n hn

theorem cofinal_strict_gain (M : ℕ) :
    ∃ k t, M<244+288*k ∧ k=241+256*t ∧ t%27=22 ∧
      2^10 ∣ 56+72*k ∧ ¬2^11 ∣ 56+72*k ∧ ¬2^19 ∣ 56+72*k ∧
      accepts (244+288*k)=false ∧ ¬Test (244+288*k) ∧
      SingleGate k=false ∧ (∀ d, ¬Extra d k) ∧ Selected k := by
  obtain ⟨k,t,large,form,phase,height,exactHeight,guard,old,_,noDonor,noSingle,noExtra,new⟩ :=
    Row224HeightTenCriterion.unbounded_remaining M
  exact ⟨k,t,large,form,phase,height,exactHeight,guard,old,noDonor,noSingle,noExtra,new⟩

theorem previous_survivor_paid {P : ℕ→Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P (244+288*survivorIndex)) :
    Target P survivorIndex :=
  (target_iff hp survivorIndex below).mpr
    (Row224HeightTenSurvivorDonor.callback_index hp survivorIndex (by decide +kernel) below)

#print axioms criterion
#print axioms collatz_iff_remaining
#print axioms cofinal_strict_gain
#print axioms previous_survivor_paid

end CollatzConjecture.Row224HeightTenDonorCriterion

namespace CollatzConjecture.Row224HeightTenNextSurvivor

open Function TriplingNineStackedThree EvenCoverActualParent
open ExactEvenGateCriterion (accepts)
open ExactEvenGatePrice (rate last)
open Row224LowerTwoRun (Test)
open Row224HeightTenExactResidual (SingleGate not_exact_of_floor)
open private scan not_accepted from Collatz.Community.Ledger.Row224LowerTwoRun
open private scanExact scan_floor from Collatz.Community.Ledger.Row224HeightTenCriterion
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option exponentiation.threshold 1024
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

def parent : ℕ := 2^810-782316
def index : ℕ := (parent-244)/288
def parameter : ℕ := (parent-69652)/73728

theorem coordinates :
    parent=244+288*index ∧ parent=69652+73728*parameter ∧ index=241+256*parameter ∧
      2^10∣56+72*index ∧ ¬2^11∣56+72*index := by
  decide +kernel

theorem phases :
    parameter%2187=1075 ∧ parameter%27=22 ∧ parameter%262144=145624 ∧
      parameter%65536=14552 ∧ parent%729=388 := by
  decide +kernel

private theorem rank_eq : W parent=81000*parent := by
  have low19 : ¬2^19∣56+72*index := by decide +kernel
  have low39 : ¬2^39∣56+72*index := by decide +kernel
  rw [coordinates.1]
  change ThreeLow224RankWindow.W 1 (244+288*index)=_
  rw [scaled224 1 index low39,low224 index low19,residueRank_224,
    ite_eq_right (by decide : index%12≠9),Nat.mul_one,←Nat.mul_assoc]

private theorem old_wallet_misses :
    accepts parent=false ∧ SeparateWalletCriterion.passes parent=false := by
  have floor : ∀ j ≤ max 768 parent.log2,
      W parent≤rate*last (shortcutStep^[j] (9*parent-1)) := by
    rw [rank_eq]
    have ok : scanExact (81000*parent) (max 768 parent.log2+1) (9*parent-1)=true := by
      decide +kernel
    exact fun j hj => scan_floor ok j (by omega)
  have oldMiss : EvenCoverParentDensity.Accepted parent=false :=
    not_accepted (by decide +kernel)
  have nc : ∀ j ≤ max 768 parent.log2, EvenCoverParentDensity.contact parent j=false := by
    intro j hj
    cases found : EvenCoverParentDensity.contact parent j
    · rfl
    · have yes : EvenCoverParentDensity.Accepted parent=true := Bool.or_eq_true_iff.mpr
        (Or.inr (List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),found⟩))
      rw [oldMiss] at yes
      contradiction
  exact not_exact_of_floor (.inl (by decide +kernel)) nc floor

theorem facts (d : ℕ) :
    ¬2^19∣56+72*index ∧ accepts (244+288*index)=false ∧
      SeparateWalletCriterion.passes (244+288*index)=false ∧
      ¬Test (244+288*index) ∧ SingleGate index=false ∧
      ¬Row224HeightTenCriterion.Extra d index ∧ parameter%262144≠29126 := by
  have noDonor : ¬Test parent := by
    intro hit
    exact (by decide +kernel : parent%729≠514) (Row224InverseTerminal.test_phase hit.1)
  have noExtra : ¬Row224HeightTenCriterion.Extra d index := by
    rintro (ternary|recurrence|dyadic)
    · exact (by decide +kernel : ¬Row224HeightTenTernaryWallet.SelectedIndex index) ternary
    · exact (by decide +kernel : ¬Row224HeightTenRecurrence.Selected index) recurrence
    · exact (by decide +kernel : index%2304≠497) dyadic.1
  rw [←coordinates.1]
  exact ⟨by decide +kernel,old_wallet_misses.1,old_wallet_misses.2,noDonor,
    by decide +kernel,noExtra,by decide +kernel⟩

theorem fourth_miss : ¬Row224HeightTenSurvivorDonor.Selected index := by
  decide +kernel

#print axioms coordinates
#print axioms phases
#print axioms facts
#print axioms fourth_miss

end CollatzConjecture.Row224HeightTenNextSurvivor
