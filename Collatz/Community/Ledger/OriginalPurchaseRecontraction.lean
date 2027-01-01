import Collatz.Community.Ledger.TriplingLow0TerminalRecontraction
import Collatz.Community.Ledger.TowerPurchaseCore
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! A direct original-sparse-Below payment for the named common-tower
instances in checked paper rows. The same parent pays both196609 label
prices. The ordinary r,s,h,t clock is unbounded; no Earlier premise or rank
conversion is introduced. Source liveness, all arithmetic input guards and
both prices remain explicit. This proves neither a share of S nor a whole
unrestricted row callback; those and the two global Collatz steps remain open. -/
namespace CollatzConjecture.OriginalPurchaseRecontraction
open private phase_one_clock from Collatz.Community.Ledger.TriplingLow0ContractingPhases
open private append_halves from Collatz.Community.Ledger.TriplingLow0TerminalNormalization
open private oh_run from Collatz.Community.Ledger.TriplingLow0ContractingTail
open private physical_paths from Collatz.Community.Ledger.TriplingLow0OddContractingReturn

private theorem lower_clock (j : ℕ) :
    shortcutStep^[8] (6*(2021+2304*j)-1)=1279+1458*j := by
  have h := shortcutIterate_add_pow 8 12125 (54*j)
  rw [show shortcutStep^[8] 12125=1279 by decide,
    show shortcutSlope 8 12125=27 by decide] at h
  rw [show 6*(2021+2304*j)-1=12125+2^8*(54*j) by omega,h]
  omega

private theorem upper_meet (j : ℕ) :
    shortcutStep^[3] (54*(2021+2304*j)-1)=
      shortcutStep^[3] (18*(2021+2304*j)-1) := by
  have a := shortcutIterate_add_pow 3 109133 (15552*j)
  have b := shortcutIterate_add_pow 3 36377 (5184*j)
  rw [show shortcutStep^[3] 109133=40925 by decide,
    show shortcutSlope 3 109133=3 by decide] at a
  rw [show shortcutStep^[3] 36377=40925 by decide,
    show shortcutSlope 3 36377=9 by decide] at b
  rw [show 54*(2021+2304*j)-1=109133+2^3*(15552*j) by omega,a,
    show 18*(2021+2304*j)-1=36377+2^3*(5184*j) by omega,b]
  omega

private theorem splice (j : ℕ) (hj : j%2=0) :
    shortcutStep^[5] (81*(379+432*j)-5)=
      shortcutStep^[4] (4*(1279+1458*j)-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, j=2*k := ⟨j/2,by omega⟩
  have a := shortcutIterate_add_pow 5 30694 (2187*k)
  have b := shortcutIterate_add_pow 4 5115 (729*k)
  rw [show shortcutStep^[5] 30694=8633 by decide,
    show shortcutSlope 5 30694=9 by decide] at a
  rw [show shortcutStep^[4] 5115=8633 by decide,
    show shortcutSlope 4 5115=27 by decide] at b
  rw [show 81*(379+432*(2*k))-5=30694+2^5*(2187*k) by omega,a,
    show 4*(1279+1458*(2*k))-1=5115+2^4*(729*k) by omega,b]
  omega

private theorem even_index (j r v : ℕ) (hr : 1≤r)
    (factor : 1280+1458*j=2*8^r*v) : j%2=0 := by
  have e : 8^r=8*8^(r-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr,pow_succ]
    ring
  have f : 1280+1458*j=16*(8^(r-1)*v) := by rw [factor,e];ring
  omega

private theorem terminal_clock (j r s h t v z y : ℕ)
    (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=2*8^r*v)
    (tail : 9^(r+1)*v=7+2*4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y)) :
    shortcutStep^[2*t+(3*r+4+2*s+h)] (4*(1279+1458*j)-1)=1+3^t*y := by
  have path := phase_one_clock r s v z vp vo tail
  have form : 4*(1279+1458*j)-1=8*8^r*v-5 := by
    rw [show 8*8^r*v=4*(2*8^r*v) by ring,←factor];omega
  rw [←form,normalize] at path
  have halves := append_halves _ _ _ _ path
  rw [Function.iterate_add_apply,halves,oh_run]

private theorem labels_from_two_original_payments {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s h t v z y : ℕ) (hr : 1≤r) (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=2*8^r*v)
    (tail : 9^(r+1)*v=7+2*4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y))
    (paid_lower : P (1279+1458*j) ↔ P 1)
    (paid_terminal : P (1+3^t*y) ↔ P 1) :
    (P (6*(2021+2304*j)-1) ↔ P (18*(2021+2304*j)-1)) ∧
    (P (6*(2021+2304*j)-1) ↔ P (54*(2021+2304*j)-1)) := by
  have low := TrivialCycleLadder.label_iterate hp 8 (6*(2021+2304*j)-1)
  rw [lower_clock] at low
  have p1 := low.trans paid_lower
  have join := splice j (even_index j r v hr factor)
  have left := TrivialCycleLadder.label_iterate hp 5 (81*(379+432*j)-5)
  have right := TrivialCycleLadder.label_iterate hp 4 (4*(1279+1458*j)-1)
  rw [join] at left
  have path := terminal_clock j r s h t v z y vp vo factor tail normalize
  have final := TrivialCycleLadder.label_iterate hp (2*t+(3*r+4+2*s+h)) (4*(1279+1458*j)-1)
  rw [path] at final
  have physical := (physical_paths j).2
  have enter := TrivialCycleLadder.label_iterate hp 5 (9*(4042+4608*j)-1)
  rw [physical] at enter
  have eq : 9*(4042+4608*j)-1=18*(2021+2304*j)-1 := by omega
  rw [eq] at enter
  have p3 := enter.trans (left.trans (right.symm.trans (final.trans paid_terminal)))
  have a := TrivialCycleLadder.label_iterate hp 3 (54*(2021+2304*j)-1)
  have b := TrivialCycleLadder.label_iterate hp 3 (18*(2021+2304*j)-1)
  rw [upper_meet] at a
  have p9 := a.trans (b.symm.trans p3)
  exact ⟨p1.trans p3.symm,p1.trans p9.symm⟩

theorem q_of_terminal_recontraction {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e : TowerPurchaseCore.Row) (checked : TowerPurchaseCore.rowOK e=true)
    (a j r s h t v z y : ℕ)
    (live : TowerPurchaseCore.Live (e.sA+e.sS*a))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (e.Ba+e.Bs*a))
    (shape : e.za+e.zs*a+1=6*(2021+2304*j)) (multiple : e.m=3 ∨ e.m=9)
    (hr : 1≤r) (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=2*8^r*v)
    (tail : 9^(r+1)*v=7+2*4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y))
    (paid_lower : 196609*(1279+1458*j)≤e.Ba+e.Bs*a)
    (paid_terminal : 196609*(1+3^t*y)≤e.Ba+e.Bs*a) :
    TriplingOneFamilySparseRequests.Q P (e.Ba+e.Bs*a) := by
  have c := checked
  unfold TowerPurchaseCore.rowOK at c
  simp only [Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨cB,hBs⟩,hBm⟩,hBs144⟩,_⟩,_⟩,_⟩ := c
  have sparse := (TowerPurchaseCore.S_of_canon cB hBs hBm hBs144 live).2
  have lower := OneFamilyStepBridge.labels_of_sparse_below hp sparse below
    (by omega : 0<1279+1458*j) paid_lower
  have terminal := OneFamilyStepBridge.labels_of_sparse_below hp sparse below
    (by omega : 0<1+3^t*y) paid_terminal
  have paid := labels_from_two_original_payments hp j r s h t v z y hr vp vo
    factor tail normalize lower terminal
  have lowform : e.za+e.zs*a=6*(2021+2304*j)-1 := by omega
  apply (TowerPurchaseCore.row_sound hp checked a live below).mpr
  change P (e.za+e.zs*a) ↔ P (e.m*(e.za+e.zs*a+1)-1)
  rw [shape,lowform]
  rcases multiple with hm | hm
  · rw [hm,show 3*(6*(2021+2304*j))=18*(2021+2304*j) by ring]
    exact paid.1
  · rw [hm,show 9*(6*(2021+2304*j))=54*(2021+2304*j) by ring]
    exact paid.2

#print axioms q_of_terminal_recontraction
end CollatzConjecture.OriginalPurchaseRecontraction
