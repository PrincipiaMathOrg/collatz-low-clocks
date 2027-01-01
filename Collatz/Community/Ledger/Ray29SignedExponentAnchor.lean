import Collatz.Community.Ledger.Ray29MinusSevenLadder
namespace CollatzConjecture.Ray29SignedExponentAnchor
open Function
open Ray29TwoPortSection (buyer)
open private affine lowerAffine upperAffine run along from Collatz.Community.Ledger.Ray29TwoPortSection
open private oddRun from Collatz.Community.Ledger.Ray29MinusSevenLadder
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1600

/-- All named comparisons used by this proof are below this one physical bound. -/
def Bank (P : ℕ → Prop) (n : ℕ) := ∀ t, buyer t < n → (P (buyer t) ↔ P (9*buyer t-1))

private def row (h d c lo hi : ℕ) : Prop :=
  let s := 2^d
  let x := buyer (s-c)
  let dx := 2972033482752*s
  c  ≤  s ∧ 5004055690642 < 2972033482752*c ∧
    2^h ∣ dx ∧ 2^h ∣ 9*dx ∧
    run h x=3^lo-1 ∧ run h (x+dx)=3^lo-1+3^lo ∧
    run h (9*x-1)=3^hi-1 ∧ run h (9*x-1+9*dx)=3^hi-1+3^hi

private instance (h d c lo hi : ℕ) : Decidable (row h d c lo hi) := by
  unfold row; infer_instance

private theorem step {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {n : ℕ} (bank : Bank P n) {h d c lo hi : ℕ} (ok : row h d c lo hi)
    (j q : ℕ) (hq : 0<q) (room : 2972033482752*2^(d+j)*q  ≤  n) :
    P (3^(j+lo)*q-1) ↔ P (3^(j+hi)*q-1) := by
  obtain ⟨fit,small,dl,du,l0,l1,u0,u1⟩ := ok
  let w := 2^j*q
  have wp : 0<w := Nat.mul_pos (Nat.two_pow_pos j) hq
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
  let t := 2^d*w-c
  have ca : c  ≤  2^d*w := fit.trans (Nat.le_mul_of_pos_right _ wp)
  have cash : buyer t < n := by
    have rr : 2972033482752*(2^d*w)  ≤  n := by simpa only [w,pow_add,Nat.mul_assoc] using room
    unfold buyer t
    rw [Nat.mul_sub]
    omega
  have idx : t = 2^d-c+2^d*v := by unfold t; rw [hv,Nat.mul_succ]; omega
  have endval (p : ℕ) : 3^p-1+3^p*v=3^p*w-1 := by
    have pos : 0<3^p := Nat.pow_pos (by decide)
    rw [hv,Nat.mul_succ]; omega
  have left : shortcutStep^[h] (buyer t)=3^lo*w-1 := by
    rw [idx,lowerAffine]
    exact (affine _ _ _ _ _ dl l0 l1 v).trans (endval _)
  have right : shortcutStep^[h] (9*buyer t-1)=3^hi*w-1 := by
    rw [idx,upperAffine]
    exact (affine _ _ _ _ _ du u0 u1 v).trans (endval _)
  have tail (p : ℕ) : P (3^p*w-1) ↔ P (3^(j+p)*q-1) := by
    have eq : 3^p*w=2^j*(3^p*q) := by unfold w; ring
    have tr := along inv j (3^p*w-1)
    rw [eq, oddRun _ _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) hq)] at tr
    simpa only [eq, pow_add, Nat.mul_assoc] using tr
  have a := along inv h (buyer t)
  have b := along inv h (9*buyer t-1)
  rw [left] at a
  rw [right] at b
  exact (a.trans (tail lo)).symm.trans ((bank t cash).trans (b.trans (tail hi)))

private theorem graph (Y : ℕ→Prop) (e : ℕ) (he : 73 ≤ e)
    (three : ∀ j, 76+j ≤ max 85 e → (Y (j+73) ↔ Y (j+76)))
    (four : (Y 80 ↔ Y 84) ∧ (Y 81 ↔ Y 85)) : Y e ↔ Y 73 := by
  have a76 := (three 0 (by omega)).symm
  have a79 := (three 3 (by omega)).symm.trans a76
  have a82 := (three 6 (by omega)).symm.trans a79
  have a85 := (three 9 (by omega)).symm.trans a82
  have a81 := four.2.trans a85
  have a78 := (three 5 (by omega)).trans a81
  have a75 := (three 2 (by omega)).trans a78
  have a84 := (three 8 (by omega)).symm.trans a81
  have a80 := four.1.trans a84
  have a77 := (three 4 (by omega)).trans a80
  have a74 := (three 1 (by omega)).trans a77
  have all (m : ℕ) : 73 ≤ m → m ≤ max 85 e → (Y m ↔ Y 73) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro lo hi
      rcases (show m=73 ∨ m=74 ∨ m=75 ∨ 76 ≤ m by omega) with rfl|rfl|rfl|big
      · rfl
      · exact a74
      · exact a75
      · have link := (three (m-76) (by omega)).symm
        rw [show m-76+76=m by omega] at link
        exact link.trans (ih (m-76+73) (by omega) (by omega) (by omega))
  exact all e he (le_max_right ..)

/-- Two explicit named ticket families identify all exponents at or above 73. -/
theorem anchor {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (bank : Bank P n) (q e : ℕ) (hq : 0<q) (he : 73 ≤ e)
    (cap : 3^11*2^(max (e+72) 167)*q  ≤  n) :
    P (3^e*q-1) ↔ P (2^73*q-1) := by
  have room {d j : ℕ} (h : 24+d+j  ≤  max (e+72) 167) :
      2972033482752*2^(d+j)*q  ≤  n := by
    have eq : 2972033482752*2^(d+j)=3^11*2^(24+d+j) := by
      rw [show 24+d+j=24+(d+j) by omega, pow_add 2 24 (d+j), ← Nat.mul_assoc]
      rfl
    rw [eq]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0<2) h))).trans cap
  have lhs := graph (fun z => P (3^z*q-1)) e he
  have four (j : ℕ) (hj : j ≤ 1) :=
    step inv bank (show row 166 142 40288 80 84 by decide +kernel) j q hq (room (by omega))
  have core := lhs (fun j hj => step inv bank (show row 148 124 321 73 76 by decide +kernel)
      j q hq (room (by omega))) ⟨four 0 (by decide), four 1 (by decide)⟩
  have last := along inv 73 (2^73*q-1)
  rw [oddRun _ _ hq] at last
  exact core.trans last.symm


abbrev source701 (q : ℕ) := buyer (Ray29MinusSevenLadder.index 491 q)

private theorem source_size (q : ℕ) (hq : 0<q) :
    2972033482752*2^700*q ≤ source701 q := by
  unfold source701 buyer Ray29MinusSevenLadder.index
  have a : 2^210*(2^491*q)=2^701*q := by rw [←Nat.mul_assoc]; rfl
  rw [a,Nat.mul_sub,←Nat.mul_assoc]
  omega

theorem two_ports {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ)
    (hq : 0<q) (bank : Bank P (source701 q)) :
    (P (source701 q) ↔ P (2^73*q-1)) ∧
    (P (9*source701 q-1) ↔ P (2^73*q-1)) := by
  have bound := source_size q hq
  have edge := step inv bank (show row 214 190 222 115 153 by decide +kernel)
    510 q hq bound
  have lower := anchor inv bank q 625 hq (by decide) (le_trans
    (Nat.mul_le_mul_right q (by decide +kernel)) bound)
  have upper := anchor inv bank q 622 hq (by decide) (le_trans
    (Nat.mul_le_mul_right q (by decide +kernel)) bound)
  have contact := Ray29MinusSevenLadder.contacts 491 q hq
  have a := along inv (491+234) (source701 q)
  have b := along inv (491+234) (9*source701 q-1)
  change shortcutStep^[491+234] (source701 q)=_ ∧
     shortcutStep^[491+234] (9*source701 q-1)=_ at contact
  rw [contact.1] at a
  rw [contact.2] at b
  exact ⟨a.trans (edge.symm.trans lower), b.trans upper⟩

theorem final_charge (q : ℕ) (hq : 0<q) :
    0<2^73*q-1 ∧ (3*2^669)*(3*(2^73*q-1)+1) ≤ 7*source701 q := by
  unfold source701 buyer Ray29MinusSevenLadder.index
  rw [show 2^210*(2^491*q)=2^701*q by rw [←Nat.mul_assoc]; rfl,
    Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_sub, ← Nat.mul_assoc]
  omega
end CollatzConjecture.Ray29SignedExponentAnchor
