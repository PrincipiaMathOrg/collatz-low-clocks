import Collatz.Community.Ledger.PairedHalfBlock
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A seven-step visitor to the phase-six cycle and a joint count
using the actual odd labels of 1062882 consecutive lifts. -/

namespace CollatzConjecture.PairedJoint

private theorem pow_parity {a m : ℕ} (e : ℕ) (sq : a^2 ≡ 1 [MOD m]) :
    a^e ≡ a^(e%2) [MOD m] := by
  have h := (sq.pow (e/2)).mul_left (a^(e%2))
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div, one_pow, Nat.mul_one] at h
  exact h

private theorem align_eight {H n q j l : ℕ} (eq : 2^H*n = 44486+3^13*q)
    (good : n%24=17 ∨ n%24=19) (align : H+1062882*j=11*l+6) :
    (3^(7*l+4)*(81*n))%8=1 := by
  have hn : 2^(H%2)*n ≡ 2 [MOD 3] := by
    refine ((pow_parity H (by decide : 2^2 ≡ 1 [MOD 3])).symm.mul_right n).trans ?_
    rw [eq]
    change (44486 + 1594323*q)%3 = 2
    omega
  have hp := (pow_parity (7*l+4) (by decide : 3^2 ≡ 1 [MOD 8])).mul_right (81*n)
  unfold Nat.ModEq at hn hp
  rw [hp, show (7*l+4)%2 = H%2 by omega]
  rcases (show H%2=0 ∨ H%2=1 by omega) with h | h <;>
    rw [h] at hn ⊢ <;> simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul] at hn ⊢ <;> omega

-- Multiplication by 121 cycles through the sixteen residues that are 1 modulo 8.
private theorem align_128 {x u : ℕ} (step : 3^u ≡ 121 [MOD 128]) (hx : x%8=1) :
    ∃ k : Fin 16, (3^(u*k.val)*x)%128=81 := by
  have cover : ∀ r : Fin 16, ∃ k : Fin 16, (121^k.val*(8*r.val+1))%128=81 := by
    decide +kernel
  obtain ⟨k,hk⟩ := cover ⟨(x%128)/8, by omega⟩
  have rep : x ≡ 8*((x%128)/8)+1 [MOD 128] := by unfold Nat.ModEq; omega
  refine ⟨k, ?_⟩
  rw [Nat.pow_mul]
  exact Eq.trans ((step.pow k.val).mul rep) hk

/-- A bounded shift by full height periods aligns both clock conditions. -/
theorem choose_clock {H n q : ℕ} (eq : 2^H*n = 44486+3^13*q)
    (good : n%24=17 ∨ n%24=19) :
    ∃ j l : ℕ, j<176 ∧ H+1062882*j=11*l+6 ∧ (3^(7*l+4)*(81*n))%128=81 := by
  let j := (3*H+4)%11
  let l := (H+1062882*j)/11
  have align : H+1062882*j=11*l+6 := by unfold l j; omega
  have step : 3^(7*1062882) ≡ 121 [MOD 128] := by
    rw [Nat.ModEq, ← Nat.powMod_def]
    decide +kernel
  obtain ⟨k,hk⟩ := align_128 step (align_eight eq good align)
  refine ⟨j+11*k.val, l+1062882*k.val, by unfold j; omega, by omega, ?_⟩
  rw [show 7*(l+1062882*k.val)+4 = 7*1062882*k.val+(7*l+4) by omega,
    Nat.pow_add, Nat.mul_assoc]
  exact hk

end CollatzConjecture.PairedJoint


namespace CollatzConjecture.PairedJoint
open Function

private def oddFactor : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, b => oddFactor k (shortcutStep b) * (if b%2 = 0 then 1 else 3)

/-- On a residue class modulo 2^k, the k-step map is affine in the quotient. -/
private theorem affine (k z b : ℕ) :
    shortcutStep^[k] (2^k*z+b) = oddFactor k b * z + shortcutStep^[k] b := by
  induction k generalizing z b with
  | zero => simp [oddFactor]
  | succ k ih =>
    have step : shortcutStep (2^(k+1)*z+b) =
        2^k*((if b%2 = 0 then 1 else 3)*z) + shortcutStep b := by
      rw [pow_succ, mul_right_comm]
      split
      · rename_i h
        rw [shortcutStep_of_mod_two_eq_zero (by omega),
          shortcutStep_of_mod_two_eq_zero h, one_mul]
        omega
      · rw [shortcutStep_of_mod_two_eq_one (by omega),
          shortcutStep_of_mod_two_eq_one (by omega), mul_left_comm (2^k) 3]
        omega
    rw [iterate_succ_apply, step, ih, oddFactor, mul_assoc, iterate_succ_apply]

private theorem oneLap {x z : ℕ} (h : x+41 = 2048*z) :
    shortcutStep^[11] x + 41 = 2187*z := by
  rw [show x = 2^11*(z-1)+2007 by norm_num; omega, affine,
    show oddFactor 11 2007 = 2187 by rfl, show shortcutStep^[11] 2007 = 2146 by rfl]
  omega

theorem lap {l U x : ℕ} (pos : 0 < U) (start : x+41 = 3*2^(11*l+6)*U) :
    shortcutStep^[11*l+6] x + 17 = 3^(7*l+4)*U := by
  induction l generalizing U x with
  | zero =>
    change x+41 = 192*U at start
    change shortcutStep^[6] x + 17 = 81*U
    rw [show x = 2^6*(3*(U-1))+151 by norm_num; omega, affine,
      show oddFactor 6 151 = 27 by rfl, show shortcutStep^[6] 151 = 64 by rfl]
    omega
  | succ l ih =>
    rw [show 11*(l+1)+6 = 11*l+6+11 by omega] at start ⊢
    rw [pow_add] at start
    rw [iterate_add_apply, show 7*(l+1)+4 = 7*l+4+7 by omega, pow_add, mul_assoc]
    apply ih (by positivity)
    calc
      _ = 2187 * (3*2^(11*l+6)*U) := oneLap (by rw [start]; ring)
      _ = _ := by ring

theorem suffix {x y B : ℕ} (a : x+17=3*B) (b : y+1=B) (md : B%128=27) :
    shortcutStep^[7] x = shortcutStep^[7] y := by
  rw [show x = 2^7*(3*(B/128))+64 by norm_num; omega,
    show y = 2^7*(B/128)+26 by norm_num; omega, affine, affine,
    show oddFactor 7 64 = 3 by rfl, show oddFactor 7 26 = 9 by rfl,
    show shortcutStep^[7] 64 = 2 by rfl, show shortcutStep^[7] 26 = 2 by rfl]
  omega

end CollatzConjecture.PairedJoint



namespace CollatzConjecture.PairedJoint
open Finset PairedHalf PairedHeightOrder HeightHalfCount

private theorem more_periods {H n q : ℕ} (j : ℕ)
    (eq : 2^H*n = 44486+3^13*q) :
    ∃ Q : ℕ, 2^(H+1062882*j)*n = 44486+3^13*Q := by
  have step : 2^(1062882*j) ≡ 1 [MOD 3^13] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one, ← orderOf_dvd_iff_pow_eq_one,order_two]
    exact dvd_mul_right _ _
  have all : 2^(H+1062882*j)*n ≡ 44486 [MOD 3^13] := by
    rw [pow_add,mul_comm (2^H),mul_assoc,eq]
    refine (step.mul_right _).trans ?_
    rw [one_mul, Nat.add_modulus_mul_modEq_iff]
  refine ⟨(2^(H+1062882*j)*n)/3^13,?_⟩
  have val := Nat.mod_add_div (2^(H+1062882*j)*n) (3^13)
  rw [show 2^(H+1062882*j)*n%3^13 = 44486 from all] at val
  exact val.symm

private theorem count_good :
    ((range (2*3^13)).filter (fun n => n%2=1 ∧ n%3≠0 ∧
      (n%24=17 ∨ n%24=19))).card = 265720 := by
  let f := fun r : ℕ => 17+2*(r%2)+24*(r/2)
  have inj : Set.InjOn f (range 265720) := by
    intro x _ y _ e
    dsimp [f] at e
    omega
  have eq : ((range (2*3^13)).filter (fun n => n%2=1 ∧ n%3≠0 ∧
      (n%24=17 ∨ n%24=19))) = (range 265720).image f := by
    ext n
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨lt,_,_,e|e⟩
      · refine ⟨2*(n/24),by omega,?_⟩
        unfold f
        omega
      · refine ⟨2*(n/24)+1,by omega,?_⟩
        unfold f
        omega
    · rintro ⟨r,hr,rfl⟩
      dsimp [f]
      by_cases a : r%2=0 <;> omega
  rw [eq,card_image_of_injOn inj,card_range]

private theorem good_labels (N : ℕ) (f : ℕ → ℕ) (lab : ∀ r, Label (N+r) (f r)) :
    ((range 1062882).filter (fun r => f r%24=17 ∨ f r%24=19)).card = 265720 := by
  let S := range 1062882
  let T := (range (2*3^13)).filter (fun n => n%2=1 ∧ n%3≠0)
  have inj : Set.InjOn f S := by
    intro a ha b hb e
    have xa : a<1062882 := mem_range.mp ha
    have xb : b<1062882 := mem_range.mp hb
    have same := labels_inj (lab a) (e.symm ▸ lab b : Label (N+b) (f a))
    omega
  have sur : S.image f = T := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨r,_,rfl⟩ := mem_image.mp hx
      have h := lab r
      exact mem_filter.mpr ⟨mem_range.mpr h.2.2.1,h.1,h.2.1⟩
    rw [card_image_of_injOn inj]
    unfold T S
    rw [eligible_count,card_range]
    decide
  have cc : (T.filter (fun n => n%24=17 ∨ n%24=19)).card = 265720 := by
    unfold T
    rw [filter_filter]
    simpa only [and_assoc] using count_good
  rw [← sur, filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))] at cc
  exact cc


private theorem spread {N : ℕ} {R : ℕ → Prop}
    (lab : ∀ r : ℕ, ∃ n, Label (N+r) n)
    (step : ∀ h n : ℕ, N ≤ h → Label h n → (n%24=17 ∨ n%24=19) →
      ∃ j : ℕ, j<176 ∧ R (h+1062882*j)) :
    ∃ S : Finset ℕ, S ⊆ range 187067232 ∧ S.card=265720 ∧
      ∀ r ∈ S, R (N+r) := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice lab
  let A := (range 1062882).filter (fun r => f r%24=17 ∨ f r%24=19)
  have choose_j (r : ℕ) : ∃ j : ℕ, r ∈ A → j<176 ∧ R (N+r+1062882*j) := by
    by_cases H : r ∈ A
    · obtain ⟨j,p⟩ := step _ _ (Nat.le_add_right N r) (hf r) (mem_filter.mp H).2
      exact ⟨j,fun _ => p⟩
    exact ⟨0,fun h => (H h).elim⟩
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice choose_j
  let s := fun r => r+1062882*j r
  have bound (r) (h : r ∈ A) : r<1062882 := mem_range.mp (mem_filter.mp h).1
  have inj : Set.InjOn s A := by
    intro x hx y hy e
    have bx := bound x hx
    have by' := bound y hy
    dsimp [s] at e
    omega
  refine ⟨A.image s,?_,(card_image_of_injOn inj).trans (good_labels N f hf),?_⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    have b := bound r hr
    have c := (hj r hr).1
    dsimp [s]
    omega
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    unfold s
    rw [← add_assoc]
    exact (hj r hr).2


open Function PairedInitialClocks PairedCollisionPrefixes OneFamilyComponentMinimum

private theorem signed_meet {H n l q : ℕ} (pn : 0<n) (large : 16384 ≤ H)
    (eq : 2^H*n = 44486+3^13*q) (phase : H=11*l+6)
    (md : (3^(7*l+4)*(81*n))%128=81) :
    let z := 2^(7*l+3)*(81*n)-1
    0 < z ∧ z < t q ∧
      shortcutStep^[H+18] (m q) = shortcutStep^[7*l+10] z := by
  let B := 3^(7*l+3)*(81*n)
  have pu : 0 < 81*n := by omega
  have base : shortcutStep^[11] (m q)+41 = 3*2^(11*l+6)*(81*n) := by
    rw [start_m,← phase, mul_assoc, mul_left_comm (2^H),eq]
    unfold X
    ring
  have eb : 3^(7*l+4)*(81*n) = 3*B := by
    unfold B
    rw [show 7*l+4=7*l+3+1 by omega,pow_succ',mul_assoc]
  have hit : shortcutStep^[H] (shortcutStep^[11] (m q)) + 17 = 3*B := by
    rw [phase,lap pu base,eb]
  rw [eb] at md
  have tail := shortcutIterate_two_pow_mul_sub_one_add_one (7*l+3) pu
  have pos := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show 1 ≤ 7*l+3 by omega)) (show 1 ≤ 81*n by omega)
  have upper := Nat.mul_le_mul_right n (Nat.pow_le_pow_right
    (by decide : 0<(2:ℕ)) (show 7*l+3+4 ≤ H by omega))
  rw [pow_add, mul_right_comm,eq] at upper
  refine ⟨by omega,?_,?_⟩
  · rw [mul_left_comm]
    unfold t
    omega
  · rw [show H+18=7+(H+11) by omega, show 7*l+10=7+(7*l+3) by omega,
        iterate_add_apply,iterate_add_apply,iterate_add_apply]
    exact suffix hit tail (by omega)

/-- The two visitors are ordinary positive starts below t. -/
def Both (h : ℕ) : Prop :=
  ∃ W q v l n : ℕ, 3^17 ≤ W ∧ W < 2*3^17 ∧ 2^h*W = 3603366+3^17*q ∧
    W=2^v*(81*n) ∧ (n%24=17 ∨ n%24=19) ∧ h+v=11*l+6 ∧
    (3^(7*l+4)*(81*n))%128=81 ∧ Tested q ∧
    ¬ ComponentMin (t q) ∧ ¬ ComponentMin (m q) ∧
    let y := 355887+12754584*q
    let z := 2^(7*l+3)*(81*n)-1
    0 < y ∧ y < t q ∧ 0 < z ∧ z < t q ∧
      shortcutStep^[h+v+21] (t q) = shortcutStep^[h+v+5] y ∧
      shortcutStep^[h+v+18] (m q) = shortcutStep^[7*l+10] z

/-- Pointwise exclusion for the prescribed signed phase, with both
ordinary visitors and their exact clocks on this input. -/
theorem aligned {H W q v n l : ℕ} (large : 16384 ≤ H)
    (lo : 3^17 ≤ W) (hi : W < 2*3^17) (id : 2^H*W = 3603366+3^17*q)
    (wn : W=2^v*(81*n)) (good : n%24=17 ∨ n%24=19)
    (phase : H+v=11*l+6) (md : (3^(7*l+4)*(81*n))%128=81) :
    Tested q ∧ ¬ ComponentMin (t q) ∧ ¬ ComponentMin (m q) ∧
    let y := 355887+12754584*q
    let z := 2^(7*l+3)*(81*n)-1
    0 < y ∧ y < t q ∧ 0 < z ∧ z < t q ∧
      shortcutStep^[H+v+21] (t q) = shortcutStep^[H+v+5] y ∧
      shortcutStep^[H+v+18] (m q) = shortcutStep^[7*l+10] z := by
  have eq : 2^(H+v)*n = 44486+3^13*q := by
    rw [wn, ← mul_assoc, ← pow_add, mul_left_comm] at id
    omega
  obtain ⟨py,ly,hy⟩ := PairedHalf.visit (H+v) n q (t q) eq
    (by omega) rfl (start_t q)
  obtain ⟨pz,lz,hz⟩ := signed_meet (by omega : 0<n)
    (by omega : 16384 ≤ H+v) eq phase md
  have pair := tested large lo hi id
  refine ⟨pair,?_,?_,py,ly,pz,lz,hy,hz⟩
  · exact fun a => (a _ py ⟨H+v+21,H+v+5,hy⟩).not_gt ly
  · exact fun a => (a _ pz ⟨H+v+18,7*l+10,hz⟩).not_gt (lz.trans pair.order)

theorem shifted {h n : ℕ} (hh : 16384 ≤ h) (lab : Label h n)
    (good : n%24=17 ∨ n%24=19) :
    ∃ j : ℕ, j<176 ∧ Both (h+1062882*j) := by
  obtain ⟨_,_,_,W,p,v,lo,hi,_,wn,e⟩ := lab
  obtain ⟨j,l,b,phase,md⟩ := choose_clock e good
  obtain ⟨q,eq⟩ := more_periods j e
  let H := h+1062882*j
  have large : 16384 ≤ H := by dsimp [H]; omega
  have he : H+v=h+v+1062882*j := by dsimp [H]; omega
  rw [← he] at eq phase
  have id : 2^H*W=3603366+3^17*q := by
    rw [wn, ← mul_assoc, ← pow_add, mul_left_comm,eq]
    ring
  exact ⟨j,b,W,q,v,l,n,lo,hi,id,wn,good,phase,md,
    aligned large lo hi id wn good phase md⟩

/-- In each block of 187067232 heights at least 265720 exclude both
sources via the two-step and seven-step tests on the same input. -/
theorem joint_block (N : ℕ) (large : 16384 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ range 187067232 ∧ S.card=265720 ∧
      ∀ r ∈ S, Both (N+r) := by
  apply spread
  · intro r
    obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists (N+r)
    exact get_label (q:=q) lo hi eq
  · exact fun _ _ hl => shifted (large.trans hl)

#print axioms aligned
#print axioms shifted
#print axioms joint_block

end CollatzConjecture.PairedJoint
