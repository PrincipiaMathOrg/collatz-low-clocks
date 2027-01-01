import Collatz.Community.Ledger.PairedCollisionPrefixes
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CollatzConjecture.PairedHeightOrder

private theorem two_pow_iff (d : ℕ) :
    (2 : ZMod (3^13)) ^ d = 1 ↔ Nat.powMod 2 d (3^13) = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' (2^d) 1 (3^13)
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← Nat.powMod_def,
    Nat.mod_eq_of_lt (by decide : 1 < 3^13)] at h
  exact h

theorem order_two : orderOf (2 : ZMod (3^13)) = 1062882 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · exact (two_pow_iff _).mpr (by decide +kernel)
  · intro p hp hd
    change p ∣ 2 * 3^12 at hd
    have h : p = 2 ∨ p = 3 := by
      rcases hp.dvd_mul.mp hd with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    rcases h with rfl | rfl <;> rw [Ne, two_pow_iff] <;> decide +kernel

private theorem same_residue_of_le {h H W q Q : ℕ} (le : h ≤ H)
    (a : 2^h * W = 3603366 + 3^17*q) (b : 2^H * W = 3603366 + 3^17*Q) :
    h % 1062882 = H % 1062882 := by
  have ha : 2^h * W ≡ 3603366 [MOD 3^17] := by rw [a, Nat.add_modulus_mul_modEq_iff]
  have hb : 2^H * W ≡ 3603366 [MOD 3^17] := by rw [b, Nat.add_modulus_mul_modEq_iff]
  have hc : 2^(H-h) * 3603366 ≡ 1 * 3603366 [MOD 3^17] := by
    refine (ha.symm.mul_left _).trans ?_
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel le, one_mul]
    exact hb
  -- Cancelling the common residue removes precisely 3^4 from the modulus.
  have hd : 2^(H-h) ≡ 1 [MOD 3^13] := hc.cancel_right_div_gcd (by decide)
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at he
  apply (Nat.modEq_iff_dvd' le).mpr
  rw [← order_two]
  exact orderOf_dvd_of_pow_eq_one he

/-- Two heights realizing the same scaled residue for one W differ by a full period. -/
theorem same_residue {h H W q Q : ℕ}
    (a : 2^h * W = 3603366 + 3^17*q) (b : 2^H * W = 3603366 + 3^17*Q) :
    h % 1062882 = H % 1062882 := by
  rcases le_total h H with le | le
  · exact same_residue_of_le le a b
  · exact (same_residue_of_le le b a).symm

end CollatzConjecture.PairedHeightOrder

/-! Count the odd labels coprime to three, and the subset in classes 5 and 7
modulo 12. Each count uses only one period and the final six residues. -/

namespace CollatzConjecture.HeightHalfCount

open Finset

private theorem count_succ (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((range (n + 1)).filter p).card =
      ((range n).filter p).card + (if p n then 1 else 0) := by
  rw [range_add_one, filter_insert]
  split
  · exact card_insert_of_notMem (by simp)
  · exact (Nat.add_zero _).symm

private theorem count_periods (p : ℕ → Prop) [DecidablePred p]
    (d : ℕ) (hp : ∀ n, p (d + n) ↔ p n) (k r : ℕ) :
    ((range (d * k + r)).filter p).card =
      k * ((range d).filter p).card + ((range r).filter p).card := by
  have step (n : ℕ) : ((range (d + n)).filter p).card =
      ((range d).filter p).card + ((range n).filter p).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, count_succ, count_succ p n, ih, Nat.add_assoc]
      simp only [hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (d * k), Nat.add_assoc, step, ih, Nat.succ_mul]
    omega

/-- The label 0 is excluded by the parity test. -/
theorem eligible_count :
    ((range (2 * 3^13)).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0)).card =
      2 * 3^12 := by
  have h := count_periods (fun n => n % 2 = 1 ∧ n % 3 ≠ 0) 12
    (by intro n; omega) (3^12 / 2) 6
  exact h.trans (by decide)

/-- Exactly half of the eligible labels have residue 5 or 7 modulo 12. -/
theorem core_count :
    ((range (2 * 3^13)).filter (fun n =>
      n % 2 = 1 ∧ n % 3 ≠ 0 ∧ (n % 12 = 5 ∨ n % 12 = 7))).card =
      3^12 := by
  have h := count_periods (fun n =>
    n % 2 = 1 ∧ n % 3 ≠ 0 ∧ (n % 12 = 5 ∨ n % 12 = 7)) 12
    (by intro n; omega) (3^12 / 2) 6
  exact h.trans (by decide)

end CollatzConjecture.HeightHalfCount

namespace CollatzConjecture.PairedHalf
open Function

private theorem signs (H : ℕ) :
    (2^H%3 = 1 ∧ 3^H%4 = 1) ∨ (2^H%3 = 2 ∧ 3^H%4 = 3) := by
  induction H with
  | zero => decide
  | succ H ih =>
    rw [pow_succ,pow_succ]
    rcases ih with ⟨e,f⟩ | ⟨e,f⟩
    · right; constructor <;> omega
    · left; constructor <;> omega

private theorem ends (H n q : ℕ) (eq : 2^H*n = 44486+3^13*q)
    (good : n%12=5 ∨ n%12=7) : (3^(H+3)*n)%4 = 3 := by
  have rem : 2^H*n%3 = 2 := by rw [eq]; omega
  rw [Nat.mul_mod] at rem
  rw [pow_add, mul_assoc, Nat.mul_mod]
  rcases signs H with ⟨e,f⟩|⟨e,f⟩ <;> rw [e] at rem <;> rw [f] <;>
    norm_num at rem ⊢ <;> omega

private theorem two_steps (u v B : ℕ) (a : u+1=3*B) (b : v+1=B) (md : B%4=3) :
    shortcutStep^[2] u = shortcutStep^[2] v := by
  change shortcutStep (shortcutStep u) = shortcutStep (shortcutStep v)
  rw [shortcutStep_of_mod_two_eq_zero (n:=u) (by omega),
      shortcutStep_of_mod_two_eq_zero (n:=v) (by omega),
      shortcutStep_of_mod_two_eq_zero (by omega),
      shortcutStep_of_mod_two_eq_one (by omega)]
  omega

/-- A lift with odd part 5 or 7 modulo 12 forces a smaller visitor to t.
The visitor has the same affine formula on all selected lifts. -/
theorem visit (H n q t : ℕ) (eq : 2^H*n = 44486+3^13*q)
    (good : n%12=5 ∨ n%12=7)
    (id : t = 394983+14155776*q)
    (st : shortcutStep^[19] t + 1 = 3603366+3^17*q) :
    let y := 355887+12754584*q
    0 < y ∧ y < t ∧ shortcutStep^[H+21] t = shortcutStep^[H+5] y := by
  have pos : 0 < n := by omega
  have tn : shortcutStep^[19] t + 1 = 2^H*(81*n) := by
    rw [st,mul_left_comm,eq]
    ring
  have yn : 355887+12754584*q = 2^(H+3)*n-1 := by
    rw [pow_add, mul_right_comm, eq]
    omega
  have ta : shortcutStep^[H] (shortcutStep^[19] t) + 1 = 3*(3^(H+3)*n) := by
    rw [show shortcutStep^[19] t = 2^H*(81*n)-1 by omega,
      shortcutIterate_two_pow_mul_sub_one_add_one _ (by positivity),pow_add]
    ring
  have ya := shortcutIterate_two_pow_mul_sub_one_add_one (H+3) pos
  refine ⟨by omega,by omega,?_⟩

  rw [yn, show H+21 = 2+(H+19) by omega, show H+5 = 2+(H+3) by omega,
    iterate_add_apply,iterate_add_apply,iterate_add_apply]
  exact two_steps _ _ _ ta ya (ends H n q eq good)

end CollatzConjecture.PairedHalf

namespace CollatzConjecture.PairedHalf
open Finset PairedHeightOrder HeightHalfCount

private theorem factor (w : ℕ) (pw : 0 < w) :
    ∃ v n : ℕ, n%2=1 ∧ w=2^v*n := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases ev : w%2=0
    · obtain ⟨v,n,odd,e⟩ := ih (w/2) (by omega) (by omega)
      refine ⟨v+1,n,odd,?_⟩
      rw [pow_succ',mul_assoc,← e]
      omega
    exact ⟨0,w,by omega,by simp⟩

def Label (h n : ℕ) : Prop :=
  n%2=1 ∧ n%3≠0 ∧ n<2*3^13 ∧
  ∃ W q v : ℕ, 3^17 ≤ W ∧ W < 2*3^17 ∧ 2^h*W = 3603366+3^17*q ∧
    W=2^v*(81*n) ∧ 2^(h+v)*n = 44486 + 3^13*q

theorem get_label {h W q : ℕ} (lo : 3^17 ≤ W) (hi : W < 2*3^17)
    (eq : 2^h*W = 3603366+3^17*q) : ∃ n, Label h n := by
  have co : Nat.Coprime 81 (2^h) := Nat.Coprime.pow_right h (by decide)
  have div : 81 ∣ W := co.dvd_of_dvd_mul_left (by rw [eq]; omega)
  obtain ⟨w,rfl⟩ := div
  obtain ⟨v,n,on,ew⟩ := factor w (by omega)
  have wn : 81*w = 2^v*(81*n) := by rw [ew]; ring
  have ne : 2^(h+v)*n = 44486+3^13*q := by
    rw [wn, ← mul_assoc, ← pow_add, mul_left_comm] at eq
    omega
  have unit : n%3 ≠ 0 := by
    intro he
    have hh : 2^(h+v)*n%3=0 := by rw [Nat.mul_mod,he]; simp
    rw [ne] at hh
    omega
  have bd : n<2*3^13 := by
    have := Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^v)
    omega
  exact ⟨n,on,unit,bd,81*w,q,v,lo,hi,eq,wn,ne⟩

private theorem unique_scale {v w n : ℕ}
    (lo : 3^17 ≤ 2^v*n) (hi : 2^w*n < 2*3^17) : w ≤ v := by
  by_contra! h
  have p := Nat.mul_le_mul_right n (Nat.pow_le_pow_right
    (by decide : 0<(2:ℕ)) (show v+1 ≤ w by omega))
  rw [pow_succ',mul_assoc] at p
  omega

theorem labels_inj {h H n : ℕ} (s : Label h n) (t : Label H n) :
    h%1062882 = H%1062882 := by
  obtain ⟨_,_,_,_,q,v,lo,hi,a,rfl,_⟩ := s
  obtain ⟨_,_,_,_,Q,w,lo',hi',b,rfl,_⟩ := t
  obtain rfl : v=w := Nat.le_antisymm (unique_scale lo' hi) (unique_scale lo hi')
  exact same_residue a b

/-- In each complete block exactly half the normalized odd labels
fall in the two sufficient residue classes. -/
theorem count_labels (N : ℕ) (f : ℕ → ℕ) (lab : ∀ r, Label (N+r) (f r)) :
    ((range 1062882).filter (fun r => f r%12=5 ∨ f r%12=7)).card = 531441 := by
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
  have cc : (T.filter (fun n => n%12=5 ∨ n%12=7)).card = 3^12 := by
    unfold T
    rw [filter_filter]
    simpa only [and_assoc] using core_count
  rw [← sur, filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))] at cc
  exact cc

end CollatzConjecture.PairedHalf


namespace CollatzConjecture.PairedHalf
open Finset PairedInitialClocks PairedCollisionPrefixes
open OneFamilyComponentMinimum TriplingOneFamilySparseRequests

/-- A fixed positive affine visitor below t. The meeting is inside the
extended rectangle in which t and m themselves are disjoint. -/
def Hit (h : ℕ) : Prop :=
  ∃ W q v : ℕ, 3^17 ≤ W ∧ W < 2*3^17 ∧ 2^h*W=3603366+3^17*q ∧ Tested q ∧
    ¬ ComponentMin (t q) ∧
    let y := 355887+12754584*q
    0 < y ∧ y < t q ∧ h+v+21 ≤ (t q).size+18 ∧
    shortcutStep^[h+v+21] (t q) = shortcutStep^[h+v+5] y ∧
    drops (t q) ((t q).size+18) (t q) = false ∧
    drops (m q) ((m q).size+18) (m q) = false ∧
    ∀ i ≤ (t q).size+18, ∀ j ≤ (m q).size+18,
      shortcutStep^[i] (t q) ≠ shortcutStep^[j] (m q)

private theorem clock_bound {h W v n q : ℕ} (hh : 16384 ≤ h)
    (lo : 3^17 ≤ W) (hi : W<2*3^17) (eq : 2^h*W=3603366+3^17*q)
    (wn : W=2^v*(81*n)) (pn : 0<n) : h+v+21 ≤ (t q).size+18 := by
  have bv : v ≤ 21 := by
    by_contra! hv
    have e := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hv)
      (by omega : 81 ≤ 81*n)
    rw [← wn] at e
    omega
  have bs : h+23 < (t q).size := by
    by_contra! sh
    have ht := Nat.size_le.mp sh
    rw [pow_add] at ht
    unfold t at ht
    have l := Nat.mul_le_mul_left (2^h) lo
    rw [eq] at l
    have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤h)
    omega
  omega

theorem hit_of_label {h n : ℕ} (large : 16384 ≤ h) (lab : Label h n)
    (good : n%12=5 ∨ n%12=7) : Hit h := by
  obtain ⟨_,_,_,W,q,v,lo,hi,eq,wn,e⟩ := lab
  obtain ⟨py,ty,meet⟩ := visit (h+v) n q (t q) e good rfl (start_t q)
  refine ⟨W,q,v,lo,hi,eq,tested large lo hi eq,?_,py,ty,?_,meet,?_⟩
  · intro least
    exact (least _ py ⟨h+v+21,h+v+5,meet⟩).not_gt ty
  · exact clock_bound large lo hi eq wn (by omega)
  · exact extended (q:=q) (E:=18) (by omega : 5280+264*18 ≤ h) lo hi eq

/-- In every 1062882 successive heights from N onwards, at least
531441 have a smaller representative on the t arm. -/
theorem half_block (N : ℕ) (large : 16384 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ range 1062882 ∧ S.card = 531441 ∧
      ∀ r ∈ S, Hit (N+r) := by
  have labels (r : ℕ) : ∃ n, Label (N+r) n := by
    obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists (N+r)
    exact get_label (q:=q) lo hi eq
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice labels
  refine ⟨_,filter_subset _ _,count_labels N f hf,fun r hr => ?_⟩
  exact hit_of_label (by omega : 16384 ≤ N+r) (hf r) (mem_filter.mp hr).2

#print axioms visit
#print axioms count_labels
#print axioms half_block
end CollatzConjecture.PairedHalf
