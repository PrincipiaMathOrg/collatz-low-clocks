import Collatz.Community.Ledger.PairedCollisionPrefixes
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

/-! The −5, −7, −10 cycle gives a small visitor at a cost of three steps per two odd steps. Independently, the eleven signed phases and powers of 505 cover each admissible residue once. The two product counts use common height offsets. -/

namespace CollatzConjecture.SuffixThree

private theorem pow505_iff (e : ℕ) :
    (505 : ZMod 4096)^e = 1 ↔ Nat.powMod 505 e 4096 = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' (505^e) 1 4096
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← Nat.powMod_def,
    Nat.mod_eq_of_lt (by decide : 1 < 4096)] at h
  exact h

private theorem order505 : orderOf (505 : ZMod 4096) = 512 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 8)
  · rw [pow505_iff]
    decide +kernel
  · rw [pow505_iff]
    decide +kernel

private theorem phase_inj {x : ℕ} (hx : Nat.Coprime 4096 x) {r s : Fin 512}
    (h : 505^r.val*x ≡ 505^s.val*x [MOD 4096]) : r = s := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.cancel_right_of_coprime hx)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at he
  apply Fin.ext
  refine pow_injOn_Iio_orderOf ?_ ?_ he
  · rw [Set.mem_Iio, order505]
    exact r.isLt
  · rw [Set.mem_Iio, order505]
    exact s.isLt

-- The low three bits are fixed, so the upper nine bits index all possible lifts.
private theorem phase_lift {x a : ℕ} (hx : Nat.Coprime 4096 x) (ha : a < 4096)
    (h8 : x%8 = a%8) : ∃ t : Fin 512, (505^t.val*x)%4096 = a := by
  let f : Fin 512 → Fin 512 := fun t => ⟨((505^t.val*x)%4096)/8, by omega⟩
  have low (t : Fin 512) : (505^t.val*x)%8 = a%8 := by
    have h := ((show 505 ≡ 1 [MOD 8] by decide).pow t.val).mul_right x
    rw [one_pow, one_mul] at h
    exact Eq.trans h h8
  have inj : Function.Injective f := by
    intro r s hrs
    have hd : ((505^r.val*x)%4096)/8 = ((505^s.val*x)%4096)/8 := congrArg Fin.val hrs
    apply phase_inj hx
    unfold Nat.ModEq
    have hr := low r
    have hs := low s
    omega
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective inj ⟨a/8, by omega⟩
  have hd : ((505^t.val*x)%4096)/8 = a/8 := congrArg Fin.val ht
  have hr := low t
  exact ⟨t, by omega⟩

private theorem phase_shift {x a u : ℕ} (step : 3^u ≡ 505 [MOD 4096])
    (hx : Nat.Coprime 4096 x) (ha : a < 4096) (h8 : x%8 = a%8) :
    ∃ t : Fin 512, (3^(u*t.val)*x)%4096 = a := by
  obtain ⟨t, ht⟩ := phase_lift hx ha h8
  refine ⟨t, ?_⟩
  rw [Nat.pow_mul]
  exact Eq.trans ((step.pow t.val).mul_right x) ht

private theorem pow_three_parity (e : ℕ) : 3^e ≡ 3^(e%2) [MOD 8] := by
  have h := ((show 3^2 ≡ 1 [MOD 8] by decide).pow (e/2)).mul_left (3^(e%2))
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div, one_pow, Nat.mul_one] at h
  exact h

/-- Every compatible phase modulo 4096 occurs in the first 5632 height shifts. -/
theorem choose_phase {H U i a k : ℕ} (hi : i<11) (ha : a<4096)
    (au : a%8 = (3^H*U*3^((i+k+1)%2))%8) (po : U%2=1) :
    ∃ j l : ℕ, j<5632 ∧ H+1062882*j=11*l+i ∧ (3^(7*l+k+1)*U)%4096=a := by
  let j := (3*H+8*i)%11
  let l := (H+1062882*j)/11
  have align : H+1062882*j=11*l+i := by unfold l j; omega
  have hx : Nat.Coprime 4096 (3^(7*l+k+1)*U) := by
    have odd : Odd U := Nat.odd_iff.mpr po
    exact ((show Nat.Coprime 4096 3 by decide).pow_right _).mul_right
      (odd.coprime_two_left.pow_left 12)
  have h8 : (3^(7*l+k+1)*U)%8 = a%8 := by
    rw [au, Nat.mul_right_comm (3^H), ← Nat.pow_add]
    have hp := pow_three_parity (7*l+k+1)
    rw [show (7*l+k+1)%2 = (H+(i+k+1)%2)%2 by omega] at hp
    exact (hp.trans (pow_three_parity _).symm).mul_right U
  have step : 3^(7*1062882) ≡ 505 [MOD 4096] := by
    rw [Nat.ModEq, ← Nat.powMod_def]
    decide +kernel
  obtain ⟨t, ht⟩ := phase_shift step hx ha h8
  refine ⟨j+11*t.val, l+1062882*t.val, by unfold j; omega, by omega, ?_⟩
  rw [show 7*(l+1062882*t.val)+k+1 = 7*1062882*t.val+(7*l+k+1) by omega,
    Nat.pow_add, Nat.mul_assoc]
  exact ht

end CollatzConjecture.SuffixThree

namespace CollatzConjecture.SuffixThree
open Function

/-- Two odd steps fix the offset 1. The other three offsets form a cycle
with two odd steps and one even step. -/
private def period (p : ℕ) := if p=1 then 2 else 3

private theorem stepOne {x z : ℕ} (h : x+1 = 2*z) : shortcutStep x + 1 = 3*z := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem stepFive {x z : ℕ} (h : x+5 = 2*z) : shortcutStep x + 7 = 3*z := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem stepSeven {x z : ℕ} (h : x+7 = 2*z) : shortcutStep x + 10 = 3*z := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem stepTen {x z : ℕ} (h : x+10 = 2*z) : shortcutStep x + 5 = z := by
  rw [shortcutStep_of_mod_two_eq_zero (by omega)]
  omega

private theorem block {p x z : ℕ} (offset : p=1 ∨ p=5 ∨ p=7 ∨ p=10)
    (h : x+p = 2^(period p)*z) : shortcutStep^[period p] x + p = 9*z := by
  rcases offset with rfl | rfl | rfl | rfl
  · change x+1 = 4*z at h
    change shortcutStep (shortcutStep x) + 1 = 9*z
    have a := stepOne (x := x) (z := 2*z) (by omega)
    have b := stepOne (x := shortcutStep x) (z := 3*z) (by omega)
    omega
  · change x+5 = 8*z at h
    change shortcutStep (shortcutStep (shortcutStep x)) + 5 = 9*z
    have a := stepFive (x := x) (z := 4*z) (by omega)
    have b := stepSeven (x := shortcutStep x) (z := 6*z) (by omega)
    exact stepTen (by omega)
  · change x+7 = 8*z at h
    change shortcutStep (shortcutStep (shortcutStep x)) + 7 = 9*z
    have a := stepSeven (x := x) (z := 4*z) (by omega)
    have b := stepTen (x := shortcutStep x) (z := 6*z) (by omega)
    have c := stepFive (x := shortcutStep (shortcutStep x)) (z := 3*z) (by omega)
    omega
  · change x+10 = 8*z at h
    change shortcutStep (shortcutStep (shortcutStep x)) + 10 = 9*z
    have a := stepTen (x := x) (z := 4*z) (by omega)
    have b := stepFive (x := shortcutStep x) (z := 2*z) (by omega)
    have c := stepSeven (x := shortcutStep (shortcutStep x)) (z := 3*z) (by omega)
    omega

private theorem cycles {p r x z : ℕ} (offset : p=1 ∨ p=5 ∨ p=7 ∨ p=10)
    (h : x+p = 2^(period p*r)*z) :
    shortcutStep^[period p*r] x + p = 3^(2*r)*z := by
  induction r generalizing x z with
  | zero => simpa using h
  | succ r ih =>
    rw [Nat.mul_succ, pow_add] at h
    rw [Nat.mul_succ, iterate_add_apply, Nat.mul_succ, pow_add, mul_assoc]
    apply ih
    calc
      _ = 9 * (2^(period p*r)*z) := block offset (by rw [h]; ring)
      _ = _ := by ring

theorem tiny {H e U t p : ℕ} (big : 16384 ≤ H) (exp : 40 ≤ e)
    (margin : 3*e+32 ≤ 2*H) (pos : 0<U) (lim : 2^H*U < 16*t)
    (offset : p=1 ∨ p=5 ∨ p=7 ∨ p=10) :
    ∃ y j : ℕ, 0<y ∧ y<t ∧ shortcutStep^[j] y + p = 3^e*U := by
  have _height := big -- The exponent margin alone supplies enough room in H.
  let r := e/2
  let j := period p*r
  let N := 2^j*(3^(e%2)*U)
  have bounds : 2 ≤ period p ∧ period p ≤ 3 := by
    unfold period
    split <;> omega
  have hj : 4 ≤ j ∧ j+6 ≤ H := by
    have lo := Nat.mul_le_mul_right r bounds.1
    have hi := Nat.mul_le_mul_right r bounds.2
    dsimp [j, r] at *
    omega
  have large : p < N := by
    calc
      p < 2^4 := by norm_num; omega
      _ ≤ 2^j := Nat.pow_le_pow_right (by omega) hj.1
      _ ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
  have small : 16*N ≤ 2^H*U := by
    have rem : 16*3^(e%2) ≤ 2^6 := by
      rcases (show e%2=0 ∨ e%2=1 by omega) with h | h <;> rw [h] <;> decide
    calc
      16*N = 2^j*(16*3^(e%2))*U := by unfold N; ring
      _ ≤ 2^j*2^6*U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rem)
      _ = 2^(j+6)*U := by rw [pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.2)
  refine ⟨N-p, j, by omega, by omega, ?_⟩
  calc
    _ = 3^(2*r)*(3^(e%2)*U) := cycles (r := r) offset (Nat.sub_add_cancel large.le)
    _ = _ := by rw [← mul_assoc, ← pow_add, show 2*r + e%2 = e by unfold r; omega]

end CollatzConjecture.SuffixThree

namespace CollatzConjecture.SuffixThree

open Finset

/-- Count selected entries in each row of a rectangle, using an injective
indexing of the rectangle to keep the row images disjoint. -/
private theorem count_rows {m n b K : ℕ} {A : Finset ℕ} {P : ℕ → Prop}
    (sub : A ⊆ range m) (f : ℕ → ℕ → ℕ)
    (bound : ∀ i < m, ∀ j < n, f i j < b)
    (inj : ∀ i < m, ∀ u < m, ∀ j < n, ∀ v < n, f i j = f u v → i = u ∧ j = v)
    (k : ℕ → ℕ) (count : ∑ i ∈ A, k i = K)
    (rows : ∀ i ∈ A, ∃ t : Finset ℕ, t ⊆ range n ∧ t.card = k i ∧ ∀ j ∈ t, P (f i j)) :
    ∃ s : Finset ℕ, s ⊆ range b ∧ s.card = K ∧ ∀ x ∈ s, P x := by
  let t (i : ℕ) := if h : i ∈ A then (rows i h).choose else ∅
  have ht (i : ℕ) (hi : i ∈ A) :
      t i ⊆ range n ∧ (t i).card = k i ∧ ∀ j ∈ t i, P (f i j) := by
    unfold t
    rw [dite_eq_left hi]
    exact (rows i hi).choose_spec
  let row (i : ℕ) := (t i).image (f i)
  have unique {i u j v : ℕ} (hi : i ∈ A) (hu : u ∈ A) (hj : j ∈ t i) (hv : v ∈ t u)
      (eq : f i j = f u v) : i = u ∧ j = v :=
    inj i (mem_range.mp (sub hi)) u (mem_range.mp (sub hu))
      j (mem_range.mp ((ht i hi).1 hj)) v (mem_range.mp ((ht u hu).1 hv)) eq
  have disj : (A : Set ℕ).PairwiseDisjoint row := by
    intro i hi u hu ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, eq⟩ := mem_image.mp hy
    exact ne (unique hi hu hj hv eq.symm).1
  have spec (x : ℕ) (hx : x ∈ A.biUnion row) : x ∈ range b ∧ P x := by
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact ⟨mem_range.mpr (bound _ (mem_range.mp (sub hi)) _ (mem_range.mp ((ht i hi).1 hj))),
      (ht i hi).2.2 j hj⟩
  refine ⟨A.biUnion row, fun x hx => (spec x hx).1, ?_, fun x hx => (spec x hx).2⟩
  rw [card_biUnion disj, ← count]
  apply sum_congr rfl
  intro i hi
  have h : Set.InjOn (f i) (t i) := fun _ hj _ hv eq => (unique hi hi hj hv eq).2
  exact (card_image_of_injOn h).trans (ht i hi).2.1

/-- In rows belonging to A, all entries satisfy R. In every row we have
1206 entries satisfying S. Count the union and intersection separately. -/
theorem blocks (R S : ℕ → Prop) (A : Finset ℕ) (sub : A ⊆ range 1062882)
    (card : A.card = 531441)
    (all : ∀ r ∈ A, ∀ j : ℕ, j < 5632 → R (r + 1062882 * j))
    (visits : ∀ r < 1062882, ∃ t : Finset ℕ, t ⊆ range 5632 ∧ t.card = 1206 ∧
      ∀ j ∈ t, S (r + 1062882 * j)) :
    (∃ s : Finset ℕ, s ⊆ range 5986151424 ∧ s.card = 531441 * (5632 + 1206) ∧
      ∀ x ∈ s, R x ∨ S x) ∧
    (∃ s : Finset ℕ, s ⊆ range 5986151424 ∧ s.card = 531441 * 1206 ∧
      ∀ x ∈ s, R x ∧ S x) := by
  let f (r j : ℕ) := r + 1062882 * j
  have bound : ∀ r < 1062882, ∀ j < 5632, f r j < 5986151424 := by
    unfold f
    intros
    omega
  have inj : ∀ r < 1062882, ∀ u < 1062882, ∀ j < 5632, ∀ v < 5632,
      f r j = f u v → r = u ∧ j = v := by
    unfold f
    intros
    constructor <;> omega
  constructor
  · let k (r : ℕ) := if r ∈ A then 5632 else 1206
    refine count_rows (Subset.refl (range 1062882)) f bound inj k ?_ ?_
    · have a : ∑ r ∈ A, k r = A.card * 5632 :=
        sum_const_nat fun _ hr => ite_eq_left hr
      have b : ∑ r ∈ range 1062882 \ A, k r = (range 1062882 \ A).card * 1206 :=
        sum_const_nat fun _ hr => ite_eq_right (mem_sdiff.mp hr).2
      rw [← sum_sdiff sub, a, b, card_sdiff_of_subset sub, card_range, card]
    · intro r hr
      by_cases h : r ∈ A
      · exact ⟨range 5632, Subset.refl _, (card_range _).trans (ite_eq_left h).symm,
          fun j hj => Or.inl (all r h j (mem_range.mp hj))⟩
      · obtain ⟨t, st, ct, hit⟩ := visits r (mem_range.mp hr)
        exact ⟨t, st, ct.trans (ite_eq_right h).symm, fun j hj => Or.inr (hit j hj)⟩
  · refine count_rows sub f bound inj (fun _ => 1206) ?_ ?_
    · rw [sum_const_nat (m := 1206) (fun _ _ => rfl), card]
    · intro r hr
      obtain ⟨t, st, ct, hit⟩ := visits r (mem_range.mp (sub hr))
      exact ⟨t, st, ct, fun j hj => ⟨all r hr j (mem_range.mp (st hj)), hit j hj⟩⟩

/-- Place 256 consecutive blocks starting at N. -/
theorem repeat256 (R : ℕ → Prop) (K N : ℕ)
    (ok : ∀ n ≥ N, ∃ s : Finset ℕ, s ⊆ range 5986151424 ∧ s.card = K ∧
      ∀ x ∈ s, R (n + x)) :
    ∃ s : Finset ℕ, s ⊆ range 1532454764544 ∧ s.card = 256 * K ∧ ∀ x ∈ s, R (N + x) := by
  refine count_rows (n := 5986151424) (Subset.refl (range 256))
    (fun i j => 5986151424 * i + j) ?_ ?_ (fun _ => K) ?_ ?_
  · intros
    omega
  · intros
    constructor <;> omega
  · rw [sum_const_nat (m := K) (fun _ _ => rfl), card_range]
  · intro i _
    obtain ⟨s, hs, cs, hit⟩ := ok (N + 5986151424 * i) (by omega)
    exact ⟨s, hs, cs, fun j hj => by rw [← Nat.add_assoc]; exact hit j hj⟩

end CollatzConjecture.SuffixThree

namespace CollatzConjecture.SuffixThree
#print axioms choose_phase
#print axioms tiny
#print axioms blocks
#print axioms repeat256
end CollatzConjecture.SuffixThree
