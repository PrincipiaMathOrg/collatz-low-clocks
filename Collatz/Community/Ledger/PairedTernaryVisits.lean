import Collatz.Community.Ledger.PairedHalfBlock
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each fixed binary phase visits every residue of the normalized
quotient modulo a power of three exactly once in a full block. -/

namespace CollatzConjecture.PairedShortVisit

private theorem pow_modEq {a p b m : ℕ} (eq : Nat.powMod a p m = b % m) :
    a^p ≡ b [MOD m] := (Nat.powMod_def a p m).symm.trans eq

-- A full period is 1 + 16·3^13 modulo 3^17.
private theorem period :
    2^1062882 ≡ 1 + 3^13*16 [MOD 3^13*81] :=
  pow_modEq (by decide +kernel)

private theorem next_quotient {a : ℕ} (q : ℕ) (ha : 1 ≤ a)
    (hm : a ≡ 1 + 3^13*16 [MOD 3^13*81]) :
    ∃ Q : ℕ, a*(3603366 + 3^17*q) = 3603366 + 3^17*Q ∧ Q ≡ q+29 [MOD 81] := by
  have h : a ≡ 1 [MOD 3^13] := by
    refine (hm.of_dvd (dvd_mul_right _ _)).trans ?_
    rw [Nat.add_modulus_mul_modEq_iff]
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add ha).mp h.symm
  rw [hk] at hm
  have hk16 : k ≡ 16 [MOD 81] :=
    Nat.ModEq.mul_left_cancel' (by decide : 3^13 ≠ 0) (hm.add_left_cancel' 1)
  refine ⟨a*q + 44486*k, ?_, ?_⟩
  · have hb : a*3603366 = 3603366 + 3^17*(44486*k) := by
      rw [hk, add_mul, one_mul, Nat.mul_right_comm, ← mul_assoc,
        show 3^13*3603366 = 3^17*44486 by decide]
    rw [mul_add, hb, Nat.mul_left_comm a, add_assoc, add_comm (3^17*_),
      ← mul_add]
  · have hq : a*q ≡ q [MOD 81] := by
      simpa only [one_mul] using (h.of_dvd (by decide : 81 ∣ 3^13)).mul_right q
    exact hq.add ((hk16.mul_left 44486).trans (by decide))

/-- Each period increases the quotient by 29 modulo 81. -/
theorem step_lift {h W q : ℕ} (j : ℕ) (eq : 2^h*W = 3603366 + 3^17*q) :
    ∃ Q : ℕ, 2^(h+1062882*j)*W = 3603366 + 3^17*Q ∧ Q%81 = (q+29*j)%81 := by
  induction j with
  | zero => exact ⟨q, by simpa using eq, by simp⟩
  | succ j ih =>
    obtain ⟨u, hu, hm⟩ := ih
    obtain ⟨Q, hQ, hr⟩ := next_quotient u (Nat.one_le_pow _ _ (by decide)) period
    refine ⟨Q, ?_, ?_⟩
    · rw [Nat.mul_succ, ← add_assoc, add_comm (h+_), pow_add, mul_assoc, hu, hQ]
    · rw [Nat.mul_succ, ← add_assoc]
      exact hr.trans (Nat.ModEq.add_right 29 hm)

/-- Since 14 is the inverse of 29 modulo 81, one of the first 81 visits has residue 74. -/
theorem select_lift {h W q : ℕ} (eq : 2^h*W = 3603366 + 3^17*q) :
    ∃ j Q : ℕ, j < 81 ∧ 2^(h+1062882*j)*W = 3603366 + 3^17*Q ∧ Q%81 = 74 := by
  let d := 155 - q%81
  let j := 14*d % 81
  have hj : 29*j ≡ d [MOD 81] := by
    refine ((Nat.mod_modEq (14*d) 81).mul_left 29).trans ?_
    rw [← mul_assoc]
    simpa only [one_mul] using (show 29*14 ≡ 1 [MOD 81] by decide).mul_right d
  obtain ⟨Q, hQ, hr⟩ := step_lift j eq
  refine ⟨j, Q, Nat.mod_lt _ (by decide), hQ, hr.trans ?_⟩
  have hd : q%81 + d = 155 := Nat.add_sub_of_le (by omega)
  have hs := (Nat.mod_modEq q 81).symm.add hj
  rw [hd] at hs
  exact hs

end CollatzConjecture.PairedShortVisit


namespace CollatzConjecture.PairedShortVisit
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

/-- Matching the constant terms and slopes suffices on the full progression. -/
private theorem affineMeet {n k x y : ℕ} (t u a v b : ℕ)
    (hx : x = 2^n*(u*t)+a) (hy : y = 2^k*(v*t)+b)
    (slope : oddFactor n a * u = oddFactor k b * v)
    (base : shortcutStep^[n] a = shortcutStep^[k] b) :
    shortcutStep^[n] x = shortcutStep^[k] y := by
  rw [hx, hy, affine, affine, ← mul_assoc, ← mul_assoc, slope, base]

theorem short_hit {q : ℕ} (good : q%81=74) :
    ∃ y : ℕ, 0 < y ∧ y < 394983+14155776*q ∧
      shortcutStep^[16] y = shortcutStep^[5] (394983+14155776*q) := by
  refine ⟨981319199+1073741824*(q/81), by omega, by omega, ?_⟩
  exact affineMeet (q/81) 16384 981319199 35831808 1047922407
    (by norm_num; omega) (by norm_num; omega) rfl rfl

theorem dual_hit {q : ℕ} (good : q%19683=19312) :
    (∃ u : ℕ, 0 < u ∧ u<394983+14155776*q ∧
      shortcutStep^[24] u=shortcutStep^[5] (394983+14155776*q)) ∧
    (∃ v : ℕ, 0 < v ∧ v<3374331+120932352*q ∧
      shortcutStep^[30] v=shortcutStep^[2] (3374331+120932352*q)) := by
  constructor
  · refine ⟨269697190911+274877906944*(q/19683), by omega, by omega, ?_⟩
    exact affineMeet (q/19683) 16384 269697190911 8707129344 273376741095
      (by norm_num; omega) (by norm_num; omega) rfl rfl
  · refine ⟨1618183145471+1649267441664*(q/19683), by omega, by omega, ?_⟩
    exact affineMeet (q/19683) 1536 1618183145471 595077871104 2335448956155
      (by norm_num; omega) (by norm_num; omega) rfl rfl

end CollatzConjecture.PairedShortVisit


namespace CollatzConjecture.PairedShortVisit

open Finset

/-- Take all 81 lifts of each residue in A and one successful lift of each
remaining residue. Encoding the pairs preserves cardinality. -/
theorem combine_count (R : ℕ → Prop) (A : Finset ℕ) (sub : A ⊆ range 1062882)
    (card : A.card = 531441)
    (all : ∀ r ∈ A, ∀ j : ℕ, j < 81 → R (r + 1062882 * j))
    (some_hit : ∀ r < 1062882, ∃ j : ℕ, j < 81 ∧ R (r + 1062882 * j)) :
    ∃ S : Finset ℕ, S ⊆ range 86093442 ∧ S.card = 43578162 ∧ ∀ i ∈ S, R i := by
  let pick (r : ℕ) := (r, if h : r < 1062882 then (some_hit r h).choose else 0)
  have pick_inj : Function.Injective pick := fun _ _ h => congrArg Prod.fst h
  let pairs := (A ×ˢ range 81) ∪ (range 1062882 \ A).image pick
  have disj : Disjoint (A ×ˢ range 81) ((range 1062882 \ A).image pick) := by
    apply disjoint_left.mpr
    intro p hp h
    obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp hr).2 (mem_product.mp hp).1
  have count : pairs.card = 43578162 := by
    unfold pairs
    rw [card_union_of_disjoint disj, card_product, card_image_of_injective _ pick_inj,
      card_sdiff_of_subset sub, card_range, card_range, card]
  let encode (p : ℕ × ℕ) := p.1 + 1062882 * p.2
  have spec (p : ℕ × ℕ) (hp : p ∈ pairs) :
      p.1 < 1062882 ∧ p.2 < 81 ∧ R (encode p) := by
    rcases mem_union.mp hp with h | h
    · obtain ⟨hr, hj⟩ := mem_product.mp h
      exact ⟨mem_range.mp (sub hr), mem_range.mp hj, all _ hr _ (mem_range.mp hj)⟩
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
      have lt := mem_range.mp (mem_sdiff.mp hr).1
      unfold pick
      rw [dite_eq_left lt]
      exact ⟨lt, (some_hit r lt).choose_spec⟩
  have inj : Set.InjOn encode pairs := by
    intro p hp q hq eq
    have a := (spec p hp).1
    have b := (spec q hq).1
    unfold encode at eq
    apply Prod.ext <;> omega
  refine ⟨pairs.image encode, ?_, (card_image_of_injOn inj).trans count, ?_⟩
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hr, hj, _⟩ := spec p hp
    apply mem_range.mpr
    unfold encode
    omega
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact (spec p hp).2.2

end CollatzConjecture.PairedShortVisit



namespace CollatzConjecture.PairedShortVisit
open Finset PairedInitialClocks PairedCollisionPrefixes PairedHalf OneFamilyComponentMinimum

def Removed (h : ℕ) : Prop :=
  ∃ W q, 3^17 ≤ W ∧ W < 2*3^17 ∧ 2^h*W=3603366+3^17*q ∧
    Tested q ∧ ¬ ComponentMin (t q)

private theorem all_lifts {h n : ℕ} (large : 16384 ≤ h) (lab : Label h n)
    (good : n%12=5 ∨ n%12=7) (j : ℕ) : Removed (h+1062882*j) := by
  obtain ⟨hnOdd,nt,bn,W,q,v,lo,hi,id,wn,_⟩ := lab
  obtain ⟨Q,eq,_⟩ := step_lift j id
  have rem : 2^(h+1062882*j+v)*n=44486+3^13*Q := by
    rw [wn,← mul_assoc,← pow_add,mul_left_comm] at eq
    omega
  have again : Label (h+1062882*j) n := ⟨hnOdd,nt,bn,W,Q,v,lo,hi,eq,wn,rem⟩
  obtain ⟨W',q',_,low,up,eq',pair,ex,_⟩ :=
    hit_of_label (by omega : 16384 ≤ h+1062882*j) again good
  exact ⟨W',q',low,up,eq',pair,ex⟩

private theorem one_lift {h n : ℕ} (large : 16384 ≤ h) (lab : Label h n) :
    ∃ j<81, Removed (h+1062882*j) := by
  obtain ⟨_,_,_,W,q,_,lo,hi,id,_⟩ := lab
  obtain ⟨j,Q,b,eq,good⟩ := select_lift id
  obtain ⟨y,py,lt,meet⟩ := short_hit good
  refine ⟨j,b,W,Q,lo,hi,eq,tested (by omega : 16384 ≤ h+1062882*j) lo hi eq,?_⟩
  exact fun least => (least _ py ⟨5,16,meet.symm⟩).not_gt lt

/-- The half test gives all 81 lifts of each successful offset. The
ternary visitor supplies one lift of each of the other offsets. -/
theorem forty_one (N : ℕ) (large : 16384 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ range 86093442 ∧ S.card=43578162 ∧
      ∀ r ∈ S, Removed (N+r) := by
  have labels (r : ℕ) : ∃ n, Label (N+r) n := by
    obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists (N+r)
    exact get_label (q:=q) lo hi eq
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice labels
  apply combine_count (fun r => Removed (N+r)) _ (filter_subset _ _) (count_labels N f hf)
  · intro r hr j _
    rw [← add_assoc]
    exact all_lifts (by omega : 16384 ≤ N+r) (hf r) (mem_filter.mp hr).2 j
  · intro r _
    obtain ⟨j,hj,w⟩ := one_lift (by omega : 16384 ≤ N+r) (hf r)
    exact ⟨j,hj,by rw [← add_assoc]; exact w⟩

#print axioms short_hit
#print axioms dual_hit
#print axioms select_lift
#print axioms forty_one
end CollatzConjecture.PairedShortVisit

namespace CollatzConjecture.PairedMix

variable {P : ℕ}

-- Cubing adds one ternary digit to the precision while retaining leading digit 1.
private theorem period_power (hp : Nat.powMod 2 P (3^14) = 1 + 3^13) (d : ℕ) :
    ∃ u : ℕ, 2^(P*3^d) = 1 + 3^(13+d)*(1+3*u) := by
  induction d with
  | zero =>
    have e := Nat.mod_add_div (2^P) (3^14)
    rw [← Nat.powMod_def, hp] at e
    refine ⟨2^P / 3^14, ?_⟩
    rw [pow_zero, mul_one, add_zero]
    refine e.symm.trans ?_
    ring
  | succ d ih =>
    obtain ⟨u, hu⟩ := ih
    let r := 3^(12+d)*(1+3*u)
    refine ⟨u + (1+3*u)*(r+r^2), ?_⟩
    rw [pow_succ (3 : ℕ) d, ← mul_assoc, pow_mul, hu]
    dsimp only [r]
    ring

private theorem one_step {h W q : ℕ} (hp : Nat.powMod 2 P (3^14) = 1 + 3^13) (d : ℕ)
    (eq : 2^h*W = 3603366 + 3^17*q) :
    ∃ v : ℕ, 2^(h+P*3^d)*W = 3603366 + 3^17*(q+3^d*(2+3*v)) := by
  obtain ⟨u, hu⟩ := period_power hp d
  refine ⟨14828 + 3^12*q + (44486+3^13*q)*u, ?_⟩
  rw [pow_add, mul_comm (2^h), mul_assoc, eq, hu, pow_add]
  ring

private theorem many_steps {h W q : ℕ} (hp : Nat.powMod 2 P (3^14) = 1 + 3^13) (d t : ℕ)
    (eq : 2^h*W = 3603366 + 3^17*q) :
    ∃ v : ℕ, 2^(h+P*3^d*t)*W = 3603366 + 3^17*(q+3^d*(2*t+3*v)) := by
  induction t with
  | zero => exact ⟨0, by simpa using eq⟩
  | succ t ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨w, hw⟩ := one_step hp d hv
    refine ⟨v+w, ?_⟩
    rw [Nat.mul_succ, ← add_assoc, hw]
    ring

-- Choose the next digit of the index using the quotient digits above modulus m.
private theorem digit {x a m : ℕ} (same : x%m = a%m) :
    ∃ t : ℕ, t < 3 ∧ ∀ v : ℕ, (x+m*(2*t+3*v))%(m*3) = a%(m*3) := by
  let t := (x/m + 2*(a/m)) % 3
  refine ⟨t, Nat.mod_lt _ (by decide), ?_⟩
  intro v
  have ht : x/m + (2*t+3*v) ≡ a/m [MOD 3] := by
    unfold Nat.ModEq t
    omega
  have he := (ht.mul_left' m).add_left (a%m)
  rw [mul_add, ← add_assoc, Nat.mod_add_div a m, ← same, Nat.mod_add_div] at he
  exact he

private theorem cover {h W q : ℕ} (hp : Nat.powMod 2 P (3^14) = 1 + 3^13) (d a : ℕ)
    (eq : 2^h*W = 3603366 + 3^17*q) :
    ∃ j Q : ℕ, j < 3^d ∧ 2^(h+P*j)*W = 3603366 + 3^17*Q ∧ Q%3^d = a%3^d := by
  induction d with
  | zero => exact ⟨0, q, by decide, by simpa using eq, by rw [pow_zero, Nat.mod_one, Nat.mod_one]⟩
  | succ d ih =>
    obtain ⟨j, Q, hj, hQ, hr⟩ := ih
    obtain ⟨t, ht, hd⟩ := digit hr
    obtain ⟨v, hv⟩ := many_steps hp d t hQ
    refine ⟨j+3^d*t, Q+3^d*(2*t+3*v), ?_, ?_, ?_⟩
    · rw [pow_succ]
      have bound := Nat.mul_le_mul_left (3^d) (show t ≤ 2 by omega)
      omega
    · rw [mul_add, ← add_assoc, ← mul_assoc P, hv]
    · rw [pow_succ]
      exact hd v

/-- The first 3^d visits along the full period realize every quotient residue modulo 3^d. -/
theorem full_period_permutation {h W q a : ℕ} (d : ℕ)
    (eq : 2^h*W = 3603366 + 3^17*q) (ha : a < 3^d) :
    ∃ j Q : ℕ, j < 3^d ∧ 2^(h+1532454764544*j)*W = 3603366 + 3^17*Q ∧ Q%3^d = a := by
  have hp : Nat.powMod 2 1532454764544 (3^14) = 1 + 3^13 := by decide +kernel
  obtain ⟨j, Q, hj, hQ, hr⟩ := cover hp d a eq
  exact ⟨j, Q, hj, hQ, hr.trans (Nat.mod_eq_of_lt ha)⟩


open PairedInitialClocks PairedShortVisit PairedCollisionPrefixes OneFamilyComponentMinimum

/-- Every fixed joint phase with an admissible signed lift has another
lift in the same phase, ruling out both minima by short inverse paths. -/
theorem dual_phase {h W q : ℕ} (large : 16384 ≤ h)
    (lo : 3^17 ≤ W) (hi : W < 2*3^17)
    (eq : 2^h*W = 3603366 + 3^17*q) :
    ∃ j Q : ℕ, j < 19683 ∧ 2^(h+1532454764544*j)*W=3603366+3^17*Q ∧
      Q%19683=19312 ∧ Tested Q ∧ ¬ComponentMin (t Q) ∧ ¬ComponentMin (m Q) := by
  obtain ⟨j,Q,hj,e,r⟩ := full_period_permutation 9 eq (by decide : 19312<3^9)
  obtain ⟨⟨u,pu,lt,mu⟩,⟨v,pv,lm,mv⟩⟩ := dual_hit r
  refine ⟨j,Q,hj,e,r,tested (by omega : 16384 ≤ h+1532454764544*j) lo hi e,?_,?_⟩
  · exact fun least => (least u pu ⟨5,24,mu.symm⟩).not_gt lt
  · exact fun least => (least v pv ⟨2,30,mv.symm⟩).not_gt lm

#print axioms full_period_permutation
#print axioms dual_phase
end CollatzConjecture.PairedMix


namespace CollatzConjecture.PairedMix

/-- Unique occurrence of each normalized quotient on any full block of lifts.
Here n absorbs the odd part of W after removing 81, and H includes its twos. -/
theorem unique_residue {H n q a : ℕ} (d : ℕ)
    (eq : 2^H*n = 44486 + 3^13*q) (ha : a < 3^d) :
    ∃! j : ℕ, j < 3^d ∧ ∃ Q : ℕ,
      2^(H+1532454764544*j)*n = 44486 + 3^13*Q ∧ Q%3^d = a := by
  have orig : 2^H*(81*n) = 3603366 + 3^17*q := by
    rw [mul_left_comm, eq]
    ring
  have each (x : ℕ) (hx : x < 3^d) : ∃ j : ℕ, j < 3^d ∧ ∃ Q : ℕ,
      2^(H+1532454764544*j)*n = 44486 + 3^13*Q ∧ Q%3^d = x := by
    obtain ⟨j,Q,hj,he,hr⟩ := full_period_permutation d orig hx
    rw [mul_left_comm] at he
    exact ⟨j,hj,Q,by omega,hr⟩
  let f : Fin (3^d) → Fin (3^d) := fun j =>
    ⟨(2^(H+1532454764544*j.val)*n / 3^13)%3^d, Nat.mod_lt _ (by positivity)⟩
  have val {j Q : ℕ} (hj : j < 3^d)
      (he : 2^(H+1532454764544*j)*n = 44486 + 3^13*Q) :
      (f ⟨j,hj⟩).val = Q%3^d := by
    have div : 2^(H+1532454764544*j)*n / 3^13 = Q := by omega
    exact congrArg (fun t => t%3^d) div
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨j,hj,Q,he,hr⟩ := each x.val x.isLt
    exact ⟨⟨j,hj⟩, Fin.ext ((val hj he).trans hr)⟩
  have inj : Function.Injective f := Finite.injective_iff_surjective.mpr surj
  obtain ⟨j,hj,Q,he,hr⟩ := each a ha
  refine ⟨j,⟨hj,Q,he,hr⟩,?_⟩
  rintro i ⟨hi,R,ei,ri⟩
  have id : f ⟨i,hi⟩ = f ⟨j,hj⟩ := Fin.ext
    (((val hi ei).trans ri).trans ((val hj he).trans hr).symm)
  exact congrArg Fin.val (inj id)

#print axioms unique_residue
end CollatzConjecture.PairedMix
