import Collatz.Community.Ledger.ShortcutBasics

/-!
# Exact counts of missed shortcut residues along an odd affine ray

At time j+k*m expose a fresh k-bit block in the input. Earlier
observations stay fixed and the next observed residue is an affine
permutation of that block. No statistical independence is assumed.
-/

namespace CollatzConjecture.OrbitTagCount
open Finset

private theorem blocks (n q : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (n*q), f x = ∑ u ∈ range n, ∑ t ∈ range q, f (u+n*t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib, Nat.add_comm (n*q)]

private theorem affine (k c d r : ℕ) (hc : Odd c) (hr : r < 2^k) :
    (∑ t ∈ range (2^k), if (c*t+d) % 2^k ≠ r then 1 else 0) = 2^k-1 := by
  let e (t : Fin (2^k)) : Fin (2^k) :=
    ⟨(c*t.val+d) % 2^k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have inj : Function.Injective e := by
    intro x y h
    have m : Nat.ModEq (2^k) (c*x.val+d) (c*y.val+d) := congrArg Fin.val h
    have g := (Nat.coprime_two_left.mpr hc).pow_left k
    have t := (Nat.ModEq.add_right_cancel' d m).cancel_left_of_coprime g
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt] using t)
  let E := Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj)
  have perm : (∑ t ∈ range (2^k), if (c*t+d) % 2^k ≠ r then 1 else 0) =
      ∑ t ∈ range (2^k), if t ≠ r then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp E (fun t => if t.val ≠ r then 1 else 0)
  rw [perm, ← card_filter, filter_ne', card_erase_of_mem (mem_range.mpr hr), card_range]

private theorem shift (a b u t h : ℕ) :
    shortcutStep^[h] (a*(u+2^h*t)+b) =
      shortcutSlope h (a*u+b)*a*t + shortcutStep^[h] (a*u+b) := by
  rw [show a*(u+2^h*t)+b = (a*u+b) + 2^h*(a*t) by ring,
    shortcutIterate_add_pow, ← Nat.mul_assoc, Nat.add_comm]

private theorem prior (a b k j m u t i : ℕ) (hi : i < m) :
    shortcutStep^[j+k*i] (a*(u+2^(j+k*m)*t)+b) % 2^k =
      shortcutStep^[j+k*i] (a*u+b) % 2^k := by
  have le : j+k*i+k ≤ j+k*m := by
    have z := Nat.mul_le_mul_left k (show i+1 ≤ m from hi)
    rw [Nat.mul_succ] at z
    omega
  obtain ⟨w,e⟩ := Nat.exists_eq_add_of_le le
  rw [e, pow_add, pow_add, Nat.mul_assoc _ (2^k), Nat.mul_assoc,
    shift, Nat.mul_assoc (2^k), Nat.mul_left_comm _ (2^k), Nat.mul_add_mod]

private theorem step (a b k j m r u : ℕ) (ha : Odd a) (hr : r < 2^k) :
    (∑ t ∈ range (2^k), if ∀ i, i < m+1 →
      shortcutStep^[j+k*i] (a*(u+2^(j+k*m)*t)+b) % 2^k ≠ r then 1 else 0) =
    (if ∀ i, i < m → shortcutStep^[j+k*i] (a*u+b) % 2^k ≠ r then 1 else 0) *
      (2^k-1) := by
  by_cases h : ∀ i, i < m → shortcutStep^[j+k*i] (a*u+b) % 2^k ≠ r
  · rw [ite_eq_left h,one_mul,
      ← affine k (shortcutSlope (j+k*m) (a*u+b)*a)
        (shortcutStep^[j+k*m] (a*u+b)) r ((shortcutSlope_odd _ _).mul ha) hr]
    apply sum_congr rfl
    intro t _
    have p : ∀ i, i < m → shortcutStep^[j+k*i] (a*(u+2^(j+k*m)*t)+b) % 2^k ≠ r :=
      fun i hi => by rw [prior a b k j m u t i hi]; exact h i hi
    simp only [Nat.forall_lt_succ_right, and_iff_right p, shift]
  rw [ite_eq_right h, zero_mul]
  apply sum_eq_zero
  intro t _
  apply ite_eq_right
  intro e
  apply h
  intro i hi
  rw [←prior a b k j m u t i hi]
  exact e i (by omega)

/-- On a complete input block the miss count is exact, for any width k,
    starting time j, residue r, and affine ray with odd slope. -/
theorem misses (a b k j m r : ℕ) (ha : Odd a) (hr : r < 2^k) :
    ((range (2^(j+k*m))).filter (fun u => ∀ i, i < m →
      shortcutStep^[j+k*i] (a*u+b) % 2^k ≠ r)).card = 2^j*(2^k-1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [card_filter,Nat.mul_succ,← Nat.add_assoc,pow_add,blocks,pow_succ,
      ← Nat.mul_assoc,← ih,card_filter,sum_mul]
    exact sum_congr rfl (fun u _ => step a b k j m r u ha hr)

#print axioms misses
end CollatzConjecture.OrbitTagCount

/-!
# Odd-count tails on odd affine progressions

The dyadic moment at 3/2 gives one bit of saving per forty steps.
Stop the normalized moment on first crossing, so a whole clock range
costs no more than the first allowed clock. An odd affine slope
keeps the two residue extensions on opposite parities.
-/
namespace CollatzConjecture.PairedEntropy
open Finset Classical
local notation "O" => shortcutOddCount

private theorem max_moment_rate {j s : ℕ} (h : 3*j < 5*s) :
    (2:ℚ)^(j/40)*(5/4)^j ≤ (3/2)^s := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 40 ≠ 0 by decide)).mp
  rw [mul_pow,←pow_mul]
  calc
    _ ≤ 2^j*(((5:ℚ)/4)^j)^40 := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self j 40)) (by positivity)
    _ = (2*((5:ℚ)/4)^40)^j := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm j]
    _ ≤ (((3:ℚ)/2)^24)^j := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ _ := by
      rw [←pow_mul,←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private def crossed (J j x : ℕ) : Prop :=
  ∃ i ∈ range (j+1), J ≤ i ∧ 3*i < 5*O i x

private theorem crossed_shift (J j x a : ℕ) :
    crossed J j (x + 2^j*a) ↔ crossed J j x := by
  have p {i} (hi : i ∈ range (j+1)) : O i (x+2^j*a) = O i x := by
    obtain ⟨c,hc⟩ := pow_dvd_pow 2 (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [hc,Nat.mul_assoc,shortcutOddCount_add_pow]
  constructor
  · rintro ⟨i,hi,hj,g⟩
    exact ⟨i,hi,hj,by rwa [p hi] at g⟩
  rintro ⟨i,hi,hj,g⟩
  exact ⟨i,hi,hj,by rwa [p hi]⟩

private def capital (j x : ℕ) : ℚ := (3/2)^O j x * (4/5)^j

private theorem fair {a : ℕ} (odd : a%2=1) (j x : ℕ) :
    capital (j+1) x + capital (j+1) (x+2^j*a) = 2*capital j x := by
  have p : (shortcutSlope j x * a)%2 = 1 := by
    rw [shortcutSlope_eq_three_pow,←Nat.odd_iff]
    exact Odd.mul (Odd.pow (by decide : Odd (3:ℕ))) (Nat.odd_iff.mpr odd)
  unfold capital
  rw [shortcutOddCount_succ_last,shortcutOddCount_succ_last,
    shortcutOddCount_add_pow,shortcutIterate_add_pow,Nat.add_mod (shortcutStep^[j] x),
    p,pow_add,pow_add,pow_succ]
  rcases (show shortcutStep^[j] x%2 = 0 ∨ shortcutStep^[j] x%2 = 1 by omega) with e|e <;>
    rw [e] <;> norm_num <;> ring

private noncomputable def stopped (J j x : ℕ) : ℚ :=
  if crossed J j x then 2^(J/40) else capital j x

private theorem before_crossing {J j x : ℕ} (h : ¬crossed J j x) :
    stopped J (j+1) x ≤ capital (j+1) x := by
  unfold stopped
  split
  · rename_i c
    obtain ⟨i,hi,lo,e⟩ := c
    have d : i = j+1 := by
      have n : ¬ i < j+1 := fun f => h ⟨i,mem_range.mpr f,lo,e⟩
      have := mem_range.mp hi
      omega
    subst i
    have r := max_moment_rate e
    calc
      _ ≤ (2:ℚ)^((j+1)/40) := pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right lo)
      _ = ((2:ℚ)^((j+1)/40)*(5/4)^(j+1))*(4/5)^(j+1) := by
        rw [mul_assoc,←mul_pow,show (5:ℚ)/4*(4/5)=1 by norm_num,one_pow,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right r (by positivity)
  exact le_rfl

private theorem stopped_sum {a : ℕ} (odd : a%2=1) (b J L : ℕ) :
    (∑ u ∈ range (2^L), stopped J L (a*u+b)) ≤ (2:ℚ)^L := by
  induction L with
  | zero =>
    have h : ¬crossed J 0 b := by simp [crossed,shortcutOddCount]
    simp [stopped,h,capital,shortcutOddCount]
  | succ j ih =>
    have local_bound (x : ℕ) : stopped J (j+1) x + stopped J (j+1) (x+2^j*a)
        ≤ 2 * stopped J j x := by
      by_cases h : crossed J j x
      · have up (z : ℕ) (hz : crossed J j z) : crossed J (j+1) z := by
          obtain ⟨i,hi,lo,e⟩ := hz
          exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),lo,e⟩
        simp only [stopped,ite_eq_left h,ite_eq_left (up x h),
          ite_eq_left (up _ ((crossed_shift J j x a).mpr h)),two_mul,le_refl]
      have g : ¬crossed J j (x+2^j*a) := mt (crossed_shift J j x a).mp h
      apply le_trans (add_le_add (before_crossing h) (before_crossing g))
      rw [fair odd,stopped,ite_eq_right h]
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℚ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    rw [show a*(2^j+u)+b = a*u+b+2^j*a by ring]
    exact local_bound _

theorem affine_rare_max {a : ℕ} (odd : a%2=1) (b J L : ℕ) :
    2^(J/40) * ((range (2^L)).filter fun u =>
      ∃ j ∈ range (L+1), J ≤ j ∧ 3*j < 5*O j (a*u+b)).card ≤ 2^L := by
  let E := (range (2^L)).filter fun u => crossed J L (a*u+b)
  suffices (2:ℚ)^(J/40) * E.card ≤ 2^L by exact_mod_cast this
  calc
    _ = ∑ _u ∈ E, (2:ℚ)^(J/40) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ u ∈ E, stopped J L (a*u+b) := by
      apply sum_congr rfl
      intro u hu
      rw [stopped,ite_eq_left (mem_filter.mp hu).2]
    _ ≤ ∑ u ∈ range (2^L), stopped J L (a*u+b) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro u _ _
      unfold stopped capital
      split <;> positivity
    _ ≤ _ := stopped_sum odd b J L

end CollatzConjecture.PairedEntropy
/-!
# Direct contacts with the cheaper B points

The tag is on the forward orbit itself. The visitor time is zero.
The affine coefficient and offset are not bounded in the counting
statement. The resulting contraction is relative to input plus block size.
-/
namespace CollatzConjecture.PairedDirectTag
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 52000

private theorem rate {s j m : ℕ} (h : 5*s ≤ 3*j) (start : 63*m ≤ j) :
    2^(3*m)*3^s ≤ 2^j := by
  apply (Nat.pow_le_pow_iff_left (show 105 ≠ 0 by decide)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  calc
    _ ≤ 2^(5*j)*3^(63*j) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 2^(5*j)*2^(100*j) := Nat.mul_le_mul_left _ (by
        rw [pow_mul,pow_mul]
        exact Nat.pow_le_pow_left (by decide +kernel) _)
    _ = _ := by rw [← pow_add];congr 1;omega

private theorem envelope (k x : ℕ) :
    2^k*shortcutStep^[k] x ≤ 3^shortcutOddCount k x*(x+2^k) := by
  induction k generalizing x with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutOddCount,pow_add]
    apply (Nat.mul_le_mul_left _ (ih _)).trans
    rw [Nat.mul_left_comm,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.two_pow_pos k
    unfold shortcutStep
    split <;> simp only [pow_zero,pow_one] <;> omega

def Direct (m x : ℕ) : Prop :=
  ∃ j p, 63*m ≤ j ∧ j < 126*m ∧ 0 < p ∧
    shortcutStep^[j] x = 2^63*p - 5 ∧
    2^(3*m)*(2^63*p - 5) ≤ x + 2^(126*m)

theorem direct {x m j : ℕ} (low : 5*shortcutOddCount j x ≤ 3*j)
    (start : 63*m ≤ j) (stop : j < 126*m)
    (tag : shortcutStep^[j] x % 2^63 = 2^63 - 5) : Direct m x := by
  let z := shortcutStep^[j] x
  have ztag : z % 2^63 = 2^63-5 := tag
  have e : z = 2^63 * (z / 2^63 + 1) - 5 := by omega
  refine ⟨j,z / 2^63 + 1,start,stop,by omega,e,?_⟩
  rw [←e]
  apply Nat.le_of_mul_le_mul_left (c:=2^j) _ (Nat.two_pow_pos j)
  rw [Nat.mul_left_comm]
  apply (Nat.mul_le_mul_left (2^(3*m)) (envelope j x)).trans
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul (rate low start)
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) stop.le) _)

open Classical

def loss (m : ℕ) :=
  2^(63*m) * (2^63-1)^m + 2^(126*m) / 2^(63*m/40)

theorem many {a : ℕ} (odd : a%2=1) (b m : ℕ) :
    ((range (2^(126*m))).filter fun u => ¬Direct m (a*u+b)).card ≤ loss m := by
  let L := 126*m
  let U := range (2^L)
  let W := U.filter (fun u => ∀ i, i < m →
      shortcutStep^[63*m+63*i] (a*u+b) % 2^63 ≠ 2^63-5)
  let E := U.filter (fun u => ∃ j ∈ range (L+1),
      L/2 ≤ j ∧ 3*j < 5*shortcutOddCount j (a*u+b))
  have w : W.card = 2^(63*m)*(2^63-1)^m := by
    unfold W U L
    rw [show 126*m = 63*m+63*m by omega]
    exact OrbitTagCount.misses a b 63 (63*m) m (2^63-5) (Nat.odd_iff.mpr odd) (by decide)
  have e : E.card ≤ 2^L / 2^(63*m/40) := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm,show 63*m=L/2 by unfold L;omega]
    exact PairedEntropy.affine_rare_max odd b (L/2) L
  have sub : (U.filter fun u => ¬Direct m (a*u+b)) ⊆ W ∪ E := by
    intro u hu
    obtain ⟨h,g⟩ := mem_filter.mp hu
    apply mem_union.mpr
    by_cases f : u ∈ E
    · exact .inr f
    left
    apply mem_filter.mpr
    refine ⟨h,?_⟩
    intro i v z
    apply g
    apply direct _ (by omega) (by omega) z
    by_contra! hi
    apply f
    unfold E
    simp only [mem_filter]
    exact ⟨h,63*m+63*i,mem_range.mpr (by unfold L;omega),by unfold L;omega,hi⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add w.le e))

theorem cheap {x m q : ℕ} (h : Direct m x)
    (margin : x + 2^(126*m) < 2^(3*m)*(2^63*q - 5)) :
    ∃ j p, 63*m ≤ j ∧ j < 126*m ∧ 0 < p ∧ p < q ∧ shortcutStep^[j] x = 2^63*p-5 := by
  obtain ⟨j,p,g,i,z,l,w⟩ := h
  have e := Nat.lt_of_mul_lt_mul_left (w.trans_lt margin)
  exact ⟨j,p,g,i,z,by omega,l⟩

#print axioms many
#print axioms cheap
#print axioms direct
end CollatzConjecture.PairedDirectTag
