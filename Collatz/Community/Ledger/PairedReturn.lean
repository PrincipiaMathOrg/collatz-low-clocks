import Collatz.Community.Ledger.ShortcutBasics

/-!
# Counting distinct shortcut endpoints in arbitrary dyadic blocks

For a fixed odd count s, a full 2^k block contains choose k s input
words. Their endpoints lie in a translate of a 3^s block. Take the
smaller bound separately at each s before summing.
-/

namespace CollatzConjecture.OrbitEndpointCount

open Finset Function

theorem words (k s : ℕ) :
    ((range (2^k)).filter (fun n => shortcutOddCount k n = s)).card = Nat.choose k s := by
  have h := sum_shortcutOddCount_pow_dyadic (Polynomial.X : Polynomial ℕ) k 1
  rw [Nat.mul_one, one_smul, add_comm 1] at h
  have e := congrArg (fun f : Polynomial ℕ => f.coeff s) h
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_X_add_one_pow] at e
  simp only [Polynomial.coeff_X_pow, Nat.cast_id] at e
  rw [Finset.card_filter, ← e]
  exact sum_congr rfl (fun n _ => by split <;> split <;> omega)

theorem block_lt {k n m : ℕ} (h : n < 2^k * m) :
    shortcutStep^[k] n < 3^(shortcutOddCount k n) * m := by
  induction k generalizing n m with
  | zero => simpa [shortcutOddCount] using h
  | succ k ih =>
    have b : shortcutStep n < 2^k * (3^(n%2) * m) := by
      rw [pow_succ', Nat.mul_assoc] at h
      rw [Nat.mul_left_comm]
      unfold shortcutStep
      simp only [Nat.even_iff]
      split
      next e => rw [e,pow_zero,one_mul]; omega
      next e => rw [show n%2=1 by omega,pow_one]; omega
    rw [iterate_succ_apply, shortcutOddCount_succ_mod, pow_add, Nat.mul_assoc]
    exact ih b

private def layer (k s : ℕ) :=
  ((range (2^k)).filter (fun r => shortcutOddCount k r = s)).image (shortcutStep^[k])

private theorem layer_card (k s : ℕ) : (layer k s).card ≤ min (Nat.choose k s) (3^s) := by
  refine le_min (card_image_le.trans (words k s).le) ?_
  have h : layer k s ⊆ range (3^s) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨m,a⟩ := mem_filter.mp hr
    have b := block_lt (m:=1) (k:=k) (n:=r) (by rw [Nat.mul_one]; exact mem_range.mp m)
    rw [a, Nat.mul_one] at b
    exact mem_range.mpr b
  exact (card_le_card h).trans (card_range _).le

private def outputs (k b : ℕ) :=
  (range (k+1)).biUnion (fun s => (layer k s).image (fun x => x + 3^s*b))

private theorem outputs_card (k b : ℕ) :
    (outputs k b).card ≤ ∑ s ∈ range (k+1), min (Nat.choose k s) (3^s) := by
  unfold outputs
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro s _
  exact card_image_le.trans (layer_card k s)

/-- This version allows an arbitrary number of blocks, including zero. -/
theorem endpoints_of_blocks (k R b : ℕ) (h : R ≤ 2^k*b) :
    ((range R).image (shortcutStep^[k])).card ≤
      b * (∑ s ∈ range (k+1), min (Nat.choose k s) (3^s)) := by
  have sub : (range R).image (shortcutStep^[k]) ⊆ (range b).biUnion (outputs k) := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    let r := n % 2^k
    let t := n / 2^k
    have tr : r + 2^k*t = n := Nat.mod_add_div _ _
    have tb : t < b := by
      by_contra! g
      have a := Nat.mul_le_mul_left (2^k) g
      have := mem_range.mp hn
      omega
    apply mem_biUnion.mpr
    refine ⟨t,mem_range.mpr tb,mem_biUnion.mpr ?_⟩
    refine ⟨shortcutOddCount k r,mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le k r)),
      mem_image.mpr ⟨shortcutStep^[k] r,?_,?_⟩⟩
    · exact mem_image.mpr ⟨r,mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))),rfl⟩,rfl⟩
    · rw [←shortcutIterate_add_two_pow_mul,tr]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have z := sum_le_sum (s:=range b) (fun t _ => outputs_card k t)
  simpa only [sum_const,card_range,smul_eq_mul] using z

theorem endpoints (k R : ℕ) :
    ((range R).image (shortcutStep^[k])).card ≤
      (R / 2^k + 1) * (∑ s ∈ range (k+1), min (Nat.choose k s) (3^s)) := by
  apply endpoints_of_blocks
  have h := Nat.mod_lt R (Nat.pow_pos (n:=k) (by decide : 0 < 2))
  have e := Nat.mod_add_div R (2^k)
  rw [Nat.mul_add, Nat.mul_one]
  omega

#print axioms words
#print axioms block_lt
#print axioms endpoints_of_blocks
#print axioms endpoints

end CollatzConjecture.OrbitEndpointCount

/-!
# An integer exponential bound for the truncated binomial sum

Below 11/18, sum the ternary cap geometrically. Above 11/18,
the binomial expansion of (3+2)^k supplies the weights 3^s 2^(k-s).
Both estimates have base at most 49/25. The proof is entirely in ℕ.
-/
namespace CollatzConjecture.PairedEntropy
open Finset

private theorem low_rate {s k : ℕ} (h : s*18 ≤ 11*k) :
    25^k * 3^s ≤ 49^k := by
  apply (Nat.pow_le_pow_iff_left (show 18 ≠ 0 by decide)).mp
  rw [mul_pow, ←pow_mul, ←pow_mul, ←pow_mul]
  calc
    _ ≤ 25^(k*18)*3^(11*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
    _ = (25^18*3^11)^k := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k]
    _ ≤ (49^18)^k := Nat.pow_le_pow_left (by decide +kernel) _
    _ = _ := by rw [←pow_mul,Nat.mul_comm]

private theorem high_rate {s k : ℕ} (h : 11*k ≤ s*18) (u : s ≤ k) :
    125^k ≤ 49^k * (3^s * 2^(k-s)) := by
  let d := s*18-11*k
  have w : 3^(11*k)*2^(7*k) ≤ 3^(s*18)*2^((k-s)*18) := by
    rw [show 7*k=d+(k-s)*18 by dsimp [d]; omega,
        show s*18=11*k+d by dsimp [d]; omega,pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  apply (Nat.pow_le_pow_iff_left (show 18 ≠ 0 by decide)).mp
  calc
    _ = (125^18)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (49^18*(3^11*2^7))^k := Nat.pow_le_pow_left (by decide +kernel) _
    _ = (49^18)^k * (3^(11*k)*2^(7*k)) := by rw [mul_pow,mul_pow,pow_mul,pow_mul]
    _ ≤ (49^18)^k * (3^(s*18)*2^((k-s)*18)) := Nat.mul_le_mul_left _ w
    _ = _ := by rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 18]

theorem binomial_saving_sharp (k : ℕ) :
    2 * (25^k * (∑ s ∈ range (k+1), min (Nat.choose k s) (3^s))) ≤ 5 * 49^k := by
  let m := 11*k/18
  let f := fun s : ℕ => min (Nat.choose k s) (3^s)
  let lo := (range (k+1)).filter (fun s => s ≤ m)
  let hi := (range (k+1)).filter (fun s => ¬s ≤ m)
  have low : 2 * (25^k * ∑ s ∈ lo, f s) ≤ 3 * 49^k := by
    have g : (∑ s ∈ range (m+1), 3^s) * 2 + 1 = 3^(m+1) :=
      geom_sum_mul_add (2:ℕ) (m+1)
    have b : (∑ s ∈ lo, f s) ≤ ∑ s ∈ range (m+1), 3^s := by
      apply le_trans (b := ∑ s ∈ lo, 3^s) (sum_le_sum fun i _ => min_le_right _ _)
      apply sum_le_sum_of_subset
      intro i h
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
    calc
      _ = 25^k * ((∑ s ∈ lo, f s)*2) := by rw [←Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc,Nat.mul_comm 2]
      _ ≤ 25^k * 3^(m+1) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (25^k * 3^m) := by rw [pow_succ',Nat.mul_left_comm]
      _ ≤ 3 * 49^k := Nat.mul_le_mul_left _ (low_rate (Nat.div_mul_le_self _ _))
  have high : 25^k * (∑ s ∈ hi, f s) ≤ 49^k := by
    apply Nat.le_of_mul_le_mul_left (c := 5^k) _ (by positivity)
    rw [←Nat.mul_assoc,←mul_pow,show 5*25=125 by decide,Nat.mul_comm (5^k),
        show 5^k=(3+2:ℕ)^k by rfl,add_pow,mul_sum,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (show hi ⊆ range (k+1) from filter_subset _ _))
    apply sum_le_sum
    intro i h
    obtain ⟨p,q⟩ := mem_filter.mp h
    have v := high_rate (s:=i) (k:=k) (by dsimp [m] at q; omega) (Nat.le_of_lt_succ (mem_range.mp p))
    rw [Nat.cast_id,←Nat.mul_assoc]
    exact Nat.mul_le_mul v (min_le_left _ _)
  have all : (∑ s ∈ range (k+1), f s) = (∑ s ∈ lo, f s) + ∑ s ∈ hi, f s :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  change 2 * (25^k * ∑ s ∈ range (k+1), f s) ≤ _
  rw [all,Nat.mul_add]
  omega

theorem binomial_saving (k : ℕ) :
    25^k * (∑ s ∈ range (k+1), min (Nat.choose k s) (3^s)) ≤ 3 * 49^k := by
  have := binomial_saving_sharp k
  omega

end CollatzConjecture.PairedEntropy
namespace CollatzConjecture.PairedEntropy
open Finset

theorem binomial_bits (k : ℕ) :
    2^(k/35) * (∑ s ∈ range (k+1), min (Nat.choose k s) (3^s)) ≤ 3 * 2^k := by
  have h : 2^(k/35) * 49^k ≤ 50^k := by
    apply (Nat.pow_le_pow_iff_left (show 35 ≠ 0 by decide)).mp
    rw [mul_pow,←pow_mul]
    calc
      _ ≤ 2^k * (49^k)^35 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.div_mul_le_self k 35))
      _ = (2*49^35)^k := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k]
      _ ≤ (50^35)^k := Nat.pow_le_pow_left (by decide +kernel) _
      _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm 35]
  apply Nat.le_of_mul_le_mul_left (c:=25^k) _ (by positivity)
  rw [Nat.mul_left_comm, Nat.mul_left_comm (25^k) 3,←mul_pow]
  apply le_trans (Nat.mul_le_mul_left _ (binomial_saving k))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h

end CollatzConjecture.PairedEntropy
/-!
# The entire infinite tail of a bounded set of starts

Choose the shortest permitted witness to a bounded target. Starting
k steps into that witness, its first return to the box is strictly
less than k steps from the target. A length-k window per distinct
k-step endpoint therefore covers all bounded targets at all later
times, with no upper bound on excursions or return time.
-/
namespace CollatzConjecture.PairedReturn
open Finset Function
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable (f : ℕ → ℕ) (R k : ℕ)

noncomputable def tailSet : Finset ℕ := by
  classical
  exact (range R).filter (fun y => ∃ n, k ≤ n ∧ ∃ x, x < R ∧ f^[n] x = y)

theorem mem_tailSet {y : ℕ} :
    y ∈ tailSet f R k ↔ y < R ∧ ∃ n, k ≤ n ∧ ∃ x, x < R ∧ f^[n] x = y := by
  classical
  simp only [tailSet,mem_filter,mem_range]

private noncomputable def enter (z : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, f^[j] z < R then Nat.find h else 0

private theorem enter_le {z j : ℕ} (a : f^[j] z < R) :
    enter f R z ≤ j ∧ f^[enter f R z] z < R := by
  classical
  have h : ∃ i, f^[i] z < R := ⟨_,a⟩
  unfold enter
  rw [dite_eq_left h]
  exact ⟨Nat.find_min' h a,Nat.find_spec h⟩

theorem window (o : 0 < k) :
    tailSet f R k ⊆ (((range R).image (f^[k])) ×ˢ range k).image
      (fun e => f^[e.2] (f^[enter f R e.1] e.1)) := by
  classical
  intro y hy
  obtain ⟨b,h⟩ := (mem_tailSet f R k).mp hy
  obtain ⟨l,x,xr,ex⟩ := Nat.find_spec h
  let z := f^[k] x
  have endpt : f^[Nat.find h - k] z = y := by
    unfold z
    rw [← iterate_add_apply,Nat.sub_add_cancel l,ex]
  obtain ⟨u,v⟩ := enter_le f R (endpt.trans_lt b)
  let t := Nat.find h - k - enter f R z
  have e : f^[t] (f^[enter f R z] z) = y := by
    unfold t
    rw [← iterate_add_apply,Nat.sub_add_cancel u,endpt]
  have lt : t < k := by
    by_contra! g
    exact Nat.find_min h (m:=t) (by unfold t;omega) ⟨g,_,v,e⟩
  exact mem_image.mpr ⟨(z,t),mem_product.mpr
    ⟨mem_image.mpr ⟨x,mem_range.mpr xr,rfl⟩,mem_range.mpr lt⟩,e⟩

theorem all_times (o : 0 < k) :
    (tailSet f R k).card ≤ ((range R).image (f^[k])).card * k := by
  apply (card_le_card (window f R k o)).trans
  apply card_image_le.trans
  rw [card_product,card_range]

theorem short_tail (b : ℕ) (o : 0 < k) (size : R ≤ 2^k*b) :
    2^(k/35) * (tailSet shortcutStep R k).card ≤ 3 * 2^k * b * k := by
  have w := (all_times shortcutStep R k o).trans
    (Nat.mul_le_mul_right k (OrbitEndpointCount.endpoints_of_blocks k R b size))
  apply (Nat.mul_le_mul_left (2^(k/35)) w).trans
  rw [← Nat.mul_assoc,Nat.mul_left_comm (2^(k/35)) b,Nat.mul_comm b]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (PairedEntropy.binomial_bits _))


/-- A finite family of buyers with different terminal values. The visitor
test may depend on the buyer. Short exclusions at the terminal value
suffice to control meetings at every earlier buyer time, with arbitrarily
many steps and unrestricted height on the visitor side. -/
theorem visitors {W : Finset ℕ} {b : ℕ}
    (o : 0 < k) (size : R ≤ 2^k*b)
    (buyer limit : ℕ → ℕ) (visitor : ℕ → ℕ → Prop)
    (inj : Set.InjOn (fun a => shortcutStep^[limit a] (buyer a)) (↑W : Set ℕ))
    (small : ∀ a ∈ W, shortcutStep^[limit a] (buyer a) < R)
    (cap : ∀ a ∈ W, ∀ x, visitor a x → x < R)
    (short : ∀ a ∈ W, ∀ x, visitor a x → ∀ j, j < k →
      shortcutStep^[j] x ≠ shortcutStep^[limit a] (buyer a)) :
    ∃ E : Finset ℕ, E ⊆ W ∧ 2^(k/35) * E.card ≤ 3 * 2^k * b * k ∧
      ∀ a ∈ W, a ∉ E → ∀ x, visitor a x → ∀ i, i ≤ limit a → ∀ j,
        shortcutStep^[j] x ≠ shortcutStep^[i] (buyer a) := by
  let target := fun a => shortcutStep^[limit a] (buyer a)
  let E := W.filter fun a => target a ∈ tailSet shortcutStep R k
  have sub : E ⊆ W := filter_subset _ _
  refine ⟨E,sub,?_,?_⟩
  · have s : E.image target ⊆ tailSet shortcutStep R k := by
      intro y e
      obtain ⟨a,ha,rfl⟩ := mem_image.mp e
      exact (mem_filter.mp ha).2
    have v : (E.image target).card = E.card :=
      card_image_of_injOn (fun _ h _ u => inj (sub h) (sub u))
    rw [←v]
    exact (Nat.mul_le_mul_left _ (card_le_card s)).trans (short_tail R k b o size)
  intro a ha miss x hv i l j e
  have eq : shortcutStep^[limit a - i + j] x = target a := by
    rw [iterate_add_apply,e,← iterate_add_apply,Nat.sub_add_cancel l]
  have w := le_of_not_gt fun u => short a ha x hv _ u eq
  exact miss (mem_filter.mpr ⟨ha,(mem_tailSet _ _ _).mpr
    ⟨small a ha,_,w,x,cap a ha x hv,eq⟩⟩)

#print axioms visitors
#print axioms window
#print axioms all_times
#print axioms short_tail
end CollatzConjecture.PairedReturn
