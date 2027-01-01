import Collatz.Ledger.ATGExcursionRows

/-!
# The weighted comparison tree at threshold 23

Each child is indexed by the actual first crossing date, lower residue
and signed-list position. A final crossing omits the list index. The
only numerical premises in the moment and tree theorems are the three
finite natural-number inequalities ATGExcursionRows.FiniteBound.
-/

namespace CollatzConjecture.ATGExcursionAt23
noncomputable section

open Finset ATGExcursionTree ATGExcursionEdges ATGExcursionTail ATGExcursionRows
open scoped Classical

variable {ι : Type}

def pack (A : ι → Type) [∀ i, Fintype (A i)]
    (target : ∀ i, A i → ι) (time : ∀ i, A i → ℕ) (p : ∀ i, A i → ℝ)
    (hp : ∀ i b, 0 ≤ p i b) : Kernel ι where
  degree i := Fintype.card (A i)
  target i b := target i ((Fintype.equivFin _).symm b)
  time i b := time i ((Fintype.equivFin _).symm b)
  mass i b := p i ((Fintype.equivFin _).symm b)
  nonneg i _ := hp i _

theorem pack_moment (A : ι → Type) [∀ i, Fintype (A i)]
    (target : ∀ i, A i → ι) (time : ∀ i, A i → ℕ) (p : ∀ i, A i → ℝ)
    (hp : ∀ i b, 0 ≤ p i b) (b : ℝ) (v : ι → ℝ) (i : ι) :
    (pack A target time p hp).moment b v i =
    ∑ e : A i, p i e * b^(time i e) * v (target i e) :=
  Equiv.sum_comp (Fintype.equivFin (A i)).symm
    (fun e => p i e * b^(time i e) * v (target i e))

abbrev Child (k : Kind) (n : ℕ) :=
  Σ t : Fin n, Σ z : ↥(liveSet k 23 t.val), Fin (childList t.val z.val).length

abbrev Last (k : Kind) (n : ℕ) := Σ t : Fin n, ↥(lastSet k 23 t.val)

def occurrence {k : Kind} {n : ℕ} (e : Child k n) : Edge :=
  (childList e.1.val e.2.1.val).get e.2.2

def prob (k : Kind) (t : ℕ) : ℝ := 2^k.bits / 2^t

theorem prob_time (k : Kind) (t : ℕ) :
    prob k t * beta^t = prefixMass k beta t := by
  unfold prefixMass prob
  ring

theorem first_positive {t z : ℕ} {k : Kind} (h : z ∈ lastSet k 23 t) : 0 < t := by
  have hl := (large_of_mem h).2
  by_contra! hn
  rw [show t = 0 by omega] at hl
  norm_num [Large, shortcutSlope] at hl

variable (tag : ι → Kind) (n : ι → ℕ) (dest : ∀ i, Child (tag i) (n i) → ι)

def tree : Kernel ι :=
  pack (fun i => Child (tag i) (n i)) dest
    (fun _ e => e.1.val) (fun i e => prob (tag i) e.1.val)
    (fun _ _ => by unfold prob; positivity)

def last : Kernel ι :=
  pack (fun i => Last (tag i) (n i)) (fun i _ => i)
    (fun _ e => e.1.val) (fun i e => prob (tag i) e.1.val)
    (fun _ _ => by unfold prob; positivity)

theorem tick (i : ι) (b : Fin ((tree tag n dest).degree i)) :
    0 < (tree tag n dest).time i b := by
  let e : Child (tag i) (n i) := (Fintype.equivFin _).symm b
  exact first_positive (mem_filter.mp e.2.1.property).1

theorem last_moment (i : ι) :
    (last tag n).moment beta (fun _ => 1) i ≤ 241 := by
  rw [last, pack_moment, Fintype.sum_sigma]
  refine le_trans ?_ (last_23 (tag i) (n i))
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro t _
  simp only [mul_one, prob_time, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)

theorem actual_moment (i : ι) :
    (tree tag n dest).moment beta (fun _ => 1) i ≤
      ∑ t ∈ range (n i), children (tag i) 23 beta t := by
  rw [tree, pack_moment, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro t _
  rw [Fintype.sum_sigma, children]
  conv_rhs => rw [← sum_attach, Finset.mul_sum]
  change (∑ z : ↥(liveSet (tag i) 23 t.val), _) ≤ ∑ z : ↥(liveSet (tag i) 23 t.val), _
  apply sum_le_sum
  intro z _
  simp only [mul_one, prob_time, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]
  have hp : 0 ≤ prefixMass (tag i) beta t.val := by unfold prefixMass beta; positivity
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (child_charge t.val z.val).1) hp

theorem contraction (cert : ∀ k, FiniteBound k) (i : ι) :
    (tree tag n dest).moment beta (fun _ => 1) i ≤ 99/100 * (1:ℝ) := by
  rw [mul_one]
  exact (actual_moment tag n dest i).trans (child_moment _ (cert _) _).le

theorem mass (cert : ∀ k, FiniteBound k) (d : ℕ) (i : ι) :
    (tree tag n dest).total (weight beta (fun _ => 1)) d i 0 ≤ 100 := by
  refine ((tree tag n dest).tree_bound (β := beta) (ρ := 99/100)
    (by norm_num [beta]) (by norm_num) (v := fun _ => 1) (by norm_num)
    (contraction tag n dest cert) d i).trans ?_
  norm_num

theorem last_events (cert : ∀ k, FiniteBound k) (H d : ℕ) (i : ι) :
    (tree tag n dest).total ((last tag n).overflow H) d i 0 ≤ 24100 * beta⁻¹^H := by
  refine ((tree tag n dest).over_bound (last tag n) (β := beta) (ρ := 99/100)
    (by norm_num [beta]) (by norm_num) (v := fun _ => 1) (by norm_num)
    (contraction tag n dest cert) (B := 241) (by norm_num) (fun i => by simpa using last_moment tag n i) H d i).trans_eq ?_
  ring

theorem residual (cert : ∀ k, FiniteBound k) (x paid : Cost ι) (H : ℕ)
    (halt : ∀ i s, H < s → x i s = 0)
    (step : ∀ i s, x i s ≤ (paid i s + (last tag n).overflow H i s) +
      (tree tag n dest).act x i s) (i : ι) :
    x i 0 ≤ (tree tag n dest).total paid (H+1) i 0 + 24100 * beta⁻¹^H := by
  refine ((tree tag n dest).charge (last tag n) (β := beta) (ρ := 99/100)
    (by norm_num [beta]) (by norm_num) (v := fun _ => 1) (by norm_num)
    (contraction tag n dest cert) (B := 241) (by norm_num) (fun i => by simpa using last_moment tag n i)
    x paid H halt (tick tag n dest) step i).trans_eq ?_
  ring

/-- The concrete three-type tree takes the kind of the actual signed
occurrence. The more general results above allow keeping full prefixes. -/
def three (bound : ℕ) : Kernel Kind :=
  tree id (fun _ => bound) (fun _ e => (occurrence e).kind)

theorem three_mass (cert : ∀ k, FiniteBound k) (bound d : ℕ) (i : Kind) :
    (three bound).total (weight beta (fun _ => 1)) d i 0 ≤ 100 :=
  mass id (fun _ => bound) (fun _ e => (occurrence e).kind) cert d i

end
end CollatzConjecture.ATGExcursionAt23

#print axioms CollatzConjecture.ATGExcursionAt23.pack_moment
#print axioms CollatzConjecture.ATGExcursionAt23.prob_time
#print axioms CollatzConjecture.ATGExcursionAt23.first_positive
#print axioms CollatzConjecture.ATGExcursionAt23.tick
#print axioms CollatzConjecture.ATGExcursionAt23.last_moment
#print axioms CollatzConjecture.ATGExcursionAt23.actual_moment
#print axioms CollatzConjecture.ATGExcursionAt23.contraction
#print axioms CollatzConjecture.ATGExcursionAt23.mass
#print axioms CollatzConjecture.ATGExcursionAt23.last_events
#print axioms CollatzConjecture.ATGExcursionAt23.residual
#print axioms CollatzConjecture.ATGExcursionAt23.three_mass
