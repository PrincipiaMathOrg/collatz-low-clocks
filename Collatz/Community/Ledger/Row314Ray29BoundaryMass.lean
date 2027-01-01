import Collatz.Ledger.MixedResiduesMore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace CollatzConjecture.Row314Ray29BoundaryMass
open Function
open scoped BigOperators

def buyer (t : ℕ) := 5004055690642 + 2972033482752*t

/-- All ancestor observations are centered at the physical 24-step prefix. -/
def observed (k t j : ℕ) :=
  shortcutStep^[24+(k-j)] (buyer (t/2^j))

def Hit (R x : ℕ) : Prop := ∃ i ≤ R, shortcutStep^[i] x = 1

private theorem first_change {a : ℕ → ℕ} {e : ℕ} (far : a 0 ≠ a e) :
    ∃ j < e, a j = a 0 ∧ a j ≠ a (j+1) := by
  induction e with
  | zero => exact (far rfl).elim
  | succ e ih =>
    by_cases eq : a 0 = a e
    · exact ⟨e, Nat.lt_succ_self _, eq.symm, fun same => far (eq.trans same)⟩
    · obtain ⟨j,lt,rest⟩ := ih eq
      exact ⟨j,Nat.lt_trans lt (Nat.lt_succ_self _),rest⟩

private def children (j u : ℕ) : Finset ℕ :=
  (Finset.range (2^j)).image (fun r => 2^j*u+r)

private theorem mem_children (t j : ℕ) : t ∈ children j (t/2^j) := by
  apply Finset.mem_image.mpr
  exact ⟨t%2^j,Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))),
    by simpa only [Nat.add_comm] using Nat.mod_add_div t (2^j)⟩

/-- Each unresolved ancestor in the jth list costs at most 2^j original indices. -/
theorem boundary_witness (k e R : ℕ) (group : Finset ℕ) (late : ℕ → Finset ℕ)
    (far : ∀ t ∈ group, observed k t 0 ≠ observed k t e)
    (listed : ∀ t ∈ group, ∀ j < e, observed k t j = observed k t 0 →
      observed k t j ≠ observed k t (j+1) →
      ¬Hit R (observed k t j) → t/2^j ∈ late j)
    (credit : (∑ j ∈ Finset.range e, (late j).card*2^j) < group.card) :
    ∃ t ∈ group, Hit R (observed k t 0) := by
  classical
  by_contra missing
  let block (j : ℕ) := (late j).biUnion (children j)
  have contains : group ⊆ (Finset.range e).biUnion block := by
    intro t ht
    obtain ⟨j,hj,same,cut⟩ := first_change (far t ht)
    have unpaid : ¬Hit R (observed k t j) := fun ok => missing ⟨t,ht,same ▸ ok⟩
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
      Finset.mem_biUnion.mpr ⟨t/2^j,listed t ht j hj same cut unpaid,mem_children t j⟩⟩
  have per (j : ℕ) : (block j).card ≤ (late j).card*2^j := by
    calc
      _ ≤ ∑ u ∈ late j, (children j u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ late j, 2^j := Finset.sum_le_sum fun u _ => by
        simpa [children] using (Finset.card_image_le
          (f := fun r : ℕ => 2^j*u+r) (s := Finset.range (2^j)))
      _ = _ := by simp
  exact (Nat.not_lt_of_ge ((Finset.card_le_card contains).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => per j)))) credit

private theorem one_cycle (n : ℕ) :
    shortcutStep^[n] 1 = 1 ∨ shortcutStep^[n] 1 = 2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

private theorem remaining {x y R d : ℕ} (big : 2 < y) (visit : shortcutStep^[d] x=y)
    (hit : Hit R x) : Hit (R-d) y := by
  obtain ⟨n,nR,atOne⟩ := hit
  have de : d ≤ n := by
    by_contra! early
    have split : d=(d-n)+n := by omega
    rw [split,iterate_add_apply,atOne] at visit
    rcases one_cycle (d-n) with h|h <;> omega
  refine ⟨n-d,by omega,?_⟩
  rw [← visit,← iterate_add_apply]
  rwa [show n-d+d=n by omega]

/-- A price-independent, finite certificate for a first arrival on the actual lower ray. -/
theorem candidate (k e R g m pre y : ℕ) (group : Finset ℕ) (late : ℕ → Finset ℕ)
    (big : 2 < y) (target : shortcutStep^[pre] (buyer m)=y)
    (arrivals : ∀ t ∈ group, ∃ d, g ≤ d ∧ shortcutStep^[d] (observed k t 0)=y)
    (far : ∀ t ∈ group, observed k t 0 ≠ observed k t e)
    (listed : ∀ t ∈ group, ∀ j < e, observed k t j = observed k t 0 →
      observed k t j ≠ observed k t (j+1) →
      ¬Hit R (observed k t j) → t/2^j ∈ late j)
    (credit : (∑ j ∈ Finset.range e, (late j).card*2^j) < group.card) :
    Hit (pre+(R-g)) (buyer m) := by
  obtain ⟨t,ht,paid⟩ := boundary_witness k e R group late far listed credit
  obtain ⟨d,gd,visit⟩ := arrivals t ht
  obtain ⟨n,hn,root⟩ := remaining big visit paid
  refine ⟨n+pre,by omega,?_⟩
  rwa [iterate_add_apply,target]

end CollatzConjecture.Row314Ray29BoundaryMass
