import Collatz.Ledger.PowerPigeonBits
import Collatz.Community.Ledger.PairedWalkDensity

/-!
# Simultaneous agreement for arbitrarily chosen finite lists

The width of the exponent interval depends only on the length of the
list. The starting exponent and the coefficients can all be chosen
after the width, with no valuation or size bounds. This uses Kelvin
Leung's counting idea and the compatible-pair density theorem.
-/
namespace CollatzConjecture.PowerPigeon
open Filter Topology
open PowerPairTransfer (Inv)
open PowerRayDirected (A)
open WalletPairedWords (Arm)
open PairedWalk (words fraction count)
open scoped Classical
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 19000000

variable {P : ℕ → Prop} {n s i d W K : ℕ}

def lo : Arm := ⟨1,1,by decide⟩
def hi : Arm := ⟨1,3,by decide⟩
def miss (d : ℕ) := Finset.range (2^d) \ words lo hi d

def breaks (P : ℕ → Prop) (s W n : ℕ) := (Finset.range W).filter
  (fun i => ¬ (A P (s+i) n ↔ A P (s+i+1) n))

theorem rare (K : ℕ) : ∃ d : ℕ, K*(miss (d+4)).card < 2^d := by
  have a : Tendsto (fraction lo hi) atTop (𝓝 1) :=
    PairedWalk.ordered_density (k:=1) rfl
  have b : Tendsto (fun d => (K:ℝ)*16*(1-fraction lo hi d)) atTop (𝓝 0) := by
    simpa using (a.const_sub 1).const_mul ((K:ℝ)*16)
  obtain ⟨l,h,t⟩:=((eventually_ge_atTop 4).and
    (b.eventually_lt_const (by norm_num : (0:ℝ)<1))).exists
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le' h
  refine ⟨d,?_⟩
  have sub : words lo hi (d+4) ⊆ Finset.range (2^(d+4)) := Finset.filter_subset _ _
  have c:=Finset.card_le_card sub
  rw [Finset.card_range] at c
  have u : (K:ℝ)*((miss (d+4)).card:ℝ) < 2^d := by
    rw [miss,Finset.card_sdiff_of_subset sub,Finset.card_range,Nat.cast_sub c]
    push_cast
    change (K:ℝ)*16*(1-fraction lo hi (d+4)) < 1 at t
    rw [fraction,count,pow_add] at t
    field_simp at t
    rw [pow_add]
    linarith only [t]
  exact_mod_cast u

theorem absent (inv : Inv P) (h : ¬ (A P s n ↔ A P (s+1) n)) (d : ℕ) :
    3^s*n%2^d ∈ miss d := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  intro e
  have t:=(Finset.mem_filter.mp e).2 (3^s*n/2^d)
  rw [Nat.mod_add_div] at t
  simp only [lo,hi,WalletPairedWords.val,one_mul] at t
  refine h ?_
  unfold A
  rw [pow_succ',Nat.mul_assoc]
  exact (PowerHart.times inv d _).trans (t ▸ (PowerHart.times inv d _).symm)

theorem incidence (inv : Inv P) (s d n : ℕ) :
    (breaks P s (2^d) n).card ≤ (miss (d+4)).card := by
  by_cases a : n=0
  · simp [breaks,A,a]
  obtain ⟨m,o,h⟩:=strip inv n (by omega)
  apply Finset.card_le_card_of_injOn (fun i=>3^(s+i)*m%2^(d+4))
  · intro i e
    have v:=(Finset.mem_filter.mp e).2
    exact absent inv (s:=s+i) (n:=m) (fun b => v ((h _).trans (b.trans (h _).symm))) _
  · intro i ei j ej eq
    exact samples s o (Finset.mem_range.mp (Finset.mem_filter.mp ei).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp ej).1) eq

theorem avoid (inv : Inv P) (s : ℕ) (F : Finset ℕ) (l : F.card ≤ K)
    (t : K*(miss (d+4)).card < 2^d) :
    ∃ i<2^d, ∀ n∈F, A P (s+i) n ↔ A P (s+i+1) n := by
  let E:=F.biUnion (breaks P s (2^d))
  have u : E.card < (Finset.range (2^d)).card := by
    rw [Finset.card_range]
    calc
      E.card ≤ ∑ n ∈ F,(breaks P s (2^d) n).card := Finset.card_biUnion_le
      _ ≤ ∑ _n ∈ F,(miss (d+4)).card :=
        Finset.sum_le_sum (fun n _=>incidence inv s d n)
      _ = F.card*(miss (d+4)).card := by simp
      _ ≤ K*(miss (d+4)).card := Nat.mul_le_mul_right _ l
      _ < 2^d := t
  by_contra! r
  have w : Finset.range (2^d) ⊆ E := by
    intro i e
    obtain ⟨n,h,g⟩:=r i (Finset.mem_range.mp e)
    exact Finset.mem_biUnion.mpr ⟨n,h,Finset.mem_filter.mpr ⟨e,by tauto⟩⟩
  exact (not_le.mpr u) (Finset.card_le_card w)

theorem window (K : ℕ) :
    ∃ W : ℕ, 0<W ∧ ∀ (P : ℕ → Prop), Inv P → ∀ s (F : Finset ℕ), F.card ≤ K →
    ∃ i<W, ∀ n∈F, A P (s+i) n ↔ A P (s+i+1) n := by
  obtain ⟨d,t⟩:=rare K
  exact ⟨2^d,by positivity,fun _ inv s F l => avoid inv s F l t⟩

#print axioms rare
#print axioms absent
#print axioms incidence
#print axioms avoid
#print axioms window
end
end CollatzConjecture.PowerPigeon
