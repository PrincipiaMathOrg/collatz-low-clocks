import Collatz.Community.Ledger.OriginalBadComponentPopulation
import Mathlib.Data.Nat.Log
namespace CollatzConjecture.OriginalPositiveGrowthCriterion
open OriginalBadComponentPopulation Finset

noncomputable def misses (X : ℕ) : Finset ℕ := by
  classical exact (Icc 1 X).filter (fun y=>y%2=1 ∧ y%3≠0 ∧ ¬ReachesOne y)

theorem all_scales {x Y : ℕ} (pos : 0<x) (room : 2*x≤Y) {k p q : ℕ} (pp : 0<p)
    (admissible : (114^(k+1))^p ≤ (2^(2*k+1))^q) :
    Y^p < (114^(k+1)*(2*x))^p*(members x Y).card^q := by
  classical
  let B := 114^(k+1)
  let A := 2^(2*k+1)
  let d := Nat.log B (Y/(2*x))
  have xp : 0<2*x := by omega
  have gpos : 0<Y/(2*x) := (Nat.le_div_iff_mul_le xp).mpr (by simpa using room)
  have big : 1<B := Nat.one_lt_pow (by omega : k+1≠0) (by decide)
  have low : B^d*(2*x)≤Y := (Nat.le_div_iff_mul_le xp).mp (Nat.pow_log_le_self B gpos.ne')
  have high : Y<B^(d+1)*(2*x) := (Nat.div_lt_iff_lt_mul xp).mp (Nat.lt_pow_succ_log_self big _)
  have count : A^d ≤ (members x Y).card := by
    have pop:=population pos k d
    rw [pow_mul,pow_mul] at pop
    apply pop.trans (card_le_card ?_)
    intro y inside
    obtain ⟨xy,rest⟩:=mem_filter.mp inside
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp xy).1,(mem_Icc.mp xy).2.trans low⟩,rest⟩
  have symm (n i j : ℕ) : (n^i)^j=(n^j)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have sized : (B^d)^p ≤ (A^d)^q := by
    rw [symm B d p,symm A d q];exact Nat.pow_le_pow_left admissible d
  calc
    Y^p < (B^(d+1)*(2*x))^p := Nat.pow_lt_pow_left high pp.ne'
    _ = (B*(2*x))^p*(B^d)^p := by rw [pow_succ];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sized.trans (Nat.pow_le_pow_left count q))

theorem actual {x Y : ℕ} (pos : 0<x) (bad : ¬ReachesOne x) (room : 2*x≤Y) :
    Y^7 < (114^256*(2*x))^7*(misses Y).card^24 := by
  classical
  have subset : members x Y ⊆ misses Y := by
    intro y mem
    obtain ⟨bounds,odd,unit,eq⟩:=mem_filter.mp mem
    exact mem_filter.mpr ⟨bounds,odd,unit,nonreaching bad mem⟩
  exact (all_scales (k:=255) pos room (by decide : 0<7) (by decide +kernel : (114^256)^7≤(2^511)^24)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card subset) 24))

def Thin := ∀ K base : ℕ, ∃ Y,base≤Y ∧ K*(misses Y).card^24 < Y^7

theorem convergence : (∀ n,0<n → ReachesOne n) ↔ Thin := by
  classical
  constructor
  · intro all K start
    let Y:=start+1
    have e : misses Y=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y mem
      obtain ⟨bounds,_,_,bad⟩:=mem_filter.mp mem
      exact bad (all y (mem_Icc.mp bounds).1)
    exact ⟨Y,by dsimp [Y];omega,by rw [e];simp [Y]⟩
  · intro thin x pos
    by_contra bad
    obtain ⟨Y,room,low⟩:=thin ((114^256*(2*x))^7) (2*x)
    exact (actual pos bad room).not_gt low
#print axioms all_scales
#print axioms actual
#print axioms convergence
end CollatzConjecture.OriginalPositiveGrowthCriterion
