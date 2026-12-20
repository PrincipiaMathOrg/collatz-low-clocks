import Collatz.Community.Ledger.WalletOddBudgetSparse
namespace CollatzConjecture.WalletOddBudgetDiagonal
open PairedWalk (Sparse hits)
open WalletOddBudgetSparse (Back)
noncomputable section
open scoped Classical

theorem scale {S : ℕ→Prop} (thin : Sparse S) :
    ∃ Q : ℕ→ℕ,Monotone Q ∧ (∀ k,∃ B,∀ n,B≤n→k≤Q n) ∧
      ∀ ε : ℝ,0<ε → ∃ B,∀ N≥B,∀ a,
        (hits (Back S (fun _=>Q N)) a N:ℝ)≤ε*N :=by
  classical
  have bound (k : ℕ) :=WalletOddBudgetSparse.fixed thin k (1/(k+1:ℝ)) (by positivity)
  choose threshold cap using bound
  let Q:=fun N : ℕ=>Nat.findGreatest (fun k=>threshold k≤N) N
  have mono : Monotone Q :=fun _ _ le=>Nat.findGreatest_mono (fun _ small=>small.trans le) le
  have late (k : ℕ) : ∃ B,∀ n,B≤n→k≤Q n :=
    ⟨max k (threshold k),fun n big=>Nat.le_findGreatest (by omega) (by omega)⟩
  refine ⟨Q,mono,late,?_⟩
  intro ε ep
  obtain ⟨k,kb⟩:=exists_nat_ge (1/ε)
  obtain ⟨B,cheap⟩:=late k
  refine ⟨max B (threshold 0),?_⟩
  intro N large a
  have ok : threshold (Q N)≤N :=Nat.findGreatest_spec (P:=fun k=>threshold k≤N) (Nat.zero_le N) (by omega : threshold 0≤N)
  have small:=cap (Q N) N ok a
  apply small.trans (mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N))
  have order : (k:ℝ)≤Q N :=by exact_mod_cast cheap N (by omega)
  have one : 1≤(k:ℝ)*ε :=(div_le_iff₀ ep).mp kb
  apply (div_le_iff₀ (by positivity : 0<(Q N:ℝ)+1)).mpr
  nlinarith only [one,mul_le_mul_of_nonneg_right order ep.le,ep.le]

private theorem origin (Q : ℕ→ℕ) (mono : Monotone Q) {S : ℕ→Prop} (N : ℕ) :
    hits (Back S Q) 0 N ≤ hits (Back S (fun _=>Q N)) 0 N :=by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨time,hit⟩:=Finset.mem_filter.mp hi
  obtain ⟨d,site,cost⟩:=hit
  exact Finset.mem_filter.mpr ⟨time,d,site,cost.trans (mono (by simpa using (Finset.mem_range.mp time).le))⟩

theorem natural {S : ℕ→Prop} (thin : Sparse S) :
    ∃ Q : ℕ→ℕ,Monotone Q ∧ (∀ k,∃ B,∀ n,B≤n→k≤Q n) ∧
      ∀ ε : ℝ,0<ε → ∃ B,∀ N≥B,(hits (Back S Q) 0 N:ℝ)≤ε*N :=by
  obtain ⟨Q,mono,late,cap⟩:=scale thin
  refine ⟨Q,mono,late,?_⟩
  intro ε ep
  obtain ⟨B,bd⟩:=cap ε ep
  exact ⟨B,fun N big=>(Nat.cast_le.mpr (origin Q mono N)).trans (bd N big 0)⟩

#print axioms scale
#print axioms natural
end
end CollatzConjecture.WalletOddBudgetDiagonal
