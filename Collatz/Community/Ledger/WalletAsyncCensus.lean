import Collatz.Community.Ledger.WalletUnequalClocks
namespace CollatzConjecture.WalletAsyncCensus
open Finset
open WalletPairedWords (Arm)
open WalletUnequalClocks (Contact)
set_option maxHeartbeats 520000
def singles (w : Finset ℕ) (p q : Arm) (i j : ℕ) := w.filter fun r=>Contact p q i j r
def row (w : Finset ℕ) (p q : Arm) (j : ℕ) := (range j).biUnion fun i=>singles w p q i j
def off (w : Finset ℕ) (p q : Arm) : ℕ→Finset ℕ
  | 0 => ∅
  | j+1 => off w p q j ∪ row w p q (j+1) ∪ row w q p (j+1)

theorem ones (w : Finset ℕ) (p q : Arm) {i j : ℕ} (lt : i<j) : (singles w p q i j).card≤2^j := by
  rw [←card_range (2^j)]
  apply card_le_card_of_injOn (fun r=>r%2^j)
  · exact fun _ _=>mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  · intro x hx y hy eq
    exact WalletUnequalClocks.inject lt le_rfl (mem_filter.mp hx).2 (mem_filter.mp hy).2 eq
theorem each (w : Finset ℕ) (p q : Arm) (j : ℕ) : (row w p q j).card≤j*2^j := by
  calc
    _ ≤ ∑ i∈range j,(singles w p q i j).card := card_biUnion_le
    _ ≤ ∑ _ ∈range j, 2^j := sum_le_sum (fun i hi=>ones w p q (mem_range.mp hi))
    _ = _ := by simp

theorem size (w : Finset ℕ) (p q : Arm) (H : ℕ) : (off w p q H).card ≤ 4*H*2^H := by
  induction H with
  | zero => simp [off]
  | succ j ih =>
    have inc:=(card_union_le (off w p q j ∪ row w p q (j+1)) (row w q p (j+1))).trans
      ((Nat.add_le_add (card_union_le ..) (each w q p (j+1))).trans
        (Nat.add_le_add_right (Nat.add_le_add ih (each w p q (j+1))) _))
    unfold off;apply inc.trans;rw [pow_succ]
    exact (Nat.le_add_right _ (4*2^j)).trans_eq (by ring)

theorem included {w : Finset ℕ} {p q : Arm} {H i j r : ℕ} (mem : r∈w) (hi : i≤H) (hj : j≤H)
    (apart : i≠j) (hit : Contact p q i j r) : r∈off w p q H := by
  induction H with
  | zero => omega
  | succ k ih =>
    by_cases lastJ : j=k+1
    · subst j;apply mem_union_left;apply mem_union_right
      exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨mem,hit⟩⟩
    by_cases lastI : i=k+1
    · subst i;apply mem_union_right
      exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨mem,hit.symm⟩⟩
    exact mem_union_left _ (mem_union_left _ (ih (by omega) (by omega)))

def simple (w : Finset ℕ) (p q : Arm) (H : ℕ) := w.filter (fun r=>¬Contact p q H H r)
def independent (w : Finset ℕ) (p q : Arm) (H : ℕ) := simple w p q H \ off w p q H
theorem survives {w p q H r} (mem : r∈independent w p q H) (i j : ℕ) (hi : i≤H) (hj : j≤H) :
    ¬Contact p q i j r := by
  obtain ⟨inside,clean⟩:=mem_sdiff.mp mem
  obtain ⟨seen,diagonal⟩:=mem_filter.mp inside
  intro hit
  by_cases eq : i=j
  · subst j;exact diagonal (WalletMergeClasses.propagate hi hit)
  · exact clean (included seen hi hj eq hit)
private theorem reason {w : Finset ℕ} {p q : Arm} {H r : ℕ} (bad : r∈off w p q H) :
    ∃ i≤H, ∃ j≤H, i≠j ∧ Contact p q i j r := by
  induction H with
  | zero => simp [off] at bad
  | succ k ih =>
    rcases mem_union.mp bad with earlier|reverse
    · rcases mem_union.mp earlier with old|front
      · obtain ⟨i,hi,j,hj,ne,hit⟩:=ih old
        exact ⟨i,by omega,j,by omega,ne,hit⟩
      · obtain ⟨i,small,seen⟩:= mem_biUnion.mp front
        have lt:=mem_range.mp small
        exact ⟨i,lt.le,k+1,le_rfl,lt.ne,(mem_filter.mp seen).2⟩
    · obtain ⟨j,small,seen⟩:=mem_biUnion.mp reverse
      have lt:=mem_range.mp small
      exact ⟨k+1,le_rfl,j,lt.le,lt.ne',((mem_filter.mp seen).2).symm⟩

theorem exact {w p q H r} : r∈independent w p q H ↔
    r∈w ∧ ∀ i≤H, ∀ j≤H, ¬Contact p q i j r := by
  constructor
  · intro mem;exact ⟨(mem_filter.mp (mem_sdiff.mp mem).1).1,fun i hi j hj=>survives mem i j hi hj⟩
  · rintro ⟨mem,no⟩
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem,no H le_rfl H le_rfl⟩,?_⟩
    intro bad;obtain ⟨i,hi,j,hj,_,hit⟩:=reason bad
    exact no i hi j hj hit
theorem compare (w : Finset ℕ) (p q : Arm) (H : ℕ) :
    (independent w p q H).card ≤ (simple w p q H).card ∧
    (simple w p q H).card ≤ (independent w p q H).card + 4*H*2^H := by
  refine ⟨card_le_card sdiff_subset,?_⟩
  have cover : simple w p q H ⊆ independent w p q H ∪ off w p q H :=by
    intro r hr;by_cases used : r∈off w p q H
    · exact mem_union_right _ used
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hr,used⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left (size w p q H) _))
#print axioms compare
end CollatzConjecture.WalletAsyncCensus
