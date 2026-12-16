import Collatz.Community.Ledger.WalletUnequalClocks
namespace CollatzConjecture.WalletIndependentMeet
open WalletPairedWords (Arm val)
open WalletUnequalClocks (Contact)
open WalletMergeClasses (atDepth bounded)
def exceptional (p q : Arm) (H : ℕ) : Set ℕ :=⋃ i : Fin (H+1),⋃ j : Fin (H+1),
    if i.val=j.val then ∅ else {t|Contact p q i j t}
theorem finite (p q : Arm) (H : ℕ) : (exceptional p q H).Finite:=by
  apply Set.finite_iUnion;intro i;apply Set.finite_iUnion;intro j
  split <;> rename_i h
  · exact Set.finite_empty
  · exact WalletUnequalClocks.finite h
theorem correct {p q : Arm} {H i j t : ℕ} (hi : i ≤ H) (hj : j ≤ H) (hit : Contact p q i j t) (clean : t∉exceptional p q H) : i=j:=by
  by_contra ne;apply clean
  refine Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,Set.mem_iUnion.mpr ⟨⟨j,by omega⟩,?_⟩⟩
  simpa only [if_neg ne,Set.mem_setOf_eq] using hit
def Async (p q : Arm) (d s m : ℕ) :=∃ K H,∀ n,K ≤ n → ∃ i ≤ H,∃ j ≤ H,Contact p q i j (s+2^d*m*n)
theorem synch {p q : Arm} {d s m : ℕ} (odd : Odd m) : Async p q d s m ↔ bounded p.base p.slope q.base q.slope d s m:=by
  constructor
  · rintro ⟨K,H,run⟩
    obtain ⟨bound,past⟩:=(finite p q H).bddAbove
    refine ⟨max K (bound+1),H,?_⟩;intro n enough
    obtain ⟨i,hi,j,hj,win⟩:=run n ((Nat.le_max_left ..).trans enough)
    have size:=Nat.le_mul_of_pos_left n (Nat.mul_pos (Nat.two_pow_pos d) (Odd.pos odd))
    have far : s+2^d*m*n∉exceptional p q H:=by intro seen;have cap:=past seen;omega
    have e:=correct hi hj win far
    exact ⟨i,hi,e ▸ win⟩
  · rintro ⟨K,H,run⟩;refine ⟨K,H,?_⟩;intro n afterK
    obtain ⟨i,hi,win⟩:=run n afterK;exact ⟨i,hi,i,hi,win⟩
theorem exact {p q : Arm} {d s m : ℕ} (odd : Odd m) : Async p q d s m ↔ atDepth p.base p.slope q.base q.slope d s:=
  (synch odd).trans (WalletMergeClasses.exact p.odd q.odd odd)
#print axioms exact
end CollatzConjecture.WalletIndependentMeet
