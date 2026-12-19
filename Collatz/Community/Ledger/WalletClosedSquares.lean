import Collatz.Community.Ledger.WalletFiniteSquare
import Collatz.Community.Ledger.WalletMergeClasses
namespace CollatzConjecture.WalletClosedSquares
open WalletFiniteSquare
set_option maxHeartbeats 480000
private theorem later {x y i j : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) (s : ℕ) :
    shortcutStep^[s+i] x=shortcutStep^[s+j] y :=by rw [Function.iterate_add_apply,Function.iterate_add_apply,hit]
theorem exact {p q : Pair} {h n x y : ℕ} {win : Bool} (scr : screen p q h win=true)
    (left : ∀ i≤h+1,shortcutStep^[i] x=atLift (run p i) n)
    (right : ∀ j≤h+1,shortcutStep^[j] y=atLift (run q j) n)
    {i j : ℕ} (ih : i≤h+1) (jh : j≤h+1) :
    shortcutStep^[i] x=shortcutStep^[j] y ↔ i=h+1 ∧ j=h+1 ∧ win=true :=by
  simp only [screen,Bool.and_eq_true,Bool.not_eq_true'] at scr
  obtain ⟨⟨boundary,first⟩,last⟩:=scr
  constructor
  · intro hit
    have convert {a b : ℕ} (ah : a≤h+1) (bh : b≤h+1) (contact : shortcutStep^[a] x=shortcutStep^[b] y) :
        possible (run p a) (run q b)=true :=sound ((left a ah).symm.trans (contact.trans (right b bh)))
    have equal : i=j :=by
      rcases Nat.lt_trichotomy i j with down|same|up
      · have edge:=later hit (h+1-j)
        have high : h+1-j+j=h+1:=by omega
        rw [high] at edge
        have fast : h+1-j+i<h+1:=by omega
        have impossible:=(edges_sound boundary fast).2
        rw [convert fast.le le_rfl edge] at impossible;contradiction
      · exact same
      · have edge:=later hit (h+1-i)
        have high : h+1-i+i=h+1:=by omega
        rw [high] at edge
        have fast : h+1-i+j<h+1:=by omega
        have impossible:=(edges_sound boundary fast).1
        rw [convert le_rfl fast.le edge] at impossible;contradiction
    subst j
    have final : i=h+1 :=by
      by_contra no
      have early:=WalletMergeClasses.propagate (show i≤h by omega) hit
      rw [convert (by omega) (by omega) early] at first;contradiction
    subst i;refine ⟨rfl,rfl,?_⟩
    cases win
    · simp only [Bool.false_eq_true,if_false,Bool.not_eq_true'] at last
      rw [convert le_rfl le_rfl hit] at last;contradiction
    · rfl
  · rintro ⟨rfl,rfl,rfl⟩
    simp only [ite_true,decide_eq_true_eq] at last
    exact (left (h+1) le_rfl).trans ((congrArg (fun z=>atLift z n) last).trans (right (h+1) le_rfl).symm)
theorem on_row {z a y b c d h : ℕ} (horizon : c+d=h+1) (win : ℕ→Bool)
    (check : ∀ r : Fin (2^d),screen (initial z a c d r) (initial y b c d r) h (win r)=true)
    (t i j : ℕ) (lo : i≤h+1) (hi : j≤h+1) :
    shortcutStep^[i] (localCurve z a c t)=shortcutStep^[j] (localCurve y b c t) ↔
      i=h+1 ∧ j=h+1 ∧ win (t%2^d)=true :=by
  let r:=t%2^d;let n:=t/2^d
  have shape : r+2^d*n=t:=Nat.mod_add_div ..
  apply exact (n:=n) (check ⟨r,Nat.mod_lt _ (Nat.two_pow_pos _)⟩) _ _ lo hi
  · intro k low;exact (congrArg (fun v=>shortcutStep^[k] (localCurve z a c v)) shape.symm).trans (transfer z a c d r n k (by omega))
  · intro k low;exact (congrArg (fun v=>shortcutStep^[k] (localCurve y b c v)) shape.symm).trans (transfer y b c d r n k (by omega))
#print axioms on_row
end CollatzConjecture.WalletClosedSquares
