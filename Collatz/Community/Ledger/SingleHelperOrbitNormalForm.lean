import Collatz.Community.Ledger.Row314PaidCrossed
namespace CollatzConjecture.SingleHelperOrbitNormalForm
open Function
open ThreeLowPairRank (Q)
open Row314CommonRank (parent)
open Row314SmallerTransfers (Meets)

private theorem refl (n : ℕ) : Meets n n := ⟨0,0,rfl⟩
private theorem flip {x y : ℕ} (p : Meets x y) : Meets y x := by
  obtain ⟨i,j,h⟩:=p;exact ⟨j,i,h.symm⟩
private theorem chain {x y z : ℕ} (l : Meets x y) (r : Meets y z) : Meets x z := by
  obtain ⟨i,j,e⟩:=l;obtain ⟨k,s,f⟩:=r
  refine ⟨k+i,j+s,?_⟩
  rw [iterate_add_apply,iterate_add_apply,e,←f,←iterate_add_apply,←iterate_add_apply,Nat.add_comm k j]

private theorem invariant (z a : ℕ) : Meets a z ↔ Meets (shortcutStep a) z := by
  constructor
  · rintro ⟨i,j,eq⟩
    cases i with
    | zero =>
      refine ⟨0,j+1,?_⟩
      simpa only [iterate_succ_apply',iterate_zero_apply] using congrArg shortcutStep eq
    | succ i => exact ⟨i,j,by simpa only [iterate_succ_apply] using eq⟩
  · rintro ⟨i,j,eq⟩
    exact ⟨i+1,j,by simpa only [iterate_succ_apply] using eq⟩

private theorem equivalent {x y : ℕ} (m : Meets x y) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) : P x ↔ P y := by
  obtain ⟨i,j,eq⟩:=m
  have go (n k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  exact (go x i).trans (eq ▸ (go y j).symm)

def Transfer (x y c d : ℕ) :=
  ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → (P c ↔ P d) → (P x ↔ P y)

/-- A single helper, with any number of ordinary steps or repeated uses of
the same helper, gives exactly these three ordinary orbit configurations. -/
theorem normal_form (x y c d : ℕ) : Transfer x y c d ↔
    Meets x y ∨ (Meets x c ∧ Meets y d) ∨ (Meets x d ∧ Meets y c) := by
  classical
  constructor
  · intro action
    let H:=Meets x c ∨ Meets x d
    let P:=fun z=>Meets z x ∨ (H ∧ (Meets z c ∨ Meets z d))
    have pinv (z : ℕ) : P z ↔ P (shortcutStep z) := by
      exact or_congr (invariant x z) (and_congr_right fun _=>or_congr (invariant c z) (invariant d z))
    have edge : P c ↔ P d := by
      by_cases h : H
      · exact iff_of_true (.inr ⟨h,.inl (refl c)⟩) (.inr ⟨h,.inr (refl d)⟩)
      · have nc : ¬P c := by
          rintro (m|m)
          · exact h (.inl (flip m))
          · exact h m.1
        have nd : ¬P d := by
          rintro (m|m)
          · exact h (.inr (flip m))
          · exact h m.1
        exact iff_of_false nc nd
    have reached:= (action P pinv edge).mp (.inl (refl x))
    rcases reached with direct | ⟨xc|xd,yc|yd⟩
    · exact .inl (flip direct)
    · exact .inl (chain xc (flip yc))
    · exact .inr (.inl ⟨xc,yd⟩)
    · exact .inr (.inr ⟨xd,yc⟩)
    · exact .inl (chain xd (flip yd))
  · rintro (xy|⟨xc,yd⟩|⟨xd,yc⟩) P inv edge
    · exact equivalent xy inv
    · exact (equivalent xc inv).trans (edge.trans (equivalent yd inv).symm)
    · exact (equivalent xd inv).trans (edge.symm.trans (equivalent yc inv).symm)

def AtMostOne (W : ℕ → ℕ) (h : ℕ) : Prop :=
  Meets (parent h) (9*parent h-1) ∨
  ∃ c, 0<c ∧ c%9=1 ∧ W c<W (parent h) ∧ Transfer (parent h) (9*parent h-1) c (9*c-1)

/-- For the actual old tariff W, the negative PaidCrossed field of a genuine
Source removes every logically possible one-helper transfer across all
ordinary clocks. Only zero-helper ordinary coalescence can remain. -/
theorem residual_iff (W : ℕ → ℕ) (h : ℕ) (unpaid : ¬Row314PaidCrossed.PaidCrossed W h) :
    AtMostOne W h ↔ Meets (parent h) (9*parent h-1) := by
  constructor
  · rintro (meet|⟨c,pos,unit,lt,transfer⟩)
    · exact meet
    rcases (normal_form _ _ _ _).mp transfer with meet | ⟨l,r⟩ | ⟨l,r⟩
    · exact meet
    · exact (unpaid (.inl (.inr (.inr (.inl ⟨c,pos,unit,lt,l,r⟩))))).elim
    · exact (unpaid (.inr ⟨c,pos,unit,lt,l,r⟩)).elim
  · exact Or.inl

theorem true_failure {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (unpaid : ¬Row314PaidCrossed.PaidCrossed W h) (fails : ¬Q P (parent h)) : ¬AtMostOne W h :=
  fun hit=>fails (equivalent ((residual_iff W h unpaid).mp hit) inv)

#print axioms normal_form
#print axioms residual_iff
#print axioms true_failure
end CollatzConjecture.SingleHelperOrbitNormalForm
