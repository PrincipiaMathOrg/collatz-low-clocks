import Collatz.Community.Ledger.WalletGermEquivalence
import Collatz.Community.Ledger.WalletPhaseJump
namespace CollatzConjecture.WalletGermParity
open WalletAffineRibbon (grade score)
open AffineMergeChecker
open WalletAffineGermColor (shade)
local notation "T" => shortcutStep

private theorem even_clock (k : ℕ) : T^[2*k] 1=1 :=by
  simpa using WalletClockPaddingCore.repeat2 1 (Or.inl rfl) k 0

private theorem same_at {a b h k : ℕ} (hit : T^[h] a=1) (sync : T^[k] a=T^[k] b) :
    T^[h+2*k] b=1 :=by
  have low : T^[h+2*k] a=1 :=by
    rw [Nat.add_comm,Function.iterate_add_apply,hit,even_clock]
  have move : T^[h+2*k] a=T^[h+2*k] b :=by
    calc T^[h+2*k] a=T^[(h+k)+k] a :=by rw [show h+2*k=(h+k)+k by omega]
         _ = T^[(h+k)+k] b :=by simpa only [Function.iterate_add_apply] using congrArg (T^[h+k]) sync
         _ = _ :=by rw [show h+2*k=(h+k)+k by omega]
  exact move ▸ low

theorem parity {f g : Aff} {t : ℕ} (sync : WalletAffineClockGrade.Sync (f.eval t) (g.eval t))
    (same : grade f.s%2=grade g.s%2) :
    shade (fun x=>x%2=0) 0 f t ↔ shade (fun x=>x%2=0) 0 g t :=by
  obtain ⟨k,agree⟩:=sync
  have go {f g : Aff} (same : grade f.s%2=grade g.s%2) (ag : T^[k] (f.eval t)=T^[k] (g.eval t)) :
      shade (fun x=>x%2=0) 0 f t → shade (fun x=>x%2=0) 0 g t :=by
    rintro ⟨h,hit,color⟩
    refine ⟨h+2*k,same_at hit ag,?_⟩
    simp only [Nat.cast_zero,sub_zero] at color ⊢
    unfold score at *;push_cast;omega
  exact ⟨go same agree,go same.symm agree.symm⟩

theorem unit_parity {f : Aff} {z : ℕ} (sp : 0<f.s) (ap : 1≤f.a) (h : WalletPhaseJump.hit (f.eval z)=true) :
    shade (fun x=>x%2=0) 0 f z ↔ shade (fun x=>x%2=0) 0 f.nine z :=by
  apply parity
  · rw [Aff.eval_nine _ ap];exact WalletPhaseJump.hit_sound h
  · change grade f.s%2=grade (9*f.s)%2
    rw [WalletAffineRibbon.grade_nine sp];omega

inductive PositiveRoute (H : List Aff) (z : ℕ) : Aff→Aff→Prop where
  | orbit {f g : Aff} (p : 0<f.s) (q : 0<g.s) (h : WalletGermContacts.Meet f g z) : PositiveRoute H z f g
  | buy {f : Aff} (m : f∈H) : PositiveRoute H z f f.nine
  | reverse {f g : Aff} (h : PositiveRoute H z f g) : PositiveRoute H z g f
  | trans {f g k : Aff} (l : PositiveRoute H z f g) (r : PositiveRoute H z g k) : PositiveRoute H z f k

theorem color {H : List Aff} {z : ℕ} {f g : Aff} (E : ℤ→Prop) (path : PositiveRoute H z f g)
    (fund : ∀ p∈H,shade E 0 p z↔shade E 0 p.nine z) : shade E 0 f z↔shade E 0 g z :=by
  induction path with
  | orbit l r h=>exact WalletGermEquivalence.same_color l r h E
  | buy h=>exact fund _ h
  | reverse h ih=>exact ih.symm
  | trans h j ih jh=>exact ih.trans jh

#print axioms unit_parity
#print axioms color
end CollatzConjecture.WalletGermParity
