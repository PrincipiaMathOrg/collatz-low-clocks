import Collatz.Community.Ledger.WalletReciprocalReplacement
namespace CollatzConjecture.WalletFifteenGap
open WalletFiveEqualRank (Q)
open private lift label from Collatz.Community.Ledger.WalletReciprocalReplacement

def B (h : ℕ) :=82+288*h
def A (h : ℕ) :=568+1944*h

theorem lower (h : ℕ) : shortcutStep^[5] (B h)=shortcutStep^[3] (A h) :=by
  unfold B A
  rw [lift 82 288 5 71 9 h (by decide) (by decide +kernel),lift 568 1944 3 71 243 h (by decide) (by decide +kernel),
    show shortcutSlope 5 82=27 by decide +kernel,show shortcutSlope 3 568=1 by decide +kernel]
theorem upper (h : ℕ) : shortcutStep^[2] (9*B h-1)=A h-15 :=by
  rw [show 9*B h-1=737+2592*h by unfold B;omega,
    lift 737 2592 2 553 648 h (by decide) (by decide +kernel),
    show shortcutSlope 2 737=3 by decide +kernel]
  unfold A
  omega
theorem agreement {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (h : ℕ) :
    Q P (B h) ↔ (P (A h) ↔ P (A h-15)) :=by
  have l:=label hp 5 (B h)
  rw [lower] at l
  have r:=label hp 2 (9*B h-1)
  rw [upper] at r
  exact iff_congr (l.trans (label hp 3 (A h)).symm) r
theorem row235 (h : ℕ) : (A h)%576=568 ↔ 8∣h :=by
  unfold A;omega
theorem affordable (h : ℕ) : (A h)/8<B h :=by unfold B A;omega
theorem price_barrier (h : ℕ) : B h<A h :=by unfold B A;omega

def check (n x y : ℕ) : Bool := decide (shortcutStep^[n] x=shortcutStep^[n] y)
theorem sound {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {n x y : ℕ} (ok : check n x y=true) : P x ↔ P y :=by
  have eq : shortcutStep^[n] x=shortcutStep^[n] y :=of_decide_eq_true ok
  have l:=label hp n x
  rw [eq] at l;exact l.trans (label hp n y).symm
theorem later {k n x y : ℕ} (le : k≤n) (meet : shortcutStep^[k] x=shortcutStep^[k] y) :
    check n x y=true :=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
  unfold check
  apply decide_eq_true
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,meet]
#print axioms agreement
end CollatzConjecture.WalletFifteenGap
