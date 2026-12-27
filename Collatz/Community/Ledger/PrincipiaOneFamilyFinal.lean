import Collatz.Community.Ledger.PrincipiaOneFamilyCoverC

namespace PrincipiaOneFamily

theorem invariant_constant {P : Nat → Prop} (L : Laws P) :
    ∀ n, 0<n → (P n ↔ P 1) :=
  allOfRoot L (certificateRoot L)

def shortcut (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2

def iter : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => iter k (shortcut n)

def ReachesOne (n : Nat) : Prop := ∃ k, iter k n = 1

theorem reaches_step (n : Nat) : ReachesOne n ↔ ReachesOne (shortcut n) := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero =>
      have hn : n=1 := h
      subst n
      exact ⟨1, by decide⟩
    | succ k => exact ⟨k,h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,h⟩

theorem lawsOfShortcut {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcut n))
    (gate : ∀ c : Nat, c%144=10 → (P c ↔ P (9*c-1))) : Laws P := by
  constructor
  · intro k
    have he : shortcut (2*k)=k := by
      unfold shortcut
      rw [if_pos (by omega)]
      omega
    simpa only [he] using inv (2*k)
  · intro k
    have ho : shortcut (2*k+1)=3*k+2 := by
      unfold shortcut
      rw [if_neg (by omega)]
      omega
    simpa only [ho] using inv (2*k+1)
  · intro k
    have hc : (144*k+10)%144=10 := by omega
    have he : 9*(144*k+10)-1=1296*k+89 := by omega
    simpa only [he] using gate (144*k+10) hc

theorem collatz_iff_profile214 :
    (∀ n : Nat, 0<n → ReachesOne n) ↔
    (∀ c : Nat, c%144=10 → (ReachesOne c ↔ ReachesOne (9*c-1))) := by
  constructor
  · intro h c hc
    have hp : 0<c := by omega
    have hq : 0<9*c-1 := by omega
    exact ⟨fun _ => h _ hq, fun _ => h _ hp⟩
  · intro gate n hn
    exact (invariant_constant (lawsOfShortcut reaches_step gate) n hn).mpr ⟨0,rfl⟩

#print axioms invariant_constant
#print axioms collatz_iff_profile214

end PrincipiaOneFamily
