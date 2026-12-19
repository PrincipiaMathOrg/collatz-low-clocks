import Collatz.Community.Ledger.Row314Exact62FourReadings

namespace CollatzConjecture.Row314CrestSignatureModel

open Row314Exact62FourReadings (four sign_iff expand_contact contract_contact)
open Row314SmallerTransfers (Meets)

/-- True is the minus character of the original ordinary head x = W - 1. -/
noncomputable def minus (W : ℕ) : Bool := by
  classical
  exact decide (four W)

theorem minus_true (W : ℕ) : minus W = true ↔ four W := by
  classical
  simp [minus]

private theorem split_odd (n : ℕ) (pos : 0 < n) :
    ∃ e u : ℕ, n = 2^e*u ∧ u%2=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨e,u,eqn,odd⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨e+1,u,by rw [show 2^(e+1)*u=2*(2^e*u) by rw [pow_succ]; ring, ←eqn]; omega,odd⟩
    · exact ⟨0,n,by simp,by omega⟩

def digit (e u : ℕ) : Bool := decide ((3^e*u)%4=3)

private theorem exact_digit (e u : ℕ) (odd : u%2=1) :
    minus (2^e*u) = digit e u := by
  classical
  simp only [minus, digit, sign_iff e u odd]

private theorem odd_product (u v : ℕ) (ou : u%2=1) (ov : v%2=1) : (u*v)%2=1 := by
  rw [Nat.mul_mod,ou,ov]

private theorem odd_twist (e u : ℕ) (ou : u%2=1) : (3^e*u)%2=1 := by
  apply odd_product _ _ _ ou
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem mod_four (u v : ℕ) (ou : u%2=1) (ov : v%2=1) :
    decide ((u*v)%4=3) = Bool.xor (decide (u%4=3)) (decide (v%4=3)) := by
  rw [Nat.mul_mod]
  rcases (show u%4=1 ∨ u%4=3 by omega) with hu|hu <;>
    rcases (show v%4=1 ∨ v%4=3 by omega) with hv|hv <;> rw [hu,hv] <;> decide

private theorem twist_mul (e w U : ℕ) (odd : w%2=1) (pos : 0<U) :
    minus (2^e*w*U) = Bool.xor (digit e w) (minus U) := by
  obtain ⟨f,v,rfl,hv⟩ := split_odd U pos
  rw [show 2^e*w*(2^f*v)=2^(e+f)*(w*v) by rw [pow_add]; ring,
    exact_digit _ _ (odd_product _ _ odd hv),exact_digit _ _ hv]
  unfold digit
  rw [show 3^(e+f)*(w*v)=(3^e*w)*(3^f*v) by rw [pow_add]; ring]
  exact mod_four _ _ (odd_twist _ _ odd) (odd_twist _ _ hv)

inductive Slot where
  /-- On this binary cylinder the odd part is w+4*k*j. -/
  | fixed (e w k : ℕ)
  /-- On this binary cylinder the residual factor is the common affine form U+V*j. -/
  | varying (e w : ℕ)
  deriving Inhabited

def Slot.a (m : Slot) (U : ℕ) : ℕ :=
  match m with | .fixed e w _ => 2^e*w | .varying e w => 2^e*w*U

def Slot.b (m : Slot) (V : ℕ) : ℕ :=
  match m with | .fixed e _ k => 2^e*(4*k) | .varying e w => 2^e*w*V

def Slot.odd (m : Slot) : ℕ :=
  match m with | .fixed _ w _ | .varying _ w => w

def Slot.read (m : Slot) (variableMinus : Bool) : Bool :=
  match m with | .fixed e w _ => digit e w | .varying e w => Bool.xor (digit e w) variableMinus

theorem Slot.sound (m : Slot) (U V j : ℕ) (pos : 0<U) (odd : m.odd%2=1) :
    minus (m.a U+m.b V*j) = m.read (minus (U+V*j)) := by
  cases m with
  | fixed e w k =>
    change w%2=1 at odd
    change minus (2^e*w+2^e*(4*k)*j) = digit e w
    have h : (w+4*(k*j))%2=1 := by omega
    rw [show 2^e*w+2^e*(4*k)*j=2^e*(w+4*(k*j)) by ring,exact_digit _ _ h]
    unfold digit
    rw [show 3^e*(w+4*(k*j))=3^e*w+4*(3^e*k*j) by ring]
    rw [show (3^e*w+4*(3^e*k*j))%4=(3^e*w)%4 by omega]
  | varying e w =>
    change w%2=1 at odd
    change minus (2^e*w*U+2^e*w*V*j) = Bool.xor (digit e w) (minus (U+V*j))
    rw [show 2^e*w*U+2^e*w*V*j=2^e*w*(U+V*j) by ring]
    exact twist_mul _ _ _ odd (by omega)

/-- A minus licenses the expanded neighbour on the original shortcut orbit. -/
theorem expanded (x : ℕ) (h : minus (x+1)=true) : Meets x (3*x+2) := by
  obtain ⟨a,w,hw,odd⟩ := split_odd (x+1) (by omega)
  have hh := (minus_true _).mp h
  rw [hw] at hh
  have hit := expand_contact a w odd hh
  rw [←hw] at hit
  simpa only [show x+1-1=x by omega, show 3*(x+1)-1=3*x+2 by omega] using hit

/-- A plus licenses the contracted neighbour when x is precisely 3*y+2. -/
theorem contracted (x y : ℕ) (hxy : x=3*y+2) (h : minus (x+1)=false) : Meets x y := by
  obtain ⟨a,u,hu,odd⟩ := split_odd (y+1) (by omega)
  have hw : x+1=2^a*(3*u) := by rw [show 2^a*(3*u)=3*(2^a*u) by ring,←hu];omega
  have hn : ¬four (x+1) := fun f => by have := (minus_true _).mpr f; simp_all
  rw [hw] at hn
  have hit := contract_contact a u odd hn
  rw [←hw,←hu] at hit
  simpa using hit

end CollatzConjecture.Row314CrestSignatureModel
