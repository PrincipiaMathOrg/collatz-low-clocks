import Collatz.Ledger.HLScopeEntropy

/-!
# Long periodic factors bound the reflected spacing parameter

Fix p. Windows of arbitrary length matching a copy shifted by p
survive every signed map. In an escaping reflected model every
sufficiently long window contains the start of an r-spacing, so r≤p.
-/

namespace CollatzConjecture.HLScopeFactors

open HLPriority HLRestartPrice HLScopeFilter HLScopeLagScore
open HLScopeMirror (Model)

variable {x e f P X Q : Seq} {m r U C d j n i p : ℕ}

def Limit (p : ℕ) (e : Seq) := ∀ n, ∃ i, read e n i=read e n (i+p)

theorem Limit.tail (h : Limit p e) (s : ℕ) : Limit p (fun n => e (s+n)) := by
  intro n
  obtain ⟨i,t⟩ := h (s+n)
  refine ⟨i,agree (fun k l => ?_)⟩

  rw [show s+(i+k)=i+(s+k) by omega,show s+(i+p+k)=i+p+(s+k) by omega]
  exact get t _ (by omega)

theorem Limit.cons (h : Limit p e) (s : ℕ) : Limit p (HLRestartPrice.cons s e) := by
  intro n
  obtain ⟨i,t⟩ := h n
  refine ⟨i+1,agree (fun k l => ?_)⟩
  rw [show i+1+k=i+k+1 by omega,show i+1+p+k=i+p+k+1 by omega]
  exact get t _ l

theorem Limit.signed {a b : Terms} {D : ℕ} {w : Seq} (h : Limit p e)
    (s : Schedule x e a b d D w) : Limit p (out w) := by
  obtain ⟨v,c,S,t⟩ := rule s
  intro n
  obtain ⟨i,j⟩ := h (n+v)
  exact ⟨i,t.predict j⟩

def periodTest (p : ℕ) : Test where
  holds := Limit p
  tail := fun h i => h.tail i
  signed := fun s h => h.signed s

theorem period_stable (p : ℕ) : HLRestartPrice.Prefix (periodTest p) :=
  fun h i => Limit.cons h i

theorem Limit.retain (h : Limit p e) (v : HLAllPrimes.Preserve e f) : Limit p f :=
  v (periodTest p) (period_stable p) h

theorem pulse_rise (c : Model e P X Q m r U C d j) (n k : ℕ) :
    P (n+k) ≤ P n+r*k := by
  have a := c.grid (n+k)
  rw [Nat.mul_add] at a
  have := c.grid n
  have := c.mono (Nat.le_add_right n k)
  omega

theorem hit (c : Model e P X Q m r U C d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (i : ℕ) :
    ∃ n, i ≤ P n ∧ P n ≤ i+r+r*(d+j+1) ∧ P (n+1)=P n+r := by
  obtain ⟨k,w⟩ := next_exists c.src.inc c.src.zero i
  obtain ⟨a,l,v⟩ := HLScopeMirror.cover c.inc c.start k
  have y := (HLScopeTile.caps c hx u).1
  have g := c.spans a
  have z : ∃ b, a+1 ≤ b ∧ b < a+1+m ∧ Q b+1 < Q (b+1) := by
    by_contra! bad
    have e (t) (lt : t ≤ m) : Q (a+1+t) ≤ Q (a+1)+t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [← Nat.add_assoc (a+1) t 1]
        have := bad (a+1+t) (by omega) (by omega)
        have := ih (by omega)
        omega
    have := e m le_rfl
    have := c.spans (a+1)
    have := c.pj
    omega
  obtain ⟨b,lb,ub,h⟩ := z
  have q := c.inc.monotone lb
  have b' : b ≤ a+m := by omega
  have l' := c.inc.monotone b'
  have a' := c.src.inc.monotone (show k ≤ Q b+1 by omega)
  have t := c.src.inc.monotone (show Q b+1 ≤ k+(d+j+1) by omega)
  have o := offset c w
  have := pulse_rise c k (d+j+1)
  exact ⟨Q b+1,w.1.trans a',by omega,c.long (by omega : Q b < Q b+1) h⟩

theorem period_cap (c : Model e P X Q m r U C d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (a : 0 < p) (l : Limit p e) : r ≤ p := by
  obtain ⟨i,h⟩ := l (r+r*(d+j+1)+1)
  obtain ⟨n,v,w,s⟩ := hit c hx u i
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le v
  have q := get h k (by omega)
  rw [← t,show i+p+k=P n+p by omega,c.src.two] at q
  by_contra! g
  rw [c.src.one n _ (by omega) (by omega)] at q
  omega

#print axioms Limit.signed
#print axioms Limit.retain
#print axioms hit
#print axioms period_cap

end CollatzConjecture.HLScopeFactors
