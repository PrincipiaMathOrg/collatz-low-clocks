import Collatz.Community.Ledger.B09SignedExit

/-! Finite repetitions of a growing mixed word. The signed loop count
is 18. Each signed expansion is followed by a three-step contraction. -/
namespace CollatzConjecture.B09MixedRepeat
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def G (r : ℕ) := 6661324248839560303+2^68*r
def Y (r : ℕ) := 19756206370967509301+875351913052098873672*r
def V (r : ℕ) := 7408577389112815988+3^43*r

theorem shape (r : ℕ) :
    9*G r+25=256*(8^18*(13+576*r)) ∧ 8*Y r+5=81*(9^18*(13+576*r)) ∧
    8*V r=3*Y r+1 ∧ Y r%8=5 ∧ G r<V r := by
  unfold G Y V
  refine ⟨by ring,by ring,by ring,by omega,by omega⟩

theorem travel {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (r : ℕ) : Q P (G r) ↔ Q P (V r) := by
  obtain ⟨e,o,v,c,_⟩ := shape r
  rw [B09SignedExit.pulse inv e o]
  obtain ⟨a,h⟩ : ∃ a, Y r=5+8*a := ⟨Y r/8,by omega⟩
  have l := shortcutLabel_add_mul_of_eq (k:=3) (r:=5) (y:=2) (c:=1)
    (β:=8) (γ:=3) (u:=1) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) a
  have u := shortcutLabel_add_mul_of_eq (k:=3) (r:=44) (y:=17) (c:=1)
    (β:=72) (γ:=27) (u:=9) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) a
  unfold Q
  rw [h,show 9*(5+8*a)-1=44+72*a by omega,l,u,show V r=2+3*a by omega,
      show 9*(2+3*a)-1=17+27*a by omega]

/-- Exact binary and ternary valuations at every interior block start. -/
def Tag (x : ℕ) : Prop :=
  (∃ a, Odd a ∧ 9*x+25=2^62*a) ∧ (∃ b, b%3≠0 ∧ 8*x+5=3*b)

theorem tagged {r s : ℕ} (join : V r=G s) : Tag (V r) := by
  refine ⟨⟨13+576*s,Nat.odd_iff.mpr (by omega),?_⟩,⟨Y r+2,?_,?_⟩⟩
  · rw [join,(shape s).1];ring
  · unfold Y;omega
  · rw [(shape r).2.2.1];ring

def Repeat : ℕ → ℕ → Prop
  | 0,_ => True
  | k+1,x => ∃ r, x=G r ∧ Repeat k (V r)

-- Same CRT argument as Lower16AdjacentProgressions.crt.
private theorem crt {g p : ℕ} (cop : g.Coprime p) (gpos : 0<g) (ppos : 0<p) (f a : ℕ) :
    ∃ u v,f+g*u=a+p*v :=by
  let c:=Nat.chineseRemainder cop f a
  let n:=(c:ℕ)+g*p*(f+a+1)
  have gp : 0<g*p :=Nat.mul_pos gpos ppos
  have large : f+a+1≤n :=by
    have bound:=Nat.le_mul_of_pos_left (f+a+1) gp
    dsimp [n];omega
  have left : n≡f [MOD g] :=by
    change ((c:ℕ)+g*p*(f+a+1))%g=f%g
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left];exact c.property.1
  have right : n≡a [MOD p] :=by
    change ((c:ℕ)+g*p*(f+a+1))%p=a%p
    rw [Nat.mul_comm g p,Nat.mul_assoc,Nat.add_mul_mod_self_left];exact c.property.2
  obtain ⟨u,hu⟩:=left.symm.dvd'
  obtain ⟨v,hv⟩:=right.symm.dvd'
  exact ⟨u,v,by omega⟩

theorem any_stride (k f g : ℕ) (odd : Odd g) : ∃ n, Repeat k (f+g*n) := by
  induction k generalizing f g with
  | zero => exact ⟨0,trivial⟩
  | succ k ih =>
    have pos : 0<g := by obtain ⟨i,h⟩ := odd; omega
    obtain ⟨u,v,eq⟩ := crt (odd.coprime_two_right.pow_right 68) pos
      (by positivity) f 6661324248839560303
    have next : Odd (3^43*g) := (show Odd (3^43:ℕ) by decide).mul odd
    obtain ⟨l,h⟩ := ih (V v) _ next
    refine ⟨u+2^68*l,v+g*l,?_,?_⟩
    · unfold G
      rw [Nat.mul_add g,←Nat.add_assoc,eq];ring
    · rw [show V (v+g*l)=V v+3^43*g*l by unfold V;ring];exact h

/-- Actual B09 starts at depth seven realize any finite number of blocks. -/
theorem b09 (k M : ℕ) : ∃ j q g, M≤j ∧ Odd q ∧
    48341+59049*j=2^7*q ∧ 3^8*q+1=8*g ∧ b9 j<g ∧ Repeat k g := by
  obtain ⟨n,h⟩ := any_stride k (310170455+387420489*M) 387420489 (by decide)
  exact ⟨819+1024*(M+n),378199+472392*(M+n),
    (310170455+387420489*M)+387420489*n,by omega,Nat.odd_iff.mpr (by omega),
    by ring,by ring,by unfold b9;omega,h⟩

#print axioms b09
#print axioms tagged
#print axioms travel
end CollatzConjecture.B09MixedRepeat
