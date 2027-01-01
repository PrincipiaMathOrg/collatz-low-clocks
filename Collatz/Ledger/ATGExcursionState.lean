import Collatz.Ledger.ATGExcursionSum

/-!
# A two-representative check of a paired transition

The signed offset is stored by two nonnegative representatives a,b.
At grade gap q the two actual values have the form a+u, b+3^q*u.
A new input bit toggles the parity of u. Both branches are checked
at the representatives alone, with no assumption on the quotient.
-/

namespace CollatzConjecture.ATGExcursionState

open ATGExcursionEdges ATGExcursionPrice ATGExcursionTail ATGExcursionSum

structure Shape where
  q : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

def Orient (z x y : ℕ) : Prop := x = z ∧ y = z+1 ∨ x = z+1 ∧ y = z

def Rel (s : Shape) (p h a b P : ℕ) : Prop :=
  p + s.q = P ∧ h = P ∧ s.a ≤ a ∧ b = s.b + 3^s.q*(a-s.a)

instance (s : Shape) (p h a b P : ℕ) : Decidable (Rel s p h a b P) := by
  unfold Rel
  infer_instance

def Fit (s : Shape) (t z P : ℕ) : Prop :=
  ∃ x y, Orient z x y ∧ Rel s (shortcutOddCount t x) (shortcutOddCount t y)
    (shortcutStep^[t] x) (shortcutStep^[t] y) P

def Goes (s : Shape) (e : ℕ) (r : Shape) (d : ℕ) : Prop :=
  let l := s.a+e
  let h := s.b+3^s.q*e
  let p := l%2
  let q := s.q+h%2
  (Rel r p q (shortcutStep l) (shortcutStep h) (s.q+d) ∨
   Rel r q p (shortcutStep h) (shortcutStep l) (s.q+d))

instance (s : Shape) (e : ℕ) (r : Shape) (d : ℕ) : Decidable (Goes s e r d) := by
  unfold Goes
  exact inferInstanceAs (Decidable (_ ∨ _))

theorem Orient.flip {z x y : ℕ} (h : Orient z x y) : Orient z y x := by
  unfold Orient at *
  tauto

theorem Orient.lift {z x y : ℕ} (h : Orient z x y) (v : ℕ) :
    Orient (z+v) (x+v) (y+v) := by
  unfold Orient at *
  omega

theorem Rel.lift {s : Shape} {p h a b P : ℕ} (r : Rel s p h a b P) (u v : ℕ) :
    Rel s (u+p) (u+h) (a+3^p*v) (b+3^h*v) (u+P) := by
  obtain ⟨hp,hh,ha,hb⟩ := r
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [show a+3^p*v-s.a = a-s.a+3^p*v by omega, hb, hh, ← hp, pow_add]
  ring

theorem trits_lift (q b u : ℕ) : trits q (b+3^q*u) = trits q b := by
  induction q generalizing b with
  | zero => rfl
  | succ q ih =>
    rw [trits, trits, pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by decide), ih]

theorem ladder_lift (q a b u : ℕ) : ladder q (a+u) (b+3^q*u) = ladder q a b := by
  rw [ladder, trits_lift, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_sub_add_right, Nat.add_sub_add_right]
  rfl

theorem price_zero_flip (p a b : ℕ) : price p 0 a b = price p 0 b a := by
  simp only [price, ladder, trits, pow_zero, Nat.div_one]
  rw [Nat.add_comm (b-a)]

theorem price_rel {s : Shape} {p h a b P : ℕ} (r : Rel s p h a b P) :
    price p (h-p) a b = min (ladder s.q s.a s.b) (2*P+3) := by
  obtain ⟨hp,hh,ha,hb⟩ := r
  have hl := ladder_lift s.q s.a s.b (a-s.a)
  rw [Nat.add_sub_of_le ha, ← hb] at hl
  rw [price, show h-p = s.q by omega, hp, hl]

theorem Fit.price_eq {s : Shape} {t z P : ℕ} (r : Fit s t z P) :
    charge t z = min (ladder s.q s.a s.b) (2*P+3) := by
  obtain ⟨x,y,o,h⟩ := r
  have hp := h.1
  have hq := h.2.1
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold charge orderPair
    rw [ite_eq_left (by omega : shortcutOddCount t x ≤ shortcutOddCount t (x+1))]
    exact price_rel h
  · unfold charge orderPair
    split
    · dsimp only
      have hx : shortcutOddCount t y = shortcutOddCount t (y+1) := by omega
      have hr := price_rel h
      rw [hx, Nat.sub_self] at hr ⊢
      exact (price_zero_flip _ _ _).trans hr
    · exact price_rel h

theorem Fit.large_iff {s : Shape} {t z P : ℕ} (r : Fit s t z P) :
    Large 23 t z ↔ 23*2^t < 3^P := by
  obtain ⟨x,y,o,h⟩ := r
  have h1 : 3^shortcutOddCount t x ≤ (3:ℕ)^P :=
    Nat.pow_le_pow_right (by decide) (by have := h.1; omega)
  have h2 := h.2.1
  rw [Large, shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow]
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [h2] <;> omega

theorem Fit.met {t z P : ℕ} (h : Fit ⟨0,0,0⟩ t z P) : Met t z := by
  obtain ⟨x,y,o,hp,hq,ha,hb⟩ := h
  simp only [Nat.add_zero, zero_add, pow_zero, one_mul, Nat.sub_zero] at hp hb
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by omega,by omega⟩

theorem half_step (x u : ℕ) :
    shortcutStep (x+2*u) = shortcutStep x+3^(x%2)*u := by
  have h := shortcutIterate_add_pow 1 x u
  rw [shortcutSlope_eq_three_pow, odd_next] at h
  simpa [shortcutOddCount] using h

theorem advance {s r : Shape} {e d v t z x y P : ℕ}
    (o : Orient z x y)
    (R : Rel s (shortcutOddCount t x) (shortcutOddCount t y)
      (shortcutStep^[t] x) (shortcutStep^[t] y) P)
    (he : (shortcutStep^[t] x-s.a + 3^shortcutOddCount t x*v)%2 = e)
    (ok : Goes s e r d) :
    Fit r (t+1) (z+2^t*v) (P+d) := by
  obtain ⟨hp,hh,ha,hb⟩ := R
  let p := shortcutOddCount t x
  let u := shortcutStep^[t] x - s.a + 3^p*v
  let w := u/2
  have hu : u = e+2*w := by
    rw [← he]
    exact (Nat.mod_add_div u 2).symm
  let a := s.a+e
  let b := s.b+3^s.q*e
  have hx : shortcutStep^[t] x+3^p*v = a+2*w := by
    change shortcutStep^[t] x + 3^p*v = s.a+e+2*w
    dsimp [u] at hu
    omega
  have hy : shortcutStep^[t] y + 3^shortcutOddCount t y*v = b+2*(3^s.q*w) := by
    rw [hh, ← hp, pow_add, hb]
    change s.b+3^s.q*(shortcutStep^[t] x-s.a)+3^p*3^s.q*v = _
    calc
      _ = s.b+3^s.q*u := by unfold u; ring
      _ = _ := by rw [hu]; unfold b; ring
  obtain ⟨ux,vx⟩ := expose t x v
  obtain ⟨uy,vy⟩ := expose t y v
  change shortcutStep^[t] x + 3^shortcutOddCount t x*v = a+2*w at hx
  rw [hx, Nat.add_mul_mod_self_left] at ux
  rw [hy, Nat.add_mul_mod_self_left, hh, ← hp, Nat.add_assoc] at uy
  rw [hx, half_step] at vx
  rw [hy, half_step, ← Nat.mul_assoc, ← pow_add, Nat.add_comm (b%2)] at vy
  have hP : P+d = p+(s.q+d) := by unfold p; omega
  rw [hP]
  rcases ok with hl|hl
  · refine ⟨_,_,o.lift (2^t*v),?_⟩
    rw [ux,uy,vx,vy]
    exact hl.lift p w
  · refine ⟨_,_,(o.lift (2^t*v)).flip,?_⟩
    rw [ux,uy,vx,vy]
    exact hl.lift p w

theorem both {s r₀ r₁ : Shape} {d₀ d₁ t z P : ℕ} (h : Fit s t z P)
    (h₀ : Goes s 0 r₀ d₀) (h₁ : Goes s 1 r₁ d₁) :
    (Fit r₀ (t+1) z (P+d₀) ∧ Fit r₁ (t+1) (z+2^t) (P+d₁)) ∨
    (Fit r₁ (t+1) z (P+d₁) ∧ Fit r₀ (t+1) (z+2^t) (P+d₀)) := by
  obtain ⟨x,y,o,hxy⟩ := h
  have ho : Odd ((3:ℕ)^shortcutOddCount t x) := (by decide : Odd (3:ℕ)).pow
  rw [Nat.odd_iff] at ho
  by_cases h : (shortcutStep^[t] x-s.a)%2 = 0
  · left
    constructor
    · simpa using advance (v := 0) o hxy (by simpa using h) h₀
    · simpa using advance (v := 1) o hxy (by rw [mul_one, Nat.add_mod, h, ho]) h₁
  · right
    have h : (shortcutStep^[t] x-s.a)%2 = 1 := by omega
    constructor
    · simpa using advance (v := 0) o hxy (by simpa using h) h₁
    · simpa using advance (v := 1) o hxy (by rw [mul_one, Nat.add_mod, h, ho]) h₀

end CollatzConjecture.ATGExcursionState

#print axioms CollatzConjecture.ATGExcursionState.Orient.flip
#print axioms CollatzConjecture.ATGExcursionState.Orient.lift
#print axioms CollatzConjecture.ATGExcursionState.Rel.lift
#print axioms CollatzConjecture.ATGExcursionState.trits_lift
#print axioms CollatzConjecture.ATGExcursionState.ladder_lift
#print axioms CollatzConjecture.ATGExcursionState.price_zero_flip
#print axioms CollatzConjecture.ATGExcursionState.price_rel
#print axioms CollatzConjecture.ATGExcursionState.Fit.price_eq
#print axioms CollatzConjecture.ATGExcursionState.Fit.large_iff
#print axioms CollatzConjecture.ATGExcursionState.Fit.met
#print axioms CollatzConjecture.ATGExcursionState.half_step
#print axioms CollatzConjecture.ATGExcursionState.advance
#print axioms CollatzConjecture.ATGExcursionState.both
