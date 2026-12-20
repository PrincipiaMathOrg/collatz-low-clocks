import Collatz.Ledger.MixedResiduesMore

/-! # The exact image of the original A15 offset comparison

The fourteen-step cycle at 70/11 transports each of the two quotient
labels. Removing every complete binary block from 472+891n gives the
terminal parameters, and their residue reconstructs the original index.
The terminal comparisons themselves remain obligations.

313 supplied the cycle and original offset. The paired calculation gave
the two-arm return, the coordinating root refined its image, and the
constructive audit checked both directions on the full domains.
-/

namespace CollatzConjecture.TriplingOriginalOffsetImage

private abbrev q (a m : ℕ) := (70+a*m)/11
private abbrev comparison (P : ℕ → Prop) (m : ℕ) :=
  P (q (3^18) m) ↔ P (q (3^28) m)

private theorem q_exact (a m : ℕ) (ha : a%11=5) (hm : m%11=8) :
    11*q a m=70+a*m := by
  apply Nat.mul_div_cancel'
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.mul_mod,ha,hm]

private theorem q_pos (a m : ℕ) : 0<q a m :=
  Nat.div_pos (by omega : 11≤70+a*m) (by decide)

private theorem step_pos (x : ℕ) (hx : 0<x) : 0<shortcutStep x := by
  unfold shortcutStep
  split
  next even => have h := Nat.even_iff.mp even; omega
  next => omega

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ x, 0<x → (P x ↔ P (shortcutStep x)))
    (j x : ℕ) (hx : 0<x) : P x ↔ P (shortcutStep^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (hp x hx).trans (ih _ (step_pos x hx))

/-- The integer equation forces precisely the residue of the ordinary fourteen-step clock. -/
private theorem cycle (a b : ℕ) (origin : 11*a=70+2^14*b) :
    11*(shortcutStep^[14] a)=70+3^8*b := by
  have cleared : b+11*(58+13405*b)=8+11*(9*a) := by
    calc
      b+11*(58+13405*b) = 8+9*(70+2^14*b) := by ring
      _ = 8+9*(11*a) := by rw [origin]
      _ = 8+11*(9*a) := by ring
  have residue : b%11=8 := by simpa using congrArg (fun z : ℕ => z%11) cleared
  let t := b/11
  have hb : b=8+11*t := by simpa only [t,residue] using (Nat.mod_add_div b 11).symm
  have ha : a=11922+2^14*t := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<11)
    rw [origin,hb]
    ring
  rw [ha,shortcutIterate_add_pow,show shortcutStep^[14] 11922=4778 by decide +kernel,
      show shortcutSlope 14 11922=3^8 by decide +kernel,hb]
  ring

private theorem swap_residue (v : ℕ) : (3^8*v)%11=(2^14*v)%11 := by
  rw [Nat.mul_mod (3^8) v,Nat.mul_mod (2^14) v,
      show (3^8:ℕ)%11=(2^14:ℕ)%11 by decide]

private theorem one_block {P : ℕ → Prop} (hp : ∀ x, 0<x → (P x ↔ P (shortcutStep x)))
    (a : ℕ) (ha : a%11=5) (v : ℕ) (hm : (2^14*v)%11=8) :
    P (q a (2^14*v)) ↔ P (q a (3^8*v)) := by
  have input : 11*q a (2^14*v)=70+2^14*(a*v) := by
    rw [q_exact a _ ha hm]
    ring
  have target := q_exact a _ ha ((swap_residue v).trans hm)
  have meet : shortcutStep^[14] (q a (2^14*v))=q a (3^8*v) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<11)
    rw [cycle _ _ input,target]
    ring
  exact (congrArg (fun y => P (q a (2^14*v)) ↔ P y) meet).mp
    (iterate_label hp 14 (q a (2^14*v)) (q_pos a (2^14*v)))

/-- At each block the ternary replacement has the same residue modulo eleven. -/
private theorem transport {P : ℕ → Prop} (hp : ∀ x, 0<x → (P x ↔ P (shortcutStep x)))
    (a : ℕ) (ha : a%11=5) (p v : ℕ) (hm : (2^(14*p)*v)%11=8) :
    P (q a (2^(14*p)*v)) ↔ P (q a (3^(8*p)*v)) := by
  induction p generalizing v with
  | zero => simp
  | succ p ih =>
    let w := 2^(14*p)*v
    have source : 2^(14*(p+1))*v=2^14*w := by
      dsimp [w]
      rw [show 14*(p+1)=14+14*p by omega,pow_add]
      ring
    have mid : 3^8*w=2^(14*p)*(3^8*v) := by dsimp [w]; ring
    have terminal : 3^(8*p)*(3^8*v)=3^(8*(p+1))*v := by
      rw [show 8*(p+1)=8*p+8 by omega,pow_add]
      ring
    have old_residue : (2^14*w)%11=8 := by rwa [← source]
    have next_residue : (2^(14*p)*(3^8*v))%11=8 := by
      rw [← mid,swap_residue]
      exact old_residue
    have first := one_block hp a ha w old_residue
    have rest := ih (3^8*v) next_residue
    rw [mid] at first
    rw [terminal] at rest
    rw [source]
    exact first.trans rest

private theorem factor_blocks (x : ℕ) (hx : 0<x) :
    ∃ p u : ℕ, x=2^(14*p)*u ∧ 0<u ∧ ¬(2^14 ∣ u) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases divides : 2^14 ∣ x
    · obtain ⟨y,hy⟩ := divides
      have yp : 0<y := by
        by_contra! z
        rw [show y=0 by omega,Nat.mul_zero] at hy
        omega
      have smaller : y<x := by rw [hy]; norm_num1; omega
      obtain ⟨p,u,rest,up,last⟩ := ih y smaller yp
      refine ⟨p+1,u,?_,up,last⟩
      calc
        x = 2^14*y := hy
        _ = 2^14*(2^(14*p)*u) := by rw [rest]
        _ = 2^(14*(p+1))*u := by rw [show 14*(p+1)=14+14*p by omega,pow_add]; ring
    · exact ⟨0,x,by simp,hx,divides⟩

private theorem corresponding {P : ℕ → Prop} (hp : ∀ x, 0<x → (P x ↔ P (shortcutStep x)))
    (p u n : ℕ) (shape : 2^(14*p)*u=472+891*n) :
    comparison P (1416+2673*n) ↔ comparison P (3^(1+8*p)*u) := by
  have origin : 2^(14*p)*(3*u)=1416+2673*n := by
    calc
      2^(14*p)*(3*u) = 3*(2^(14*p)*u) := by ring
      _ = 1416+2673*n := by rw [shape]; ring
  have residue : (2^(14*p)*(3*u))%11=8 := by
    rw [origin,show 1416+2673*n=8+11*(128+243*n) by ring]
    simp
  have final_param : 3^(8*p)*(3*u)=3^(1+8*p)*u := by rw [pow_add,pow_one]; ring
  have lower := transport hp (3^18) (by decide) p (3*u) residue
  have upper := transport hp (3^28) (by decide) p (3*u) residue
  rw [origin,final_param] at lower upper
  exact ⟨fun h => lower.symm.trans (h.trans upper),fun h => lower.trans (h.trans upper.symm)⟩

/-- Compare the two actual quotient labels on exactly the image of the original progression. -/
theorem original_offset_iff_normalized_image
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n))) :
    (∀ n : ℕ,
      P ((70 + 3^18 * (1416 + 2673*n)) / 11) ↔
      P ((70 + 3^28 * (1416 + 2673*n)) / 11)) ↔
    (∀ p u : ℕ,
      0 < u →
      ¬ (2^14 ∣ u) →
      (2^(14*p) * u) % 891 = 472 →
      (P ((70 + 3^18 * (3^(1 + 8*p) * u)) / 11) ↔
       P ((70 + 3^28 * (3^(1 + 8*p) * u)) / 11))) := by
  constructor
  · intro old p u _ _ residue
    let x := 2^(14*p)*u
    have shape : x=472+891*(x/891) := by
      simpa only [x,residue] using (Nat.mod_add_div x 891).symm
    exact (corresponding hp p u (x/891) shape).mp (old (x/891))
  · intro image n
    obtain ⟨p,u,shape,up,last⟩ := factor_blocks (472+891*n) (by omega)
    have residue : (2^(14*p)*u)%891=472 := by rw [← shape]; simp
    exact (corresponding hp p u n shape.symm).mpr (image p u up last residue)

#print axioms original_offset_iff_normalized_image

end CollatzConjecture.TriplingOriginalOffsetImage
