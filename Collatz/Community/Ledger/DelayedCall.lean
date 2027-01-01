import Collatz.Ledger.MixedResiduesMore

/-!
# Moving the 3n, 5n comparison to odd callers of arbitrarily low relative cost

For an arbitrary delay and x ≥ 0 the two arms at caller a go to y and 5y,
where y=9x+7. The price ratios can both be arbitrarily small. A four-link
calculation encodes the trit-0 comparison of PowerSixClasses using such arms.
-/

namespace CollatzConjecture.DelayedCall
open Function
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

def caller (x : ℕ) : ℕ → ℕ
  | 0 => 4*x+3
  | d+1 => 64 * caller x d + 7

def arm (x : ℕ) := 9*x+7

private theorem ev (x y : ℕ) (e : x=2*y) : shortcutStep x = y := by
  rw [shortcutStep, ite_eq_left (show Even x by rw [Nat.even_iff]; omega)]
  omega

private theorem od (x y : ℕ) (a : x%2=1) (e : 3*x+1=2*y) :
    shortcutStep x = y := by
  rw [shortcutStep, ite_eq_right (show ¬Even x by rw [Nat.even_iff]; omega)]
  omega

theorem size (x d : ℕ) :
    caller x d % 4 = 3 ∧ 9 * caller x d + 1 = 4 * 64^d * arm x ∧
    64^d * arm x < 3 * caller x d := by
  induction d with
  | zero => rw [caller,pow_zero]; unfold arm; omega
  | succ d ih => rw [caller,pow_succ,show 4 * (64^d * 64) * arm x = 64 * (4 * 64^d * arm x) by ring,
      show 64^d * 64 * arm x = 64 * (64^d * arm x) by ring]; omega

private theorem strip (x d : ℕ) :
    shortcutStep^[d] (2^d*x) = x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply,pow_succ,ev _ (2^d*x) (by ring)]
    exact ih

theorem both (x d : ℕ) :
    shortcutStep^[6*d+2] (3*caller x d) = arm x ∧
    shortcutStep^[6*d+2] (5*caller x d) = 5*arm x := by
  obtain ⟨h,q,_⟩ := size x d
  have t : 2^(6*d) = 64^d := by rw [pow_mul]; rfl
  rw [← t] at q
  rw [show 4 * 2^(6*d) * arm x = 4 * (2^(6*d)*arm x) by ring] at q
  have a : shortcutStep^[2] (3*caller x d) = 2^(6*d)*arm x := by
    change shortcutStep (shortcutStep (3*caller x d)) = _
    rw [od (3*caller x d) (2*(2^(6*d)*arm x)) (by omega) (by omega)]
    exact ev _ _ rfl
  have b : shortcutStep^[2] (5*caller x d) = 2^(6*d)*(5*arm x) := by
    change shortcutStep (shortcutStep (5*caller x d)) = _
    rw [od (5*caller x d) ((15*caller x d+1)/2) (by omega) (by omega),
        show 2^(6*d)*(5*arm x) = 5*(2^(6*d)*arm x) by ring]
    exact od _ _ (by omega) (by omega)
  rw [iterate_add_apply,iterate_add_apply,a,b,strip,strip]
  exact ⟨rfl,rfl⟩

abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)
variable {P : ℕ → Prop}

private theorem clocks (inv : Inv P) (x k : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k h => rw [iterate_succ_apply', ← inv, ← h]

theorem rescale (inv : Inv P) (x d y e : ℕ) (H : arm x = 2^e*y) :
    (P (3*caller x d) ↔ P (5*caller x d)) ↔ (P y ↔ P (5*y)) := by
  have a := clocks inv (3*caller x d) (6*d+2)
  have b := clocks inv (5*caller x d) (6*d+2)
  rw [(both x d).1,H] at a
  rw [(both x d).2,H,show 5*(2^e*y) = 2^e*(5*y) by ring] at b
  have c := clocks inv (2^e*y) e
  have f := clocks inv (2^e*(5*y)) e
  rw [strip] at c f
  rw [a,b,c,f]

/-- Four comparisons of y to 5y suffice. All four y are units modulo 3. -/
theorem bridge (inv : Inv P) (t : ℕ)
    (e : P (24*t+5) ↔ P (5*(24*t+5)))
    (f : P (120*t+25) ↔ P (5*(120*t+25)))
    (g : P (1920*t+401) ↔ P (5*(1920*t+401)))
    (h : P (81*t+17) ↔ P (5*(81*t+17))) :
    P (2*(3*t)+1) ↔ P (12*(3*t)+7) := by
  have a : P (2*(3*t)+1) ↔ P (9*t+2) := by
    rw [show 2*(3*t)+1 = 6*t+1 by omega, clocks inv _ 1]
    change P (shortcutStep (6*t+1)) ↔ _
    rw [od (6*t+1) (9*t+2) (by omega) (by omega)]
  have b : P (24*t+5) ↔ P (9*t+2) := by
    rw [clocks inv _ 3]
    change P (shortcutStep (shortcutStep (shortcutStep (24*t+5)))) ↔ _
    rw [od (24*t+5) (36*t+8) (by omega) (by omega),
        ev (36*t+8) (18*t+4) (by omega),
        ev (18*t+4) (9*t+2) (by omega)]
  have c : P (5*(120*t+25)) ↔ P (900*t+188) := by
    rw [show 5*(120*t+25) = 600*t+125 by omega, clocks inv _ 1]
    change P (shortcutStep (600*t+125)) ↔ _
    rw [od (600*t+125) (900*t+188) (by omega) (by omega)]
  have i : P (5*(1920*t+401)) ↔ P (900*t+188) := by
    rw [show 5*(1920*t+401) = 9600*t+2005 by omega, clocks inv _ 5]
    change P (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (9600*t+2005)))))) ↔ _
    rw [od (9600*t+2005) (14400*t+3008) (by omega) (by omega),
        ev (14400*t+3008) (7200*t+1504) (by omega),
        ev (7200*t+1504) (3600*t+752) (by omega),
        ev (3600*t+752) (1800*t+376) (by omega),
        ev (1800*t+376) (900*t+188) (by omega)]
  have j : P (1920*t+401) ↔ P (405*t+85) := by
    rw [clocks inv _ 7]
    change P (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (1920*t+401)))))))) ↔ _
    rw [od (1920*t+401) (2880*t+602) (by omega) (by omega),
        ev (2880*t+602) (1440*t+301) (by omega),
        od (1440*t+301) (2160*t+452) (by omega) (by omega),
        ev (2160*t+452) (1080*t+226) (by omega),
        ev (1080*t+226) (540*t+113) (by omega),
        od (540*t+113) (810*t+170) (by omega) (by omega),
        ev (810*t+170) (405*t+85) (by omega)]
  have k : P (12*(3*t)+7) ↔ P (81*t+17) := by
    rw [show 12*(3*t)+7 = 36*t+7 by omega, clocks inv _ 2]
    change P (shortcutStep (shortcutStep (36*t+7))) ↔ _
    rw [od (36*t+7) (54*t+11) (by omega) (by omega),
        od (54*t+11) (81*t+17) (by omega) (by omega)]
  rw [show 5*(24*t+5)=120*t+25 by omega] at e
  rw [show 5*(81*t+17)=405*t+85 by omega] at h
  exact a.trans (b.symm.trans (e.trans (f.trans (c.trans (i.symm.trans
    (g.symm.trans (j.trans (h.symm.trans k.symm))))))))

end CollatzConjecture.DelayedCall

#print axioms CollatzConjecture.DelayedCall.size
#print axioms CollatzConjecture.DelayedCall.both
#print axioms CollatzConjecture.DelayedCall.rescale
#print axioms CollatzConjecture.DelayedCall.bridge
