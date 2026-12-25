import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.PowerCompare

/-!
# Novgorodtsev's return gap: equal stripped cofactors on one high orbit are far apart

**Author of the mathematics and of the Lean proofs: Aleksei Novgorodtsev**
(ORCID 0009-0009-2407-7049), research note *A return bound from the S46 buyer budget*,
18 December 2026, standalone supplement `S46_BuyerFloor` (Lean 4.35.0, Std only, MIT License,
prepared by the author with OpenAI ChatGPT). The note is also cited as [6] in
A. Novgorodtsev, *Finite observations and live return chains in Collatz dynamics*, §10,
doi:10.5281/zenodo.25517250. Ported to the campaign ledger (Lean/Mathlib v4.36.0) with the proofs
kept as the author wrote them. Changes for the port: the namespace; the two large power
comparisons `leftBound`/`rightBound` are certified with `PowerCompare` instead of full-integer
`decide +kernel` (the build server caps kernel numerals), and `upper`/`scale` take the Farey
constants as parameters; the last section (the bridge to the core `shortcutStep`) is new.

## Statement

Let `T` be the shortcut map (`n/2` on even `n`, `(3n+1)/2` on odd `n`). If an even `x` and
`y = T^t x` with `t > 0` satisfy `x + 1 = 3^s c` and `y + 1 = 3^b c` with the **same** `c > 0`, and
every state `T^j x`, `j ≤ t`, is at least `2^40`, then `t ≥ 17 087 915`.

## Mechanism

* `bounds`/`combined`: on a segment staying `≥ m`, the shifted defect on even inputs and the
  unshifted defect on odd inputs combine to
  `(5m+3) · 2^t (y+1) ≤ (5m+3) · 3^e (x+1) + (t+3) · 2^t (y+1)`, `e` the odd count.
* `return_gap`: with equal cofactors this becomes `3^p < 2^t` and
  `(5m+3) 2^t ≤ (5m+3) 3^p + (t+3) 2^t`, `p = e + s - b`. No cycle assumption.
* `numerical`: the Farey pair `(301994, 190537)`, `(16785921, 10590737)` of `log₂ 3`
  (the pair of `FareyPairTable.pair40`) rules out every `t < 301994 + 16785921 = 17 087 915` at
  `m = 2^40`. The constant `5m+3` (rather than `3m`) is what carries the bound past `t = 301 994`,
  the limit of the cruder per-step estimate in note n-d6f1826c61.

The cycle-length bound at floor `2^40` is the special case `y = x`; this file applies to any
return of the stripped cofactor, so on a rejected orbit above the floor an even price equal to the
global minimum `Z` cannot recur within `17 087 914` steps (S46 Gap B: a second price `≤ Z` in that
window would suffice). Forcing such a second observation remains open.
-/

namespace CollatzConjecture.NovgorodtsevReturnGap

/-! ## Clock (from the author's `Clock.lean`) -/

def T (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def R (f : Nat → Nat) : Nat → Nat → Nat
 | 0, x => x
 | k+1, x => f (R f k x)
def odds : Nat → Nat → Nat
 | 0, _ => 0
 | k+1, x => odds k x + R T k x % 2

/-! ## Return (from the author's `Return.lean`) -/

section Return
set_option maxHeartbeats 1500000

-- Add a local error A when a scaled endpoint V grows to V+A.
private theorem bump (K V U i A : Nat)
    (h : K*V ≤ K*U+i*V) (ha : K*A ≤ V+A) :
    K*(V+A) ≤ K*U+(i+1)*(V+A) := by
  have hh := Nat.zero_le (i*A)
  grind

private theorem scale3 (K V U i : Nat) (h : K*V ≤ K*U+i*V) :
    K*(3*V) ≤ K*(3*U)+i*(3*V) := by
  have hh := Nat.mul_le_mul_left 3 h
  grind

def High (m x t : Nat) := ∀ j, j ≤ t → m ≤ R T j x

-- Two product defects on exactly the same orbit, with the same input word.
theorem bounds (m x t : Nat) (h : High m x t) :
    let y := R T t x
    let e := odds t x
    y+1 ≤ 3^e*(x+1) ∧
    3^e*(x+1) ≤ 2^t*(y+1) ∧
    (x%2=0 → 0<t → 3^e*(x+1) < 2^t*(y+1)) ∧
    (2*m+2)*(2^t*(y+1)) ≤ (2*m+2)*(3^e*(x+1))+(t-e)*(2^t*(y+1)) ∧
    (3*m+1)*(2^t*y) ≤ (3*m+1)*(3^e*x)+e*(2^t*y) ∧ e ≤ t := by
  induction t with
  | zero => simp [odds,R]
  | succ t ih =>
    have h' : High m x t := fun j hj => h j (by omega)
    have h0 := h t (by omega)
    have h1 := h (t+1) (by omega)
    obtain ⟨hl,hu,hs,hb,ho,he⟩ := ih h'
    dsimp only at *
    rw [R] at h1
    rw [R,odds,Nat.pow_succ]
    have hz : t=0 → R T t x=x := by intro ht; subst t; rfl
    generalize hy : R T t x = y at *
    generalize hj : odds t x = j at *
    have pos : 0 < 2^t := Nat.pow_pos (by decide)
    by_cases ev : y%2=0
    · have eq : 2*T y = y := by unfold T; rw [ite_eq_left ev]; omega
      rw [ev, Nat.add_zero j,show 2^t*2*(T y+1)=2^t*(y+1)+2^t by grind,
          show 2^t*2*T y=2^t*y by rw [Nat.mul_assoc,eq]]
      have ha := Nat.mul_le_mul_left (2^t) (show 2*m+2 ≤ y+2 by omega)
      refine ⟨by omega,by omega,by intros; omega,?_,ho,by omega⟩
      rw [show t+1-j=t-j+1 by omega]
      apply bump _ _ _ _ _ hb
      grind
    · have eq : 2*T y = 3*y+1 := by unfold T; rw [ite_eq_right ev]; omega
      rw [show y%2=1 by omega, Nat.pow_succ, Nat.add_sub_add_right,
          show 2^t*2*(T y+1)=3*(2^t*(y+1)) by grind,
          show 2^t*2*T y=3*(2^t*y)+2^t by grind,
          show 3^j*3*(x+1)=3*(3^j*(x+1)) by grind,
          show 3^j*3*x=3*(3^j*x) by grind]
      refine ⟨by omega,by omega,?_,scale3 _ _ _ _ hb,?_,by omega⟩
      · intro xx _
        have hh := hs xx (by have := hz; grind)
        omega
      · apply bump _ _ _ _ _ (scale3 _ _ _ _ ho)
        have ha := Nat.mul_le_mul_left (2^t) (show 3*m+1 ≤ 3*y+1 by omega)
        grind

theorem combined (m x t : Nat) (h : High m x t) :
    (5*m+3)*(2^t*(R T t x+1)) ≤
    (5*m+3)*(3^(odds t x)*(x+1))+(t+3)*(2^t*(R T t x+1)) := by
  obtain ⟨_,_,_,hb,ho,he⟩ := bounds m x t h
  have hm := h t (Nat.le_refl t)
  generalize R T t x = y at *
  generalize odds t x = j at *
  have ha := Nat.mul_le_mul_left (2^t) (show 3*m+1 ≤ 3*(y+1) by omega)
  have hc := Nat.mul_le_mul_right (2^t*(y+1)) (show (t-j)+j≤t by omega)
  have hd := Nat.mul_le_mul_left (3*m+1) (Nat.mul_le_mul_left (3^j) (show x≤x+1 by omega))
  have hf := Nat.mul_le_mul_left j (Nat.mul_le_mul_left (2^t) (show y≤y+1 by omega))
  grind

theorem return_gap (m x t s b c : Nat) (h : High m x t) (hx : x%2=0)
    (ht : 0<t) (hc : 0<c) (start : x+1=3^s*c) (stop : R T t x+1=3^b*c) :
    ∃ p : Nat, p+b=odds t x+s ∧ 3^p < 2^t ∧
       (5*m+3)*2^t ≤ (5*m+3)*3^p+(t+3)*2^t := by
  obtain ⟨hl,_,hs,_⟩ := bounds m x t h
  have hb : b ≤ odds t x+s := by
    rw [start,stop,←Nat.mul_assoc,←Nat.pow_add] at hl
    exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_mul_le_mul_right hl hc)
  let p := odds t x+s-b
  have hp : p+b=odds t x+s := by unfold p; omega
  have eq : 3^(odds t x)*(x+1)=3^p*(R T t x+1) := by
    rw [start,stop,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,hp]
  refine ⟨p,hp,?_,?_⟩
  · have hh := hs hx ht
    rw [eq] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  · have hh := combined m x t h
    rw [eq,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.add_mul] at hh
    exact Nat.le_of_mul_le_mul_right hh (by omega)

end Return

/-! ## Buyer floor (from the author's `BuyerFloor.lean`) -/

section BuyerFloor
set_option exponentiation.threshold 18000000
set_option maxHeartbeats 2400000

/- Port note: the author certifies the two power comparisons below with `decide +kernel` on the
full integers (and a Bernoulli step for the left one). The build server caps kernel numerals, so
the port certifies the same two inequalities with the ledger's verified floating-point powers
(`PowerCompare`, as for `FareyPairTable.pair40`). The statements are unchanged. -/

private theorem leftBound : 2^16785921 ≤ 3^10590737 :=
  (PowerCompare.pow_lt_pow_of_check (f := 25) (by decide +kernel)).le

private theorem rightBound : (15502073+1)*3^190537 ≤ 15502073*2^301994 := by
  have h := PowerCompare.le_highPow 3 20 190537 (by norm_num)
  have hs : (PowerCompare.highPow 3 20 190537).2 ≤ 301994 := by decide +kernel
  have hm : (15502073+1)*(PowerCompare.highPow 3 20 190537).1 ≤
      15502073*2^(301994-(PowerCompare.highPow 3 20 190537).2) := by decide +kernel
  generalize PowerCompare.highPow 3 20 190537 = P at h hs hm
  calc (15502073+1)*3^190537 ≤ (15502073+1)*(P.1*2^P.2) := Nat.mul_le_mul_left _ h
    _ = (15502073+1)*P.1*2^P.2 := by rw [Nat.mul_assoc]
    _ ≤ 15502073*2^(301994-P.2)*2^P.2 := Nat.mul_le_mul_right _ hm
    _ = 15502073*2^301994 := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hs]

private theorem linear (a k x y : Nat) (h : (k+1)*x ≤ k*y) :
    (k+a)*x^a ≤ k*y^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases hk : k=0
    · subst k
      simp at h
      simp [h]
    have h1 := Nat.mul_le_mul_right (x^a) h
    have h2 := Nat.mul_le_mul_left (k+a) h1
    have h3 := Nat.mul_le_mul_right (k*y) ih
    rw [Nat.pow_succ,Nat.pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hk)
    have h4 : 0 ≤ a*x*x^a := Nat.zero_le _
    grind

-- Port note: `upper` and `scale` are the author's proofs with the Farey constants abstracted,
-- so that the kernel never unfolds the large literal powers.
private theorem upper (U V t p : Nat) (hUV : 2^U ≤ 3^V) (hU : U ≠ 0) (h : 3^p < 2^t) :
    U*p < V*t := by
  have ha := Nat.pow_le_pow_left hUV t
  have hb : (3^p)^U < (2^t)^U := Nat.pow_lt_pow_left h hU
  rw [←Nat.pow_mul,←Nat.pow_mul] at ha
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm p,Nat.mul_comm t] at hb
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp (Nat.lt_of_lt_of_le hb ha)

private theorem scale (K u v U V t p a b : Nat) (hUV : 2^U ≤ 3^V)
    (hR : (K+1)*3^v ≤ K*2^u)
    (ht : t+U*b=u*a) (hp : p+V*b=v*a) :
    (K+a)*3^p ≤ K*2^t := by
  have h1 := Nat.pow_le_pow_left hUV b
  rw [←Nat.pow_mul,←Nat.pow_mul] at h1
  have h2 := Nat.mul_le_mul_left (3^p) h1
  rw [←Nat.pow_add,hp] at h2
  have h3 := linear a _ _ _ hR
  rw [←Nat.pow_mul,←Nat.pow_mul,←ht,Nat.pow_add] at h3
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^(U*b) from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h2) h3

private theorem finish (t a P Q : Nat)
    (ht : t<17087915) (ha : 1≤a) (ht' : t≤301994*a) (hq : 0<Q)
    (sc : (15502073+a)*P ≤ 15502073*Q)
    (test : (5*2^40+3)*Q ≤ (5*2^40+3)*P+(t+3)*Q) : False := by
  have hm : (t+3)*(15502073+a)<(5*2^40+3)*a := by
    have := Nat.mul_le_mul_right a (show t ≤ 17087914 by omega)
    rw [Nat.add_mul,Nat.mul_add t, Nat.mul_add 3]
    omega
  have h1 := Nat.mul_lt_mul_of_pos_right hm hq
  have h2 := Nat.mul_le_mul_left (15502073+a) test
  have h3 := Nat.mul_le_mul_left (5*2^40+3) sc
  grind

/-- The Farey step: `3^p < 2^t` together with the combined product test at `m = 2^40`
forces `t ≥ 17 087 915`. -/
theorem numerical (t p : Nat) (hp : 3^p < 2^t)
    (test : (5*2^40+3)*2^t ≤ (5*2^40+3)*3^p+(t+3)*2^t) : 17087915 ≤ t := by
  by_cases ht : 17087915 ≤ t
  · exact ht
  exfalso
  have h := upper 16785921 10590737 t p leftBound (by decide) hp
  let a := 10590737*t-16785921*p
  let b := 190537*t-301994*p
  have ha : 1 ≤ a := by unfold a; omega
  have hb : 301994*p ≤ 190537*t := by
    by_cases g : 190537*t < 301994*p
    · have h1 := Nat.mul_le_mul_left 301994 (show 16785921*p+1 ≤ 10590737*t by omega)
      have h2 := Nat.mul_le_mul_left 16785921 (show 190537*t+1 ≤ 301994*p by omega)
      omega
    · omega
  have h1 : t+16785921*b=301994*a := by unfold a b; omega
  have h2 : p+10590737*b=190537*a := by unfold a b; omega
  exact finish t a _ _ (by omega) ha (by omega) (Nat.pow_pos (by decide)) (scale 15502073 301994 190537 16785921 10590737 t p a b leftBound rightBound h1 h2) test

/-- **Novgorodtsev's separation (author's form).** Two even times on one orbit segment staying
`≥ 2^40` with the same stripped cofactor `c` are at least `17 087 915` shortcut steps apart. -/
theorem separation (x t s b c : Nat) (h : High (2^40) x t) (hx : x%2=0)
    (ht : 0<t) (hc : 0<c) (start : x+1=3^s*c) (stop : R T t x+1=3^b*c) :
    17087915 ≤ t := by
  obtain ⟨p,_,hp,htest⟩ := return_gap _ _ _ _ _ _ h hx ht hc start stop
  exact numerical t p hp htest

end BuyerFloor

/-! ## Bridge to the core shortcut map (added for the port) -/

theorem T_eq_shortcutStep : T = shortcutStep := eq_shortcutStep_of_mod_two fun _ => rfl

theorem R_T_eq_iterate (k x : ℕ) : R T k x = shortcutStep^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [R, ih, Function.iterate_succ_apply', T_eq_shortcutStep]

/-- **Novgorodtsev's return gap, core form.** For every floor `m`: if the shortcut orbit of an even
`x` stays `≥ m` through time `t > 0` and `x + 1`, `T^t x + 1` have the same cofactor `c` after
removing powers of three, then some `p` has `3^p < 2^t` and
`(5m+3) 2^t ≤ (5m+3) 3^p + (t+3) 2^t`. -/
theorem return_gap_shortcut (m x t s b c : ℕ) (high : ∀ j ≤ t, m ≤ shortcutStep^[j] x)
    (hx : x % 2 = 0) (ht : 0 < t) (hc : 0 < c) (start : x + 1 = 3 ^ s * c)
    (stop : shortcutStep^[t] x + 1 = 3 ^ b * c) :
    ∃ p : ℕ, 3 ^ p < 2 ^ t ∧ (5 * m + 3) * 2 ^ t ≤ (5 * m + 3) * 3 ^ p + (t + 3) * 2 ^ t := by
  have h : High m x t := fun j hj => by rw [R_T_eq_iterate]; exact high j hj
  rw [← R_T_eq_iterate] at stop
  obtain ⟨p, _, hp, htest⟩ := return_gap m x t s b c h hx ht hc start stop
  exact ⟨p, hp, htest⟩

/-- **Novgorodtsev's separation, core form.** On a shortcut orbit segment whose states are all at
least `2^40`, two even times whose values `v` have the same cofactor of `v + 1` after removing the
powers of three are at least `17 087 915` steps apart. -/
theorem separation_shortcut (x t s b c : ℕ) (high : ∀ j ≤ t, 2 ^ 40 ≤ shortcutStep^[j] x)
    (hx : x % 2 = 0) (ht : 0 < t) (hc : 0 < c) (start : x + 1 = 3 ^ s * c)
    (stop : shortcutStep^[t] x + 1 = 3 ^ b * c) : 17087915 ≤ t := by
  obtain ⟨p, hp, htest⟩ := return_gap_shortcut _ x t s b c high hx ht hc start stop
  exact numerical t p hp htest

end CollatzConjecture.NovgorodtsevReturnGap

#print axioms CollatzConjecture.NovgorodtsevReturnGap.return_gap
#print axioms CollatzConjecture.NovgorodtsevReturnGap.separation
#print axioms CollatzConjecture.NovgorodtsevReturnGap.return_gap_shortcut
#print axioms CollatzConjecture.NovgorodtsevReturnGap.separation_shortcut
