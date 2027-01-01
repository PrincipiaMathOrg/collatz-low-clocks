import Collatz.Community.Ledger.PureDirectQuarterPackets

namespace CollatzConjecture.DirectCountSensitiveCarry
open Function PureDirectArbitraryShrink

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

private theorem pow_le {a b : ℕ} (h : a  ≤  b) (q : ℕ) : a^q  ≤  b^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ]; exact Nat.mul_le_mul ih h

private theorem exp_le (a m n : ℕ) (ha : 0<a) (h : m ≤ n) : a^m ≤ a^n := by
  rw [show n=m+(n-m) by omega,pow_add]
  have hp : 1 ≤ a^(n-m) := by
    have hh : 0<a^(n-m) := by positivity
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (a^m) hp

/-- Exact count-sensitive affine carry upper bound. Unlike 3^H, the
carry coefficient here uses the actual count of even inputs. -/
theorem carry (H C : ℕ) :
    (2:ℕ)^H*(shortcutStep^[H] C+1)  ≤ 
      3^shortcutOddCount H C*(C+2^(H-shortcutOddCount H C)) := by
  induction H generalizing C with
  | zero => simp [shortcutOddCount]
  | succ H ih =>
    let x := shortcutStep C
    let o := shortcutOddCount H x
    let e := H-o
    have ho : o  ≤  H := shortcutOddCount_le H x
    have hp : 1  ≤  (2:ℕ)^e := by
      have h : 0 < (2:ℕ)^e := by positivity
      omega
    have hc := ih x
    change 2^H*(shortcutStep^[H] x+1)  ≤  3^o*(x+2^e) at hc
    rw [shortcutOddCount_succ_mod,iterate_succ_apply]
    change (2:ℕ)^(H+1)*(shortcutStep^[H] x+1)  ≤ 
      3^(o+C%2)*(C+2^(H+1-(o+C%2)))
    by_cases he : C%2=0
    · have hx : 2*x=C := two_mul_shortcutStep_of_mod_two_eq_zero he
      simp only [he,Nat.add_zero]
      rw [show H+1-o=e+1 by dsimp [e];omega,pow_succ (2:ℕ) H,pow_succ (2:ℕ) e]
      calc
        _ = 2*(2^H*(shortcutStep^[H] x+1)) := by ring
        _  ≤  2*(3^o*(x+2^e)) := Nat.mul_le_mul_left _ hc
        _ = _ := by rw [←hx];ring
    · have he' : C%2=1 := by omega
      have hx : 2*x=3*C+1 := two_mul_shortcutStep_of_mod_two_eq_one he'
      rw [he',show H+1-(o+1)=e by dsimp [e];omega,pow_succ (2:ℕ) H,pow_succ (3:ℕ) o]
      have hinner : 2*(x+2^e)  ≤  3*(C+2^e) := by omega
      calc
        _ = 2*(2^H*(shortcutStep^[H] x+1)) := by ring
        _  ≤  2*(3^o*(x+2^e)) := Nat.mul_le_mul_left _ hc
        _ = 3^o*(2*(x+2^e)) := by ring
        _  ≤  3^o*(3*(C+2^e)) := Nat.mul_le_mul_left _ hinner
        _ = _ := by ring

/-- A strict inverse shrink is equivalent to its parity inequality
through the count-sensitive power headroom, for every d>0. -/
theorem shrink_iff {H d C B : ℕ} (hit : shortcutStep^[H] C=B) (hd : 0<d)
    (room : (2:ℕ)^(89*(H+d))<B^65) :
    2^d*C<B ↔ 2^(H+d)<3^shortcutOddCount H C := by
  have hb : 0<B := by
    by_contra! h
    have hz : B=0 := by omega
    simp [hz] at room
  refine ⟨?_,DirectPreimageShrinkSlope.sufficient hit hb⟩
  intro shrink
  let o := shortcutOddCount H C
  let e := H-o
  let s := (3:ℕ)^o
  let A := (2:ℕ)^H
  let D := (2:ℕ)^d
  let R := s*2^e
  have hoe : o+e=H := by dsimp [e,o];have := shortcutOddCount_le H C;omega
  have spos : 0<s := by dsimp [s];positivity
  have hc := carry H C
  rw [hit] at hc
  change A*(B+1)  ≤  s*(C+2^e) at hc
  have hc' : A*(B+1)  ≤  s*C+R := by simpa only [R,Nat.mul_add,Nat.mul_one] using hc
  by_contra! hs
  have hsle : s  ≤  A*D := by simpa only [s,A,D,o,pow_add] using hs
  have hne : s≠A*D := by
    have ho : Odd s := by dsimp [s];exact (by decide : Odd (3:ℕ)).pow
    obtain ⟨j,hj⟩ : ∃ j,d=j+1 := ⟨d-1,by omega⟩
    have he : Even (A*D) := by
      refine ⟨A*2^j,?_⟩
      dsimp only [D]
      rw [hj,pow_succ]
      ring
    intro heq
    exact (Nat.not_even_iff.mpr (Nat.odd_iff.mp ho)) (heq.symm ▸ he)
  have hgap : s+1  ≤  A*D := by omega
  have hmul := Nat.mul_le_mul_left D hc'
  have h1 : (A*D)*B+A*D  ≤  s*(D*C)+D*R := by
    calc
      _ = D*(A*(B+1)) := by ring
      _  ≤  D*(s*C+R) := hmul
      _ = _ := by ring
  have h2 := Nat.mul_le_mul_right B hgap
  rw [Nat.add_mul,one_mul] at h2
  change D*C<B at shrink
  have h3 := Nat.mul_lt_mul_of_pos_left shrink spos
  have hL : s*B+B ≤ s*(D*C)+D*R := h2.trans ((Nat.le_add_right _ _).trans h1)
  have hBR : B<D*R := by omega
  have hS : s^65=(3^41)^o*s^24 := by
    dsimp only [s]
    rw [←pow_mul (3:ℕ) o 65,←pow_mul (3:ℕ) 41 o,←pow_mul (3:ℕ) o 24,←pow_add]
    congr 1
    omega
  have hR : R^65  ≤  (2:ℕ)^(65*H)*s^24 := calc
    _ = s^65*(2^e)^65 := by unfold R;rw [mul_pow]
    _  ≤  ((2:ℕ)^65)^o*s^24*(2^e)^65 := by
      rw [hS]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (pow_le (by decide : (3:ℕ)^41 ≤ 2^65) o))
    _ = _ := by
      rw [←pow_mul (2:ℕ) 65 o,←pow_mul (2:ℕ) e 65,
        show 2^(65*o)*s^24*2^(e*65)=2^(65*o)*2^(e*65)*s^24 by ring,
        ←pow_add,show 65*o+e*65=65*H by omega]
  have hs' : s  ≤  (2:ℕ)^(H+d) := by simpa only [A,D,pow_add] using hsle
  have hbound : (D*R)^65  ≤  (2:ℕ)^(89*(H+d)) := by
    rw [mul_pow]
    calc
      _  ≤  D^65*(2^(65*H)*s^24) := Nat.mul_le_mul_left _ hR
      _  ≤  D^65*(2^(65*H)*(2^(H+d))^24) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le hs' 24))
      _ = _ := by
        dsimp only [D]
        rw [←pow_mul (2:ℕ) d 65,←pow_mul (2:ℕ) (H+d) 24,←pow_add,←pow_add]
        congr 1
        omega
  exact (not_lt_of_ge ((pow_le hBR.le 65).trans hbound)) room

/-- Pure grades have a stronger general d>0 headroom: no enumeration
of odd counts or of grades is required. -/
theorem pure_room (t H d : ℕ) (h : 89*(H+d) ≤ 65*(812+66*t)-1) :
    (2:ℕ)^(89*(H+d))<(parent t)^65 := by
  let a := 812+66*t
  let X := (2:ℕ)^a
  let B := parent t
  have hX : 3072 ≤ X := by
    have hp := exp_le 2 12 a (by decide) (by dsimp [a];omega)
    exact (by decide : 3072 ≤ (2:ℕ)^12).trans hp
  have hB : B+12=X := by dsimp only [B,parent,X,a] at *;omega
  have hm : 255*X ≤ 256*B := by omega
  have hp := pow_le hm 65
  rw [mul_pow,mul_pow] at hp
  have hstrict : (2:ℕ)^519*X^65 < 255^65*X^65 :=
    Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by dsimp [X];positivity)
  have hcancel : (2:ℕ)^519*X^65 < 2^519*(2*B^65) := calc
    _ < _ := hstrict
    _  ≤  256^65*B^65 := hp
    _ = _ := by
      rw [show (256:ℕ)^65=(2:ℕ)^520 by decide +kernel,
        show (2:ℕ)^520=2^519*2 by rw [show 520=519+1 by decide,pow_succ]]
      ring
  have hdouble : X^65<2*B^65 := by
    by_contra! hn
    exact (not_lt_of_ge (Nat.mul_le_mul_left ((2:ℕ)^519) hn)) hcancel
  have hpow : X^65=2*(2:ℕ)^(65*a-1) := by
    dsimp only [X]
    rw [←pow_mul,show a*65=65*a-1+1 by dsimp [a];omega,pow_succ]
    ring
  rw [hpow] at hdouble
  have hstrong : (2:ℕ)^(65*a-1)<B^65 := by omega
  exact (exp_le 2 _ _ (by decide) h).trans_lt hstrong

theorem pure_parity_iff {t H d C : ℕ} (hd : 0<d)
    (h : 89*(H+d) ≤ 65*(812+66*t)-1)
    (hit : shortcutStep^[H] C=parent t) :
    2^d*C<parent t ↔ 2^(H+d)<3^shortcutOddCount H C :=
  shrink_iff hit hd (pure_room t H d h)

#print axioms carry
#print axioms shrink_iff
#print axioms pure_room
#print axioms pure_parity_iff
end CollatzConjecture.DirectCountSensitiveCarry
