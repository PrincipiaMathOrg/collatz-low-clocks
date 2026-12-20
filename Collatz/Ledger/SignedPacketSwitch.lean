import Collatz.Ledger.SignedControlDescent
import Collatz.Ledger.BoundedOrbitDensity

/-!
# Passing between signed affine comparisons

Input boundaries obey p v' = u v + b. The output is a genuine shortcut
trajectory. Each edge supplies a residue and two affine identities,
independent of the actual input and visitor. The output clock is free.
-/

namespace CollatzConjecture.SignedPacketSwitch

open Function

/-- The two offsets allow either sign in a natural-number equality. -/
structure Chart where
  a : ℕ
  q : ℕ
  d : ℕ
  c : ℕ
  deriving DecidableEq

def Chart.atValue (f : Chart) (v y : ℕ) : Prop :=
  f.q*y + f.d = f.a*v + f.c

/-- A single transfer across an affine input relation. -/
structure Edge where
  src : Chart
  dst : Chart
  p : ℕ
  u : ℕ
  b : ℕ
  h : ℕ
  r : ℕ

def Edge.input (e : Edge) (v w : ℕ) : Prop := e.p*w = e.u*v + e.b

def Edge.valid (e : Edge) : Prop :=
  let f := e.src
  let g := e.dst
  let m := 2^e.h
  let s := shortcutSlope e.h e.r
  let z := shortcutStep^[e.h] e.r
  0 < e.p ∧ 0 < f.q ∧ Nat.Coprime 2 g.q ∧ e.r < m ∧
  e.p*g.q*s*f.a = f.q*m*g.a*e.u ∧
  e.p*(g.q*f.q*m*z + g.q*s*f.c + f.q*m*g.d) =
    e.p*(g.q*f.q*s*e.r + g.q*s*f.d + f.q*m*g.c) + f.q*m*g.a*e.b

instance (e : Edge) : Decidable e.valid := by unfold Edge.valid; infer_instance

private theorem recover {h r q a d y : ℕ} (hq : Nat.Coprime 2 q) (hr : r < 2^h)
    (he : 2^h * a + q * shortcutSlope h r * r =
      2^h * (q * shortcutStep^[h] r + d) + q * shortcutSlope h r * y) :
    q * shortcutStep^[h] y + d = a := by
  have hm : Nat.ModEq (2^h) (q * shortcutSlope h r * r) (q * shortcutSlope h r * y) := by
    have hh := congrArg (fun z => z % (2^h)) he
    simpa [Nat.add_mod, Nat.ModEq] using hh
  have hc : Nat.Coprime (2^h) (q * shortcutSlope h r) := by
    rw [shortcutSlope_eq_three_pow]
    exact (hq.mul_right ((by decide : Nat.Coprime 2 3).pow_right _)).pow_left _
  have hy : y % 2^h = r % 2^h := (hm.cancel_left_of_coprime hc).symm
  rw [Nat.mod_eq_of_lt hr] at hy
  obtain ⟨t,rfl⟩ : ∃ t, y = r + 2^h*t :=
    ⟨y / 2^h, by rw [← hy]; exact (Nat.mod_add_div y _).symm⟩
  rw [shortcutIterate_add_pow]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^h)
  zify at he ⊢
  linear_combination -he

/-- Neither the visitor residue nor integrality at the next chart
is assumed. They follow from the affine identities. -/
theorem Edge.advance {e : Edge} {v w y : ℕ} (ev : e.valid)
    (hv : e.input v w) (hy : e.src.atValue v y) :
    e.dst.atValue w (shortcutStep^[e.h] y) := by
  obtain ⟨hp,hq,hg,hr,hs,ho⟩ := ev
  apply recover hg hr
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hq)
  unfold input at hv
  unfold Chart.atValue at hy
  zify at hs ho hv hy ⊢
  linear_combination
    (e.src.q : ℤ) * 2^e.h * e.dst.a * hv -
    (e.p : ℤ) * e.dst.q * (shortcutSlope e.h e.r : ℤ) * hy -
    (v : ℤ) * hs - ho

/-- It suffices to have arbitrarily high marked values. This allows
infinitely many charts and unbounded gaps between the marks. -/
theorem unbounded_of_path {x i : ℕ} {e : ℕ → Edge} {v : ℕ → ℕ}
    (h0 : (e 0).src.atValue (v 0) (shortcutStep^[i] x))
    (hpath : ∀ j, (e j).valid ∧ (e j).input (v j) (v (j+1)) ∧
      (e j).dst = (e (j+1)).src)
    (hmark : ∀ M : ℕ, ∃ j, (e j).src.q * M + (e j).src.d <
      (e j).src.a * v j + (e j).src.c) :
    HasUnboundedOrbit x := by
  have walk (j : ℕ) : ∃ k, (e j).src.atValue (v j) (shortcutStep^[k] x) := by
    induction j with
    | zero => exact ⟨i,h0⟩
    | succ j ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨hc,hi,he⟩ := hpath j
      refine ⟨(e j).h + k, ?_⟩
      rw [iterate_add_apply, ← he]
      exact Edge.advance hc hi hk
  intro M
  obtain ⟨j,hj⟩ := hmark M
  obtain ⟨k,hk⟩ := walk j
  obtain ⟨l,hl⟩ := exists_collatzIterate_eq_shortcutIterate k x
  refine ⟨l, ?_⟩
  rw [hl]
  unfold Chart.atValue at hk
  rw [← hk] at hj
  by_contra! hn
  exact (not_le.mpr hj) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _)


/-- Packet digits 0 and 1 stand for shortcut words 110 and 101.
At their boundaries x = 2 v - 5 and 8 v' = 9 v + b. -/
def offset : List ℕ → ℕ
  | [] => 0
  | b :: s => 9^s.length*b + 8*offset s

structure Row where
  src : Chart
  word : List ℕ
  dst : Chart
  r : ℕ
  deriving DecidableEq

def Row.edge (l : Row) : Edge :=
  ⟨l.src, l.dst, 8^l.word.length, 9^l.word.length,
    offset l.word, 3*l.word.length, l.r⟩

def O : Chart := ⟨17, 9, 9, 0⟩
def P : Chart := ⟨17, 3, 21, 0⟩
def Q : Chart := ⟨17, 3, 13, 0⟩
def J : Chart := ⟨17, 9, 28, 0⟩
def A : Chart := ⟨17, 9, 1, 0⟩
def B : Chart := ⟨17, 1, 0, 7⟩
def C : Chart := ⟨51, 1, 10, 0⟩
def R : Chart := ⟨17, 1, 1, 0⟩
def Z : Chart := ⟨153, 1, 1, 0⟩
def G : Chart := ⟨1377, 1, 1, 0⟩

def menu : List Row := [
  ⟨P, [0], P, 1⟩,
  ⟨P, [1,0], P, 54⟩,
  ⟨P, [1,1,1], J, 158⟩,
  ⟨P, [1,1,0,0,0], O, 9566⟩,
  ⟨Q, [0,0], O, 17⟩,
  ⟨Q, [1], Q, 6⟩,
  ⟨Q, [0,1], Q, 57⟩,
  ⟨J, [1], J, 3⟩,
  ⟨J, [0,1], A, 60⟩,
  ⟨O, [1], A, 6⟩,
  ⟨A, [0,1], B, 63⟩,
  ⟨B, [1], B, 6⟩,
  ⟨B, [0,1,1,1,1,1,1,0,1,1,1,1,1,1,1], Q, 25127190032831⟩,
  ⟨B, [0,1,1,1,1,1,1,1,1,1], C, 119304639⟩,
  ⟨C, [1,1,1,1,1,1,0], P, 786371⟩,
  ⟨C, [0], C, 6⟩,
  ⟨O, [0,0], R, 63⟩,
  ⟨R, [1,0], R, 54⟩,
  ⟨R, [0,1,0], R, 503⟩,
  ⟨R, [0,0], Z, 63⟩,
  ⟨Z, [0,0], G, 63⟩,
  ⟨G, [1,1,0,1,0,0,0,1], Q, 3701982⟩,
  ⟨G, [1,1,1,1,1,1,0,0], P, 12843678⟩,
  ⟨Z, [1,1,0,1,1,0,1,1,0], P, 618406⟩]

/-- Only the input equations are required in this language. The number
and order of switches and the lengths of visits are unrestricted. -/
def Accepted (x : ℕ) : Prop :=
  ∃ (l : ℕ → Row) (v : ℕ → ℕ), v 0 = x ∧ (l 0).src = O ∧
    ∀ j, l j ∈ menu ∧ (l j).dst = (l (j+1)).src ∧
      8^(l j).word.length * v (j+1) =
        9^(l j).word.length * v j + offset (l j).word

private def Good (l : Row) : Prop :=
  l.edge.valid ∧ l.edge.p < l.edge.u ∧
    0 < l.src.a ∧ l.src.q ≤ 9 ∧ l.src.d ≤ 28

private instance (l : Row) : Decidable (Good l) := by unfold Good; infer_instance

set_option maxHeartbeats 2000000 in
private theorem check_menu : ∀ l ∈ menu, Good l := by decide +kernel

/-- A path of input blocks forces an unbounded true visitor, even when
its entrance lies at a different point on a differently priced orbit. -/
theorem visitor {z y i : ℕ} (hz : 0 < z) (hpath : Accepted z)
    (hi : 9 * shortcutStep^[i] y + 9 = 17 * z) :
    HasUnboundedOrbit y := by
  obtain ⟨l,v,hv,hs,h⟩ := hpath
  have good (j : ℕ) := check_menu (l j) (h j).1
  have inp (j : ℕ) : (l j).edge.input (v j) (v (j+1)) := (h j).2.2
  apply unbounded_of_path (e := fun j => (l j).edge) (v := v) (i := i)
  · change (l 0).src.atValue (v 0) _
    rw [hv,hs]
    exact hi.trans (Nat.add_zero _).symm
  · intro j
    exact ⟨(good j).1, inp j, (h j).2.1⟩
  · have grows (j : ℕ) : j < v j := by
      induction j with
      | zero => rwa [hv]
      | succ j ih =>
        have positive : 0 < v j := by omega
        have hl := Nat.mul_lt_mul_of_pos_right (good j).2.1 positive
        have hh := inp j
        unfold Edge.input at hh
        have inc : v j < v (j+1) := by
          by_contra! hn
          have := Nat.mul_le_mul_left (l j).edge.p hn
          omega
        omega
    intro M
    let k := 9*M+28
    obtain ⟨_,_,ha,hq,hd⟩ := good k
    refine ⟨k, ?_⟩
    change (l k).src.q * M + (l k).src.d < (l k).src.a * v k + (l k).src.c
    have hh : (l k).src.q * M + (l k).src.d ≤ k :=
      Nat.add_le_add (Nat.mul_le_mul_right M hq) hd
    exact lt_of_le_of_lt hh ((grows k).trans_le
      ((Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right _ _)))

/-- Arbitrary cofactor and arbitrary initial zero-run of length at least two.
The marked input value is the one after that run. -/
theorem smaller_unbounded {n w : ℕ} (hn : 2 ≤ n) (hw : 0 < w)
    (hp : Accepted (9^n*w)) :
    ∃ y, 0 < y ∧ y < 2*8^n*w-5 ∧ HasUnboundedOrbit y := by
  let d := 2*n-2
  have fe : 2*8^n*w = 2^(n+3)*(2^d*w) := by
    rw [← mul_assoc, ← pow_add, show n+3+d = 3*n+1 by dsimp only [d]; omega,
      pow_succ', pow_mul, show (2:ℕ)^3 = 8 by decide]
  have low : 0 < 2^d*w := by positivity
  have cost : 32*(2^d*w) ≤ 2*8^n*w := by
    rw [fe]
    exact Nat.mul_le_mul_right _ (show 2^5 ≤ (2:ℕ)^(n+3) from
      Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨2^d*(17*w)-1, ?_, ?_, ?_⟩
  · rw [mul_left_comm]
    omega
  · rw [mul_left_comm]
    omega
  apply visitor (i := d) (by positivity) hp
  rw [adaptive_odd_shift d (17*w) (by positivity)]
  have ee : 9*(3^d*(17*w)) = 17*(9^n*w) := by
    rw [← mul_assoc, show (9:ℕ) = 3^2 by decide, ← pow_add,
      show 2+d = 2*n by dsimp only [d]; omega, pow_mul]
    ring
  have : 0 < 3^d*(17*w) := by positivity
  omega

theorem must_exit {n w : ℕ} (hn : 2 ≤ n) (hw : 0 < w)
    (hmin : ∀ y, 0 < y → y < 2*8^n*w-5 → HasBoundedOrbit y) :
    ¬Accepted (9^n*w) := by
  intro h
  obtain ⟨y,hy,hlt,hun⟩ := smaller_unbounded hn hw h
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hun (hmin y hy hlt)

#print axioms visitor
#print axioms smaller_unbounded
#print axioms must_exit

#print axioms Edge.advance
#print axioms unbounded_of_path

end CollatzConjecture.SignedPacketSwitch
