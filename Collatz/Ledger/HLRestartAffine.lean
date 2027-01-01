import Collatz.Ledger.HLScaleCut
import Collatz.Ledger.HLRestartDecode

/-!
# Asynchronous affine comparisons with delayed divisibility

Allow different odd and shortcut clocks, and affine charts with
signed offsets. Even denominators are admissible when the output
date minus their 2-adic valuation is unbounded on the comparisons.
For fixed positive endpoint slope, the comparison carries escape.
A finite decoder can instead certify escape for varying charts.
-/

namespace CollatzConjecture.HLRestartAffine

open HLScopeFilter HLPriority HLPrimePacket HLBlockRestart HLGridBound
open HLScaleCut (total total_add)
open HLRestartDyadic HLRestartDecode

structure Chart where
  a : ℕ
  b : ℕ
  c : ℤ

def At (A : Chart) (x y : ℕ) : Prop :=
  (A.b:ℤ)*y = (A.a:ℤ)*x + A.c

/-- A source segment of i gaps and an output segment of j gaps
carry chart A into chart B. Both equations are independent of the start. -/
structure Link (A B : Chart) (e f : Seq) (i j : ℕ) : Prop where
  slope : (B.b:ℤ)*2^date e i*3^j*A.a = (A.b:ℤ)*2^date f j*B.a*3^i
  shift : (B.b:ℤ)*2^date e i*(3^j*A.c + A.b*(offset f j:ℤ)) =
    (A.b:ℤ)*2^date f j*(2^date e i*B.c + B.a*(offset e i:ℤ))

variable {A B C : Chart} {e f x y : Seq} {i j k l z : ℕ}

theorem Link.join (h : Link A B e f i j)
    (g : Link B C (drop e i) (drop f j) k l) (b : 0<B.b) :
    Link A C e f (i+k) (j+l) := by
  constructor
  · rw [date_add,date_add,pow_add,pow_add,pow_add,pow_add]
    apply mul_left_cancel₀ (show (B.b:ℤ) ≠ 0 by exact_mod_cast b.ne')
    linear_combination
      (C.b:ℤ)*2^date (drop e i) k*3^l*h.slope +
      (A.b:ℤ)*2^date f j*3^i*g.slope
  rw [date_add,date_add,offset_add,offset_add]
  push_cast
  simp only [pow_add]
  apply mul_left_cancel₀ (show (B.b:ℤ) ≠ 0 by exact_mod_cast b.ne')
  linear_combination
    (C.b:ℤ)*2^date (drop e i) k*3^l*h.shift +
    (A.b:ℤ)*2^date e i*2^date f j*g.shift +
    (A.b:ℤ)*2^date f j*(offset e i:ℤ)*g.slope

theorem Link.total_eq (h : Link A B e f i j) (hx : Marks x e)
    (b : 0<A.b) (v : At A (x 0) z) :
    (B.b:ℤ)*total f z j = 2^date f j*((B.a:ℤ)*x i+B.c) := by
  have w : (2:ℤ)^date e i*x i = 3^i*(x 0:ℤ)+offset e i := by
    exact_mod_cast offset_eq hx i
  unfold At at v
  unfold total
  push_cast
  apply mul_left_cancel₀ (show (A.b:ℤ)*2^date e i ≠ 0 by positivity)
  linear_combination
    (B.b:ℤ)*2^date e i*3^j*v +
    (x 0:ℤ)*h.slope + h.shift -
    (A.b:ℤ)*2^date f j*B.a*w

/-- Clearing b loses r bits, leaving n useful bits. -/
def Ready (f : Seq) (j b n : ℕ) : Prop :=
  ∃ r w : ℕ, b=2^r*w ∧ w.Coprime 2 ∧ r+n ≤ date f j

theorem Ready.initial {b : ℕ} (h : Ready f j b (date f i)) (le : i ≤ j)
    (u : 2^date f j ∣ b*total f z j) : 2^date f i ∣ total f z i := by
  obtain ⟨r,w,hb,o,t⟩ := h
  have a := dvd_trans (Nat.pow_dvd_pow 2 t) u
  rw [pow_add,hb,mul_assoc (2^r)] at a
  have g := (Nat.mul_dvd_mul_iff_left (by positivity : 0<2^r)).mp a
  have d := (o.pow_right (date f i)).symm.dvd_of_dvd_mul_left g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [total_add] at d
  have p := Nat.dvd_sub d (dvd_mul_right (2^date f i) (offset (drop f i) k))
  rw [Nat.add_sub_cancel] at p
  exact ((show (2:ℕ).Coprime 3 by decide).pow_right k |>.pow_left (date f i)).dvd_of_dvd_mul_left p

def Covered (A : Chart) (e f : Seq) : Prop :=
  ∀ n, ∃ i j B, n ≤ j ∧ Link A B e f i j ∧ Ready f j B.b (date f n)

theorem Covered.realize (co : Covered A e f) (hx : Marks x e)
    (p : ∀ n, 0<f n) (b : 0<A.b) (v : At A (x 0) z) :
    ∃ y, Marks y f ∧ y 0=z ∧ ∀ i j B, Link A B e f i j → At B (x i) (y j) := by
  have integral (n : ℕ) : ∃ j ≥ n, 2^date f j ∣ total f z j := by
    obtain ⟨i,j,B,le,h,r⟩ := co n
    have q : (2:ℤ)^date f j ∣ (B.b:ℤ)*total f z j :=
      ⟨_,h.total_eq hx b v⟩
    exact ⟨n,le_rfl,r.initial le (by exact_mod_cast q)⟩
  obtain ⟨y,hy,first,t⟩ := HLScaleCut.realize p integral
  refine ⟨y,hy,first,?_⟩
  intro i j B h
  have w := h.total_eq hx b v
  rw [← t j] at w
  push_cast at w
  rw [mul_left_comm] at w
  exact mul_left_cancel₀ (by positivity : (2:ℤ)^date f j ≠ 0) w

theorem Covered.transfer {Q S : Type} [Finite Q] {q : ℕ → Q} {h : ℕ → S}
    {m g : Seq} {L : List Test} (co : Covered A e f) (hx : Marks x e)
    (p : ∀ n, 0<f n) (b : 0<A.b) (v : At A (x 0) z)
    (s : Preferred chain L m g) (t : chain ∈ L) (w : keep (tests L) g e)
    (u : HLResidue.Free h) (r : Decode q h (fun n => f n % 2^(k+1))) : Good k e := by
  obtain ⟨y,hy,_⟩ := co.realize hx p b v
  exact HLRestartDecode.transfer s t w hy u r

#print axioms Link.join
#print axioms Link.total_eq
#print axioms Ready.initial
#print axioms Covered.realize
#print axioms Covered.transfer

/-- Cofinal affine relations with uniform elementary bounds. No
per-step order or uniform chart is assumed. -/
def Growth (A : Chart) (e f : Seq) : Prop :=
  ∃ m : ℕ, ∀ n, ∃ i j B, n ≤ i ∧ Link A B e f i j ∧
    0<B.a ∧ B.b ≤ m*B.a ∧ -B.c ≤ (m:ℤ)*B.a

theorem Covered.visitor (co : Covered A e f) (grow : Growth A e f)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : ∀ n, 0<f n) (b : 0<A.b) (v : At A (x 0) z) :
    ∃ y, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ y 0=z ∧
      ∀ i j B, Link A B e f i j → At B (x i) (y j) := by
  obtain ⟨y,hy,first,rel⟩ := co.realize hx p b v
  refine ⟨y,hy,?_,first,rel⟩
  obtain ⟨m,g⟩ := grow
  intro N
  have esc : ∀ n, ∃ k, n < shortcutStep^[k] (x 0) := by
    by_contra! bad
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp u)
      ((hasBoundedOrbit_iff_shortcutBound _).mpr bad)
  obtain ⟨k,_,q⟩ := exists_last_visit_of_unbounded (le_max_left (x 0) (m*(N+1))) esc
  obtain ⟨i,j,B,t,h,a,l,r⟩ := g (k+1)
  have s := q (date e i) (lt_of_lt_of_le t (hx.inc.id_le i))
  rw [hx.hit] at s
  have high : N < y j := by
    by_contra! w
    have lo : (B.b:ℤ)*y j ≤ (m:ℤ)*B.a*N := by exact_mod_cast Nat.mul_le_mul l w
    have hi : (B.a:ℤ)*(m*(N+1:ℤ)) < (B.a:ℤ)*x i := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (le_max_right _ _) s) a
    have eq := rel _ _ _ h
    unfold At at eq
    linarith
  obtain ⟨n,hit⟩ := exists_collatzIterate_eq_shortcutIterate (date f j) (y 0)
  exact ⟨n,by rw [hit,hy.hit]; exact high⟩

/-- Any fixed terminal chart with positive slope carries escape.
The initial chart and the two clocks can differ. -/
theorem fixed_visitor (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : ∀ n, 0<f n) (b : 0<A.b) (v : At A (x 0) z) (a' : 0<B.a) (b' : 0<B.b)
    (co : ∀ n, ∃ i j, n ≤ i ∧ n ≤ j ∧ Link A B e f i j) :
    ∃ y, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ y 0=z ∧
      ∀ i j D, Link A D e f i j → At D (x i) (y j) := by
  have inc : StrictMono (date f) := strictMono_nat_of_lt_succ fun i => by
    rw [date]
    exact Nat.lt_add_of_pos_right (p i)
  have cv : Covered A e f := by
    obtain ⟨r,w,h,eq⟩ := Nat.exists_eq_two_pow_mul_odd b'.ne'
    intro n
    obtain ⟨i,j,_,s,g⟩ := co (r+date f n)
    exact ⟨i,j,B,(inc.id_le n).trans ((Nat.le_add_left _ _).trans s),g,r,w,eq,
      Nat.coprime_two_right.mpr h,s.trans (inc.id_le j)⟩
  apply cv.visitor _ hx u p b v
  let m := B.b+B.c.natAbs
  have w := Nat.le_mul_of_pos_right m a'
  refine ⟨m,fun n => ?_⟩
  obtain ⟨i,j,s,_,g⟩ := co n
  have l : B.c.natAbs ≤ m*B.a := (Nat.le_add_left _ _).trans w
  have r : -B.c ≤ (B.c.natAbs:ℤ) := by omega
  exact ⟨i,j,B,s,g,a',(Nat.le_add_right _ _).trans w,r.trans (by exact_mod_cast l)⟩

/-- The same chart on both ends of an equal-clock comparison. -/
structure Cut (A : Chart) (e f : Seq) (k : ℕ) : Prop where
  time : date f k = date e k
  scale : (A.b:ℤ)*offset f k+3^k*A.c = (A.a:ℤ)*offset e k+2^date e k*A.c

theorem Cut.link (h : Cut A e f k) : Link A A e f k k := by
  constructor
  · rw [h.time]
    ring
  rw [h.time]
  linear_combination (A.b:ℤ)*2^date e k*h.scale

theorem Cut.join (h : Cut A e f i) (g : Cut A (drop e i) (drop f i) k) :
    Cut A e f (i+k) := by
  constructor
  · rw [date_add,date_add,h.time,g.time]
  rw [offset_add,offset_add,date_add,h.time]
  push_cast
  simp only [pow_add]
  linear_combination (3:ℤ)^k*h.scale + (2:ℤ)^date e i*g.scale

theorem Cut.next (h : Cut A e f i) (g : Cut A e f (i+k)) :
    Cut A (drop e i) (drop f i) k := by
  have t := g.time
  rw [date_add,date_add,h.time] at t
  refine ⟨Nat.add_left_cancel t,?_⟩
  have v := g.scale
  rw [offset_add,offset_add,date_add,h.time] at v
  push_cast at v
  simp only [pow_add] at v
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^date e i ≠ 0)
  linear_combination v - (3:ℤ)^k*h.scale

theorem Cut.visitor (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : ∀ n, 0<f n) (a : 0<A.a) (b : 0<A.b) (v : At A (x 0) z)
    (co : ∀ n, ∃ j ≥ n, Cut A e f j) :
    ∃ y, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ y 0=z ∧
      ∀ j, Cut A e f j → At A (x j) (y j) := by
  have c (n : ℕ) : ∃ i j, n ≤ i ∧ n ≤ j ∧ Link A A e f i j := by
    obtain ⟨j,t,h⟩ := co n
    exact ⟨j,j,t,t,h.link⟩
  obtain ⟨y,hy,w,d,r⟩ := fixed_visitor hx u p b v a b c
  exact ⟨y,hy,w,d,fun j g => r j j A g.link⟩

#print axioms Covered.visitor
#print axioms fixed_visitor
#print axioms Cut.link
#print axioms Cut.join
#print axioms Cut.next
#print axioms Cut.visitor

/-- The offset after replacing x by x+1. -/
def pulse (e : Seq) (k : ℕ) : ℤ :=
  offset e k + (2:ℤ)^date e k - 3^k

theorem pulse_next (e : Seq) (k : ℕ) :
    pulse e (k+1) = 3*pulse e k + 2^date e k*((2:ℤ)^e k-2) := by
  unfold pulse
  rw [offset,date]
  push_cast
  rw [pow_add,pow_succ]
  ring

theorem pulse_nonneg (p : ∀ i, 0<e i) (k : ℕ) : 0 ≤ pulse e k := by
  induction k with
  | zero => simp [pulse,offset,date]
  | succ k ih =>
    rw [pulse_next]
    have d : (2:ℤ) ≤ 2^e k := by
      simpa only [pow_one] using pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (p k)
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr d))

theorem pulse_pos (p : ∀ i, 0<e i) (v : ∃ i<k, 1<e i) : 0 < pulse e k := by
  induction k with
  | zero => simp at v
  | succ k ih =>
    obtain ⟨i,lt,b⟩ := v
    rw [pulse_next]
    by_cases t : i<k
    · have d : (2:ℤ) ≤ 2^e k := by
        simpa only [pow_one] using pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (p k)
      have g := ih ⟨i,t,b⟩
      exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr d))
    have h : i=k := by omega
    subst i
    have m : (2:ℤ) < 2^e k := by
      simpa only [pow_one] using pow_lt_pow_right₀ (by decide : (1:ℤ)<2) b
    have q := pulse_nonneg p k
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) (sub_pos.mpr m))

theorem Cut.difference (h : Cut A e f k) :
    (A.b:ℤ)*(offset f k - (offset e k:ℤ)) =
      ((A.a:ℤ)-A.b-A.c)*offset e k + A.c*pulse e k := by
  unfold pulse
  linear_combination h.scale

theorem Cut.strong (h : Cut A e f k) (p : ∀ i, 0<e i) (hk : 0<k)
    (nonneg : 0 ≤ A.c) (lt : A.c < (A.a:ℤ)-A.b) :
    offset e k < offset f k := by
  by_contra! le
  have low : (A.b:ℤ)*(offset f k - (offset e k:ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have o : 0 < (offset e k:ℤ) := by exact_mod_cast offset_pos e hk
  rw [h.difference] at low
  exact (not_lt_of_ge low) (add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr lt) o) (mul_nonneg nonneg (pulse_nonneg p k)))

def center (a b : ℕ) : Chart := ⟨a,b,(a:ℤ)-b⟩

variable {a b : ℕ}

theorem at_center (a b u v : ℕ) : At (center a b) u v ↔ b*(v+1)=a*(u+1) := by
  have eq : b*(v+1)=a*(u+1) ↔ (b:ℤ)*(v+1:ℤ)=(a:ℤ)*(u+1:ℤ) := by
    exact_mod_cast Iff.rfl
  rw [eq]
  simp only [At,center]
  constructor <;> intro t <;> linarith

theorem center_cut (a b k : ℕ) (e f : Seq) :
    Cut (center a b) e f k ↔
      date f k=date e k ∧ (b:ℤ)*pulse f k = (a:ℤ)*pulse e k := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,?_⟩
    simp only [pulse,t]
    simp only [center] at h
    linear_combination h
  rintro ⟨t,h⟩
  refine ⟨t,?_⟩
  simp only [pulse,t] at h
  simp only [center]
  linear_combination h

theorem Cut.center_strong (h : Cut (center a b) e f k) (p : ∀ i, 0<e i)
    (lt : b<a) (v : ∃ i<k, 1<e i) : offset e k < offset f k := by
  have d := h.difference
  simp only [center,sub_self,zero_mul,zero_add] at d
  by_contra! le
  have low : (b:ℤ)*(offset f k - (offset e k:ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rw [d] at low
  exact (not_lt_of_ge low) (mul_pos (by omega) (pulse_pos p v))

theorem center_visitor (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : ∀ n, 0<f n) (ap : 0<a) (bp : 0<b) (enter : b ∣ a*(x 0+1))
    (co : ∀ n, ∃ j ≥ n, date f j=date e j ∧ (b:ℤ)*pulse f j = (a:ℤ)*pulse e j) :
    ∃ y, Marks y f ∧ HasUnboundedOrbit (y 0) ∧
      ∀ j, Cut (center a b) e f j → b*(y j+1) = a*(x j+1) := by
  obtain ⟨z,v⟩ := enter
  have pos : 0 < b*z := by rw [← v]; positivity
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_mul_pos_left pos).ne'
  have t : At (center a b) (x 0) r := (at_center _ _ _ _).mpr v.symm
  have c (n : ℕ) : ∃ j ≥ n, Cut (center a b) e f j := by
    obtain ⟨j,s,g⟩ := co n
    exact ⟨j,s,(center_cut _ _ _ _ _).mpr g⟩
  obtain ⟨y,hy,w,_,rel⟩ := Cut.visitor hx u p ap bp t c
  exact ⟨y,hy,w,fun j g => (at_center _ _ _ _).mp (rel j g)⟩

#print axioms pulse_next
#print axioms pulse_nonneg
#print axioms pulse_pos
#print axioms Cut.difference
#print axioms Cut.strong
#print axioms at_center
#print axioms center_cut
#print axioms Cut.center_strong
#print axioms center_visitor

end CollatzConjecture.HLRestartAffine
