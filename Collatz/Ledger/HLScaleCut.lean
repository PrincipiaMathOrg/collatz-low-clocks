import Collatz.Ledger.HLGridBound

/-!
# Word-changing affine restarts across unbounded pauses

Two streams agree in total duration and have proportional intercepts
on a cofinal set of cuts. One divisibility condition at the start
produces a genuine escaping positive integer comparison. When all
sufficiently large output gaps are followed by a grid of such cuts,
the new sequence raises the corresponding primary test.
-/

namespace CollatzConjecture.HLScaleCut

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket

variable {x e f : Seq} {a b k z : ℕ} {R : Rule}

def total (f : Seq) (z n : ℕ) := 3^n*z+offset f n

theorem total_add (f : Seq) (z i k : ℕ) :
    total f z (i+k) = 3^k*total f z i + 2^date f i*offset (drop f i) k := by
  unfold total
  rw [offset_add,pow_add]
  ring

theorem total_earlier {i j : ℕ} (ij : i≤j) (h : 2^date f j ∣ total f z j) :
    2^date f i ∣ total f z i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ij
  have v := dvd_trans (pow_dvd_pow 2 (show date f i ≤ date f (i+d) by
    rw [date_add]; omega)) h
  rw [total_add] at v
  have t := Nat.dvd_sub v (dvd_mul_right (2^date f i) (offset (drop f i) d))
  rw [Nat.add_sub_cancel] at t
  exact ((show (2:ℕ).Coprime 3 by decide).pow_right d |>.pow_left (date f i)).dvd_of_dvd_mul_left t

theorem realize (p : ∀ n, 0<f n)
    (h : ∀ i, ∃ j≥i, 2^date f j ∣ total f z j) :
    ∃ y, Marks y f ∧ y 0=z ∧ ∀ j, 2^date f j*y j=total f z j := by
  let y (n : ℕ) := total f z n / 2^date f n
  have eq (n : ℕ) : 2^date f n*y n=total f z n := by
    obtain ⟨j,v,q⟩ := h n
    exact Nat.mul_div_cancel' (total_earlier v q)
  refine ⟨y,⟨p,?_⟩,by simp [y,total,date,offset],eq⟩
  intro i
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^date f i)
  rw [← Nat.mul_assoc,←pow_add,←date,eq]
  calc
    total f z (i+1) = 3*total f z i + 2^date f i := by unfold total; rw [offset]; ring
    _ = _ := by rw [←eq]; ring

structure Cut (e f : Seq) (a b j : ℕ) : Prop where
  time : date f j=date e j
  scale : b*offset f j=a*offset e j

theorem Cut.next {j : ℕ} (first : Cut e f a b j) (last : Cut e f a b (j+k)) :
    Cut (drop e j) (drop f j) a b k := by
  have r := last.time
  rw [date_add,date_add,first.time] at r
  refine ⟨Nat.add_left_cancel r,?_⟩
  have t := last.scale
  rw [offset_add,offset_add,first.time] at t
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^date e j)
  apply Nat.add_left_cancel (n:=3^k*(a*offset e j))
  calc
    _ = b*(3^k*offset f j+2^date e j*offset (drop f j) k) := by rw [← first.scale]; ring
    _ = _ := by rw [t]; ring

theorem Cut.total_eq {j : ℕ} (h : Cut e f a b j) (hx : Marks x e) (v : b*z=a*x 0) :
    b*total f z j=2^date f j*(a*x j) := by
  unfold total
  rw [mul_add,mul_left_comm b,h.scale,v,h.time,mul_left_comm (2^date e j) a,offset_eq hx]
  ring

theorem Cut.visitor (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : ∀ n, 0<f n) (odd : b.Coprime 2) (lt : b<a)
    (enter : b ∣ a*x 0) (co : ∀ i, ∃ j ≥ i, Cut e f a b j) :
    ∃ y, Marks y f ∧ HasUnboundedOrbit (y 0) ∧
      ∀ j, Cut e f a b j → b*y j=a*x j := by
  obtain ⟨z,v⟩ := enter
  have int (i : ℕ) : ∃ j ≥ i, 2^date f j ∣ total f z j := by
    obtain ⟨j,ij,t⟩ := co i
    refine ⟨j,ij,?_⟩
    exact (odd.pow_right (date f j)).symm.dvd_of_dvd_mul_left
      ⟨_,t.total_eq hx v.symm⟩
  obtain ⟨y,hy,_,r⟩ := realize p int
  have same (j : ℕ) (t : Cut e f a b j) : b*y j=a*x j := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^date f j)
    rw [mul_left_comm,r,t.total_eq hx v.symm]
  refine ⟨y,hy,?_,same⟩
  intro B
  have esc : ∀ N, ∃ k, N < shortcutStep^[k] (x 0) := by
    by_contra! bad
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp u)
      ((hasBoundedOrbit_iff_shortcutBound _).mpr bad)
  obtain ⟨i,_,q⟩ := exists_last_visit_of_unbounded (le_max_left (x 0) B) esc
  obtain ⟨j,t,c⟩ := co (i+1)
  have s := q (date e j) (lt_of_lt_of_le t (hx.inc.id_le j))
  rw [hx.hit] at s
  have larger : B < y j := by
    by_contra! low
    have strict := Nat.mul_lt_mul_of_pos_right lt (show 0<x j by omega)
    have l := Nat.mul_le_mul_left b (low.trans (by omega : B≤x j))
    rw [same j c] at l
    omega
  obtain ⟨n,hit⟩ := exists_collatzIterate_eq_shortcutIterate (date f j) (y 0)
  exact ⟨n,by rw [hit,hy.hit]; exact larger⟩

#print axioms realize
#print axioms Cut.next
#print axioms Cut.visitor

theorem Cut.join {j : ℕ} (first : Cut e f a b j) (next : Cut (drop e j) (drop f j) a b k) :
    Cut e f a b (j+k) := by
  constructor
  · rw [date_add,date_add,first.time,next.time]
  rw [offset_add,offset_add,first.time,mul_add,mul_add a,
    mul_left_comm b (3^k),mul_left_comm a (3^k),first.scale,
    mul_left_comm b (2^date e j),mul_left_comm a (2^date e j),next.scale]

theorem Cut.strong (v : Cut e f a b k) (lt : b<a) (hk : 0<k) :
    offset e k < offset f k := by
  by_contra! le
  have h := Nat.mul_le_mul_left b le
  rw [v.scale] at h
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right lt (offset_pos e hk))

/-- No fixed block grammar is required. It is enough to have cuts
at the indicated grid after each sufficiently large output gap. -/
theorem no_grid (h : Extreme R e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : ∀ n, 0<f n) (odd : b.Coprime 2) (lt : b<a) (enter : b ∣ a*x 0)
    (un : ¬Bounded f) (eq : R.width f=R.width e) (pos : 0<R.width e)
    (le : ∃ c, ∀ i, f i ≤ e i+c)
    (align : ∃ C, ∀ i, C < f i → ∀ n, Cut e f a b (i+1+R.width e*n)) : False := by
  obtain ⟨C,v⟩ := align
  obtain ⟨i,hi⟩ : ∃ i, C<f i := by by_contra! z; exact un ⟨C,z⟩
  have co (n : ℕ) : ∃ j≥n, Cut e f a b j :=
    ⟨_,le_trans (Nat.le_mul_of_pos_left n pos) (Nat.le_add_left _ _),v i hi n⟩
  obtain ⟨y,hy,r,_⟩ := Cut.visitor hx u p odd lt enter co
  apply h.no_raise hy r un eq le
  refine ⟨C,?_⟩
  intro j q n
  have s := v j q (n+1)
  rw [Nat.mul_succ,← Nat.add_assoc] at s
  exact ((v j q n).next s).strong lt pos

#print axioms Cut.join
#print axioms no_grid

/-- With proportional intercepts, the last output gap can only
exceed the last input gap by an amount depending on the block width. -/
theorem Cut.last_le (h : Cut e f a b (k+1)) (lt : b<a) :
    f k ≤ e k+2*(k+1) := by
  have lo : 2^date e k ≤ offset e (k+1) := by rw [offset]; omega
  have hi : offset f (k+1) ≤ 2^(date f k+2*(k+1)) := by
    rw [offset,pow_add,pow_mul,show (2:ℕ)^2=4 by decide,pow_succ]
    have t := offset_bound f k
    have s := Nat.mul_le_mul_right (2^date f k) (Nat.one_le_pow k 4 (by decide))
    nlinarith
  have d := lt_of_le_of_lt lo ((h.strong lt (Nat.succ_pos _)).trans_le hi)
  have q := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).lt_iff_lt.mp d
  have t := h.time
  rw [date,date] at t
  omega

def Blocks (e f : Seq) (a b k : ℕ) : Prop :=
  ∀ n, Cut (drop e (k*n)) (drop f (k*n)) a b k

theorem Blocks.at_cut (h : Blocks e f a b k) {j : ℕ} (d : k∣j) :
    Cut e f a b j := by
  obtain ⟨n,rfl⟩ := d
  induction n with
  | zero => rw [Nat.mul_zero]; exact ⟨rfl,by simp [offset]⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    exact ih.join (h n)

theorem Blocks.last (h : Blocks e f a b k) (lt : b<a)
    {i : ℕ} (d : k∣i+1) : f i ≤ e i+2*k := by
  rcases k with _|k
  · simp at d
  obtain ⟨n,t⟩ := d
  rcases n with _|n
  · simp at t
  rw [Nat.mul_succ] at t
  have v := (h n).last_le lt
  simp only [drop] at v
  rw [show (k+1)*n+k=i by omega] at v
  exact v

theorem Blocks.unbounded (h : Blocks e f a b k) (hx : Marks x e)
    (pos : 0<k) (un : ¬Bounded e) : ¬Bounded f := by
  rintro ⟨B,q⟩
  have le (s n : ℕ) : date (drop f s) n ≤ n*B := by
    induction n with
    | zero => simp [date]
    | succ n ih =>
      rw [date,Nat.succ_mul]
      exact Nat.add_le_add ih (q _)
  apply un
  refine ⟨k*B,?_⟩
  intro i
  let j := k*(i/k)
  have a : j ≤ i := Nat.mul_div_le i k
  have b : i<j+k := by have := Nat.mod_add_div i k; have := Nat.mod_lt i pos; unfold j; omega
  have u := hx.inc.monotone (show i+1≤j+k from b)
  have v := hx.inc.monotone a
  rw [date,date_add,← (h (i/k)).time] at u
  have := le (k*(i/k)) k
  omega

/-- The input block interiors may be arbitrary. Large gaps of the
output must lie just before cuts. -/
theorem no_blocks (h : Extreme R e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded e) (p : ∀ n, 0<f n) (odd : b.Coprime 2)
    (lt : b<a) (enter : b ∣ a*x 0) (v : Blocks e f a b k)
    (eq : R.width f=R.width e) (pos : 0<R.width e) (mul : k ∣ R.width e)
    (align : ∃ C, ∀ i, C<f i → k∣i+1) : False := by
  obtain ⟨C,q⟩ := align
  apply no_grid h hx u p odd lt enter (v.unbounded hx (Nat.pos_of_dvd_of_pos mul pos) un)
    eq pos
  · refine ⟨C+2*k,fun i => ?_⟩
    by_cases t : C<f i
    · have := v.last lt (q i t)
      omega
    omega
  refine ⟨C,fun i hi n => ?_⟩
  exact v.at_cut (dvd_add (q i hi) (dvd_mul_of_dvd_left mul n))

#print axioms Cut.last_le
#print axioms Blocks.unbounded
#print axioms no_blocks

end CollatzConjecture.HLScaleCut
