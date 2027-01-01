import Collatz.Ledger.HLRestartMotif

/-!
# Smooth openings for arbitrary charts and touching motifs

When the scale denominator has no factors besides 2 and 3,
two cofinal cuts pay for both parts. Incrementing the last
output gap by one lets a moved 2 touch the preceding motif.
-/

namespace CollatzConjecture.HLRestartTouch

open HLScopeFilter HLScopeRange HLPriority HLPrimePacket HLGridBound
open HLBlockRestart HLRestartAffine HLRestartPads HLRestartPalette
open HLRestartSpike (Ones)

variable {A : Chart} {x y g e f w m : Seq} {L : List Test}
variable {a b i k n p r t K N H : ℕ}

def raw (A : Chart) (z : ℕ) : ℤ := (A.a:ℤ)*z+A.c

theorem scaled (hx : Marks x e) (v : Cut A e f i) :
    (2:ℤ)^date e i*raw A (x i) = 3^i*raw A (x 0)+(A.b:ℤ)*offset f i := by
  have t := congrArg (fun a : ℕ => (a:ℤ)) (offset_eq hx i)
  push_cast at t
  unfold raw
  linear_combination (A.a:ℤ)*t-v.scale

theorem entry_two (hx : Marks x e) (v : Cut A e f i) (d : 2^r ∣ A.b)
    (lo : r ≤ i) : (2:ℤ)^r ∣ raw A (x 0) := by
  have z : (2:ℤ)^r ∣ (2:ℤ)^date e i*raw A (x i) :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (lo.trans (hx.inc.id_le _))) _
  rw [scaled hx v] at z
  have q := (dvd_add_left (dvd_mul_of_dvd_left (by exact_mod_cast d : (2:ℤ)^r ∣ (A.b:ℤ))
    (offset f i:ℤ))).mp z
  have w : 2^r ∣ 3^i*(raw A (x 0)).natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr q
  apply Int.natAbs_dvd_natAbs.mp
  simpa using ((show (2:ℕ).Coprime 3 by decide).pow_left r |>.pow_right i).dvd_of_dvd_mul_left w

theorem entry_three (hx : Marks x e) (v : Cut A e f i) (d : 3^t ∣ A.b)
    (lo : t ≤ i) : (3:ℤ)^t ∣ raw A (x i) := by
  have z : (3:ℤ)^t ∣ (2:ℤ)^date e i*raw A (x i) := by
    rw [scaled hx v]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ lo) _)
      (dvd_mul_of_dvd_left (by exact_mod_cast d) _)
  have w : 3^t ∣ 2^date e i*(raw A (x i)).natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr z
  apply Int.natAbs_dvd_natAbs.mp
  simpa using ((show (3:ℕ).Coprime 2 by decide).pow_left t |>.pow_right (date e i)).dvd_of_dvd_mul_left w

theorem opening (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (ap : 0<A.a) (bp : A.b=2^r*3^t)
    (co : ∀ n, ∃ i ≥ n, Cut A e f i) :
    ∃ i z, At A (x i) z ∧ ∀ n, ∃ j ≥ n, Cut A (drop e i) (drop f i) j := by
  have esc : ∀ n, ∃ k, n < shortcutStep^[k] (x 0) := by
    by_contra! bad
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp u)
      ((hasBoundedOrbit_iff_shortcutBound _).mpr bad)
  obtain ⟨p,_,v⟩ := exists_last_visit_of_unbounded (le_max_left (x 0) A.c.natAbs) esc
  obtain ⟨i,l,c⟩ := co (p+1+t)
  have large := v (date e i) (lt_of_lt_of_le (by omega : p < i) (hx.inc.id_le _))
  rw [hx.hit] at large
  have pos : 0 ≤ raw A (x i) := by
    have := Nat.le_mul_of_pos_left (x i) ap
    unfold raw
    rw [←Nat.cast_mul]
    omega
  have suffix (n : ℕ) : ∃ j ≥ n, Cut A (drop e i) (drop f i) j := by
    obtain ⟨j,k,m⟩ := co (i+n)
    rw [←Nat.add_sub_of_le (by omega : i ≤ j)] at m
    exact ⟨j-i,by omega,c.next m⟩
  obtain ⟨j,s,d⟩ := suffix r
  have hy : Marks (drop x i) (drop e i) := HLScopeCommon.shift hx i
  have dv : A.b ∣ (raw A (x i)).toNat := by
    rw [bp]
    apply ((show (2:ℕ).Coprime 3 by decide).pow_left r |>.pow_right t).mul_dvd_of_dvd_of_dvd
    · zify
      rw [Int.toNat_of_nonneg pos]
      simpa [drop] using entry_two hy d (r:=r) (by rw [bp]; exact dvd_mul_right _ _) s
    zify
    rw [Int.toNat_of_nonneg pos]
    exact entry_three hx c (by rw [bp]; exact dvd_mul_left _ _) (by omega)
  refine ⟨i,(raw A (x i)).toNat/A.b,?_,suffix⟩
  have t := congrArg (fun k : ℕ => (k:ℤ)) (Nat.mul_div_cancel' dv)
  rw [Nat.cast_mul,Int.toNat_of_nonneg pos] at t
  exact t

theorem cuts (h : Preferred (test K N H) L m g) (mem : test K N H ∈ L)
    (w : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (p : ∀ j, 0<f j) (b : Bounded f) (v : Pad H f) (ap : 0<A.a)
    (bp : A.b=2^r*3^t) (co : ∀ n, ∃ i ≥ n, Cut A e f i) : Pad H e := by
  obtain ⟨i,z,t,c⟩ := opening hx esc ap bp co
  have hy : Marks (drop x i) (drop e i) := HLScopeCommon.shift hx i
  obtain ⟨y,u,_,_⟩ := Cut.visitor hy (HLScopeCommon.unb_shift hx esc i)
    (f:=drop f i) (fun j => p (i+j)) ap (by rw [bp]; positivity) (z:=z) t c
  obtain ⟨B,r⟩ := b
  exact required h mem w u ⟨B,fun j => r (i+j)⟩ (v.tail i)

#print axioms scaled
#print axioms entry_two
#print axioms entry_three
#print axioms opening
#print axioms cuts

/-- The comparison is evaluated just after a possible borrowed
zero, so its intercept is a−b even though the denominator is 2b. -/
def chart (a b : ℕ) : Chart := ⟨a,2*b,(a:ℤ)-b⟩

def bump (f : Seq) (n : ℕ) : Seq :=
  fun j => if j+1=n then f j+1 else f j

structure Pair (a b : ℕ) (e f : Seq) (n : ℕ) : Prop where
  time : date e n=date f n+1
  mass : (a:ℤ)*pulse e n=(b:ℤ)*(3^n+2*pulse f n)

theorem Pair.park (v : Pair a b e f n) (z : Ones e n p) (t : Ones f n p) :
    Pair a b e f (n+p) := by
  constructor
  · rw [z.date_eq,t.date_eq,v.time]
    omega
  have x := (HLRestartMove.zeros (e:=drop e n) (n:=p) (fun j u => z _ (by omega) (by omega))).2
  have y := (HLRestartMove.zeros (e:=drop f n) (n:=p) (fun j u => t _ (by omega) (by omega))).2
  rw [HLRestartMove.pulse_add,HLRestartMove.pulse_add,x,y,pow_add]
  linear_combination (3:ℤ)^p*v.mass

theorem bump_eq (f : Seq) (z : 0<n) :
    date (bump f n) n=date f n+1 ∧ offset (bump f n) n=offset f n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
  obtain ⟨t,w⟩ := congruent (e:=bump f (k+1)) (f:=f) (n:=k)
    (fun i h => by rw [bump,ite_eq_right (by omega)])
  rw [date,date,t,offset,offset,w,t]
  simp [bump,Nat.add_assoc]

theorem touch (v : Pair a b e f n) (z : 0<n) :
    Cut (chart a b) e (bump f n) n := by
  obtain ⟨t,w⟩ := bump_eq f z
  refine ⟨t.trans v.time.symm,?_⟩
  have u := v.mass
  unfold pulse at u
  rw [v.time,pow_succ] at u
  rw [w,v.time,pow_succ]
  simp only [chart,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination -u

theorem touch_park (v : Pair a b e f n) (z : 0<n) (u : Ones e n p) (t : Ones f n p) :
    Cut (chart a b) e (bump f (n+p)) (n+p) := touch (v.park u t) (by omega)

#print axioms Pair.park
#print axioms bump_eq
#print axioms touch
#print axioms touch_park

end CollatzConjecture.HLRestartTouch
