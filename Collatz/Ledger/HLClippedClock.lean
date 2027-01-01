import Collatz.Ledger.HLMarkMinimum

/-!
# Truncated odd dates detect binary congruence

The list of odd times below k determines the start modulo 2^k and
conversely. A comparison delaying every date strictly raises an
integer statistic whenever the two starting residues differ.
-/

namespace CollatzConjecture.HLClippedClock

open HLScopeFilter HLPriority HLBlockRestart HLGridBound HLForcedReset

variable {x y e f : Seq} {n i j k a b u v : ℕ}

def Same (k u v : ℕ) : Prop := (2:ℤ)^k ∣ (u:ℤ)-v

def Split (k u v : ℕ) : Prop := Same k u v ∧ ¬Same (k+1) u v

theorem cop (k : ℕ) (o : Odd a) : IsCoprime ((2:ℤ)^k) (a:ℤ) := by
  obtain ⟨t,rfl⟩ := o
  have v : IsCoprime (2:ℤ) ((2*t+1:ℕ):ℤ) :=
    ⟨-(t:ℤ),1,by push_cast; ring⟩
  exact v.pow_left

theorem Same.symm (h : Same k u v) : Same k v u := by
  unfold Same at *
  rw [←neg_sub]
  exact dvd_neg.mpr h

theorem Same.mul (h : Same k u v) (a : ℕ) : Same k (a*u) (a*v) := by
  unfold Same
  push_cast
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem Same.cancel (h : Same k (a*u) (a*v)) (o : Odd a) : Same k u v := by
  unfold Same at h
  push_cast at h
  rw [←mul_sub] at h
  exact (cop k o).dvd_of_dvd_mul_left h

theorem Split.other (h : Split k u v) (w : Split k u j) : Same (k+1) v j := by
  obtain ⟨⟨m,p⟩,q⟩ := h
  obtain ⟨⟨n,s⟩,t⟩ := w
  have a : ¬(2:ℤ) ∣ m := by
    rintro ⟨l,rfl⟩
    apply q
    exact ⟨l,by rw [p,pow_succ,mul_assoc]⟩
  have b : ¬(2:ℤ) ∣ n := by
    rintro ⟨l,rfl⟩
    apply t
    exact ⟨l,by rw [s,pow_succ,mul_assoc]⟩
  obtain ⟨l,r⟩ : (2:ℤ) ∣ n-m := by omega
  refine ⟨l,?_⟩
  rw [pow_succ,mul_assoc,←r]
  linear_combination s-p

theorem Same.pow_le (o : Odd u) (p : Same k (2^i*u) (2^j*v)) : min k j ≤ i := by
  by_contra! h
  have a := (lt_min_iff.mp h).1
  have b := (lt_min_iff.mp h).2
  unfold Same at p
  push_cast at p
  have c := dvd_trans (pow_dvd_pow (2:ℤ) (show i+1 ≤ k from a)) p
  have d := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (show i+1 ≤ j from b)) (v:ℤ)
  have g := dvd_add c d
  rw [sub_add_cancel,pow_succ] at g
  obtain ⟨l,r⟩ := g
  have t := mul_left_cancel₀ (by positivity : (2:ℤ)^i≠0)
    (show (2:ℤ)^i*u=2^i*(2*l) by rw [r,mul_assoc])
  rw [Nat.odd_iff] at o
  omega

theorem Same.truncate (p : Same k (2^i*u) (2^j*v)) (o : Odd u) (w : Odd v) :
    min k i=min k j := by
  have q := Same.pow_le o p
  have r := Same.pow_le w p.symm
  omega

theorem Same.pow (a : min k i=min k j) : Same k (2^i) (2^j) := by
  unfold Same
  push_cast
  by_cases b : i=j
  · rw [b,sub_self]
    exact dvd_zero _
  exact dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))

theorem transport (hx : Marks x e) (hy : Marks y f)
    (d : min k (date e i)=min k (date f i)) :
    Same k (scaled x e (i+1)) (scaled y f (i+1)) ↔
      Same k (scaled x e i) (scaled y f i) := by
  have a : scaled x e (i+1)=3*scaled x e i+2^date e i := by
    simp only [scaled,power,date,pow_add,mul_assoc,hx.step]
    ring
  have b : scaled y f (i+1)=3*scaled y f i+2^date f i := by
    simp only [scaled,power,date,pow_add,mul_assoc,hy.step]
    ring
  rw [a,b]
  have t := Same.pow d
  constructor
  · intro h
    apply Same.cancel (a:=3) _ (by decide)
    unfold Same at h t ⊢
    push_cast at h t ⊢
    have u := dvd_sub h t
    convert u using 1
    ring
  intro h
  have u := h.mul 3
  unfold Same at u t ⊢
  push_cast at u t ⊢
  convert dvd_add u t using 1
  ring

theorem Same.date_eq (h : Same k (x 0) (y 0)) (hx : Marks x e) (hy : Marks y f)
    (i : ℕ) : min k (date e i)=min k (date f i) := by
  have p (n : ℕ) : Same k (scaled x e n) (scaled y f n) := by
    induction n with
    | zero => simpa [scaled,power,date] using h
    | succ n ih =>
      have d : min k (date e n)=min k (date f n) :=
        Same.truncate ih (odd_mark hx _) (odd_mark hy _)
      exact (transport hx hy d).mpr ih
  exact Same.truncate (p i) (odd_mark hx _) (odd_mark hy _)

theorem same_of_dates (hx : Marks x e) (hy : Marks y f)
    (h : ∀ i<k, min k (date e i)=min k (date f i)) : Same k (x 0) (y 0) := by
  have endpt : Same k (scaled x e k) (scaled y f k) := by
    unfold Same scaled power
    push_cast
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (hx.inc.id_le k)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (hy.inc.id_le k)) _)
  have prev (n : ℕ) (u : n≤k) : Same k (scaled x e (k-n)) (scaled y f (k-n)) := by
    induction n with
    | zero => exact endpt
    | succ n ih =>
      apply (transport hx hy (h _ (by omega))).mp
      rw [show k-(n+1)+1=k-n by omega]
      exact ih (by omega)
  simpa [scaled,power,date] using prev k le_rfl

def score (k : ℕ) (e : Seq) : ℕ := ∑ i ∈ Finset.range k, min k (date e i)

theorem cap (k : ℕ) (e : Seq) : score k e ≤ k*k := by
  calc
    _ ≤ ∑ _i ∈ Finset.range k, k := Finset.sum_le_sum (fun i _ => min_le_left _ _)
    _ = _ := by simp

theorem Same.score_eq (h : Same k (x 0) (y 0)) (hx : Marks x e) (hy : Marks y f) :
    score k e=score k f := Finset.sum_congr rfl (fun i _ => h.date_eq hx hy i)

theorem strict (hx : Marks x e) (hy : Marks y f)
    (le : ∀ i, date e i ≤ date f i) (diff : ¬Same k (x 0) (y 0)) :
    score k e < score k f := by
  have u : ∃ i<k, min k (date e i) ≠ min k (date f i) := by
    by_contra! v
    exact diff (same_of_dates hx hy v)
  obtain ⟨i,q,r⟩ := u
  exact Finset.sum_lt_sum (fun n _ => min_le_min le_rfl (le n))
    ⟨i,Finset.mem_range.mpr q,lt_of_le_of_ne (min_le_min le_rfl (le i)) r⟩

#print axioms Split.other
#print axioms Same.score_eq
#print axioms strict
#print axioms cap

end CollatzConjecture.HLClippedClock
