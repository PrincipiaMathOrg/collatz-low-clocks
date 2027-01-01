import Collatz.Ledger.HLScopeThin

/-!
# Local residues of unbounded integer combinations of the two dates

A clock is a linear combination of the step and odd dates, unbounded
above, whose residue is read from a finite forward block on a suffix.
Every clock of a signed output pulls back with unchanged coefficients.
-/

namespace CollatzConjecture.HLScopeClock

open HLPriority HLScopeFilter HLScopeLagScore HLRestartPrice HLScopeFactors
open HLScopeAdaptive (Drift drift_shift drift_signed bounded_cons)
open HLScopeRange (Bounded)

variable {e f x w : Seq} {m k C n i j : ℕ}

def height (e : Seq) (m k i : ℕ) : ℤ :=
  (m:ℤ)*i-k*((date e i:ℤ)-i)

def High (e : Seq) (m k : ℕ) : Prop := ∀ a : ℤ, ∃ i, a ≤ height e m k i

def Local (e : Seq) (m k C n : ℕ) : Prop :=
  ∃ N, ∀ i j, N ≤ i → N ≤ j → read e n i=read e n j →
    (C:ℤ) ∣ height e m k i-height e m k j

def Clock (e : Seq) (m k C : ℕ) := High e m k ∧ ∃ n, Local e m k C n

theorem High.move (h : High f m k) (d : Drift e f) : High e m k := by
  obtain ⟨B,b⟩ := d
  intro a
  obtain ⟨i,p⟩ := h (a+k*B)
  have t : (date e i:ℤ) ≤ date f i + (B:ℤ) := by exact_mod_cast (b i).1
  refine ⟨i,?_⟩
  unfold height at *
  linarith only [p,mul_le_mul_of_nonneg_left t (Int.natCast_nonneg k)]

theorem height_shift (e : Seq) (m k t i : ℕ) :
    height e m k (t+i)=height e m k t+height (fun n => e (t+n)) m k i := by
  have d : date e (t+i)=date e t+date (fun n => e (t+n)) i := by
    induction i with
    | zero => simp [date]
    | succ i ih => rw [← Nat.add_assoc,date,ih,date,Nat.add_assoc]
  unfold height
  rw [d]
  push_cast
  ring

theorem Clock.tail (b : Bounded e) (h : Clock e m k C) (t : ℕ) :
    Clock (fun i => e (t+i)) m k C := by
  obtain ⟨a,n,N,S⟩ := h
  refine ⟨a.move (drift_shift b t).symm,n,N,fun i j pi pj u => ?_⟩
  have v : read e n (t+i)=read e n (t+j) := by
    apply agree
    intro l r
    rw [Nat.add_assoc,Nat.add_assoc]
    exact get u l r
  have w := S _ _ (by omega) (by omega) v
  rwa [height_shift,height_shift,add_sub_add_left_eq_sub] at w

theorem Clock.unshift (b : Bounded e) (t : ℕ)
    (h : Clock (fun i => e (t+i)) m k C) : Clock e m k C := by
  obtain ⟨a,n,N,S⟩ := h
  refine ⟨a.move (drift_shift b t),n,t+N,fun i j pi pj u => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ j by omega)
  rw [height_shift,height_shift,add_sub_add_left_eq_sub]
  apply S _ _ (by omega) (by omega)
  apply agree
  intro l r
  have q := get u l r
  rwa [Nat.add_assoc,Nat.add_assoc] at q

theorem shift_out (h : StrictMono w) (i : ℕ) : w i=date (out w) i+w 0 := by
  induction i with
  | zero => simp [date]
  | succ i ih =>
    rw [date,out]
    have : w i < w (i+1) := h (Nat.lt_succ_self i)
    omega

theorem Clock.unsign {p q : Terms} {d D : ℕ} (b : Bounded e)
    (s : Schedule x e p q d D w) (h : Clock (out w) m k C) : Clock e m k C := by
  obtain ⟨v,c,S,t⟩ := rule s
  obtain ⟨a,n,N,H⟩ := h
  refine ⟨a.move (drift_signed s b),n+v,N,fun i j pi pj u => ?_⟩
  have z := H i j pi pj (t.predict u)
  have y := t.apply (i:=i) (j:=j) 0 (fun l r => axis_eq u _ (by omega))
  have nz : (D:ℤ) ≠ 0 := by exact_mod_cast t.pos
  have l : w (i+0)+date e j=w (j+0)+date e i :=
    (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective (mul_left_cancel₀ nz y)
  rw [Nat.add_zero,Nat.add_zero,shift_out t.rise i,shift_out t.rise j] at l
  have p : (date (out w) i:ℤ)+date e j=date (out w) j+(date e i:ℤ) := by omega
  have eq : height e m k i-height e m k j=
      height (out w) m k i-height (out w) m k j := by
    unfold height
    linear_combination (k:ℤ)*p
  rwa [eq]

def deny (m k C : ℕ) : Test where
  holds e := Bounded e ∧ ¬ Clock e m k C
  tail := by
    rintro e ⟨b,d⟩ t
    refine ⟨?_,fun c => d (c.unshift b t)⟩
    obtain ⟨B,a⟩ := b
    exact ⟨B,fun i => a (t+i)⟩
  signed := fun s h =>
    ⟨HLScopeRange.output_bounded s h.1,fun c => h.2 (c.unsign h.1 s)⟩

theorem stable (m k C : ℕ) : HLRestartPrice.Prefix (deny m k C) := by
  rintro e ⟨b,d⟩ t
  have p := bounded_cons b t
  refine ⟨p,fun h => d ?_⟩
  have q := Clock.tail p h 1
  simpa only [Nat.add_comm 1,HLRestartPrice.cons] using q

theorem Clock.pull (h : Clock f m k C) (p : HLAllPrimes.Preserve e f)
    (b : Bounded e) : Clock e m k C := by
  by_contra a
  exact (p (deny m k C) (stable m k C) ⟨b,a⟩).2 h

#print axioms Clock.unsign
#print axioms stable
#print axioms Clock.pull

end CollatzConjecture.HLScopeClock
