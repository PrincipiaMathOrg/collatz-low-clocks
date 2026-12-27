import Collatz.Ledger.HLScopeRange

/-!
# Signed schedules and finite-range solutions over characteristic-zero fields

A schedule transports existing solutions. At any root of its signed
polynomial it produces a solution without any input solution. This
formalizes the entry argument of n-9adfed2453 by an explicit recurrence
for the polynomial quotient.
-/

namespace CollatzConjecture.HLScopeField

open HLScopeFilter HLScopeLagScore
open HLScopeRange (Bounded combine shifted output_bounded)

variable {F : Type} [Field F] [CharZero F]

set_option linter.unusedSectionVars false

def Solution (R : F) (e : ℕ → ℕ) : Prop :=
  ∃ U : ℕ → F, (Set.range U).Finite ∧ ∀ i, R * U i = R + 2^(e i) * U (i+1)

def Light (R : F) (e : ℕ → ℕ) : Prop := Bounded e ∧ Solution R e

variable {R : F} {x e : ℕ → ℕ} {U : ℕ → F}

theorem pow_range (h : Bounded e) : (Set.range (fun i => (2:F)^(e i))).Finite := by
  apply (h.finite.image (fun n => (2:F)^n)).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨e i,⟨i,rfl⟩,rfl⟩

noncomputable def span (e : ℕ → ℕ) (j i : ℕ) : F :=
  2^date e (i+j) / 2^date e i

private theorem span_succ (e : ℕ → ℕ) (j i : ℕ) :
    span (F:=F) e (j+1) i = span (F:=F) e j i * 2^e (i+j) := by
  unfold span
  rw [← Nat.add_assoc,date,pow_add]
  ring

private theorem span_next (e : ℕ → ℕ) (j i : ℕ) :
    span (F:=F) e j i * 2^e (i+j) = 2^e i * span (F:=F) e j (i+1) := by
  unfold span
  rw [show i+1+j=i+j+1 by omega,date,date,pow_add,pow_add]
  field_simp

theorem finite_span (h : Bounded e) (j : ℕ) : (Set.range (span (F:=F) e j)).Finite := by
  induction j with
  | zero =>
    have v : span (F:=F) e 0 = fun _ => 1 := by
      ext i
      simp [span]
    rw [v]
    exact Set.finite_range_const
  | succ j ih =>
    rw [show span (F:=F) e (j+1) = fun i => span (F:=F) e j i * 2^e (i+j) from funext (span_succ e j)]
    exact combine ih (shifted (pow_range (F:=F) h) j) (· * ·)

noncomputable def mix (e : ℕ → ℕ) (U : ℕ → F) : Terms → ℕ → F
  | [],_ => 0
  | (j,c)::s,i => (c:F)*span (F:=F) e j i*U (i+j) + mix e U s i

theorem finite_mix (h : Bounded e) (a : (Set.range U).Finite) (p : Terms) :
    (Set.range (mix e U p)).Finite := by
  induction p with
  | nil => exact Set.finite_range_const
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    exact combine (combine (finite_span h j) (shifted a j)
      (fun s v => (c:F)*s*v)) ih (· + ·)

private theorem mix_one (e : ℕ → ℕ) (p : Terms) (i : ℕ) :
    (2:F)^date e i * mix e (fun _ => (1:F)) p i = dot p (power e) i := by
  induction p with
  | nil => simp [mix,dot]
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    rw [mix,dot,mul_add,ih]
    simp only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,span]
    field_simp

private theorem mix_solution (a : ∀ i, R * U i = R + 2^(e i) * U (i+1))
    (p : Terms) (i : ℕ) :
    R * mix e U p i = R * mix e (fun _ => (1:F)) p i + 2^e i * mix e U p (i+1) := by
  induction p with
  | nil => simp [mix]
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    rw [mix,mix,mix,show i+1+j=i+j+1 by omega]
    have b := a (i+j)
    have v := span_next (F:=F) e j i
    linear_combination ((c:F)*span (F:=F) e j i)*b + ((c:F)*U (i+j+1))*v + ih

variable {p q : Terms} {d D : ℕ} {w : ℕ → ℕ}

noncomputable def den (e : ℕ → ℕ) (p q : Terms) (i : ℕ) :=
  mix e (fun _ => (1:F)) p i - mix e (fun _ => (1:F)) q i

theorem finite_den (h : Bounded e) (p q : Terms) :
    (Set.range (den (F:=F) e p q)).Finite :=
  combine (finite_mix h (Set.finite_range_const (c:=(1:F))) p)
    (finite_mix h (Set.finite_range_const (c:=(1:F))) q) (· - ·)

variable (s : Schedule x e p q d D w)
include s

theorem den_eq (i : ℕ) :
    (2:F)^date e i * den (F:=F) e p q i = (D:F)*2^w i := by
  rw [den,mul_sub,mix_one,mix_one,s.dates]
  push_cast
  ring

theorem den_ne (i : ℕ) : den (F:=F) e p q i ≠ 0 := by
  have hd : D ≠ 0 := by
    intro bad
    have z := s.oddD
    rw [bad] at z
    exact (by decide : ¬Nat.Coprime 0 2) z
  intro v
  have p := den_eq (F:=F) s i
  rw [v,mul_zero] at p
  exact (mul_ne_zero (by exact_mod_cast hd : (D:F) ≠ 0)
    (pow_ne_zero _ (by norm_num : (2:F) ≠ 0))) p.symm

theorem den_step (i : ℕ) :
    (2:F)^(w (i+1)-w i) * den (F:=F) e p q i = 2^e i * den (F:=F) e p q (i+1) := by
  apply mul_left_cancel₀ (pow_ne_zero (date e i) (by norm_num : (2:F) ≠ 0))
  rw [← mul_assoc,mul_comm ((2:F)^date e i),mul_assoc,den_eq s,
    ← mul_assoc ((2:F)^date e i),← pow_add,← date,den_eq s]
  rw [show w (i+1) = w (i+1) - w i + w i from
    (Nat.sub_add_cancel (s.inc (Nat.lt_succ_self i)).le).symm]
  rw [Nat.add_sub_cancel,pow_add]
  ring

theorem from_numerator (h : Bounded e) {N : ℕ → F} (n : (Set.range N).Finite)
    (a : ∀ i, R * N i = R * den (F:=F) e p q i + 2^e i * N (i+1)) :
    Light R (fun i => w (i+1)-w i) := by
  refine ⟨output_bounded s h,fun i => N i / den (F:=F) e p q i,
    combine n (finite_den h p q) (· / ·),fun i => ?_⟩
  have e' := den_step (F:=F) s i
  have h0 := den_ne (F:=F) s i
  have h1 := den_ne (F:=F) s (i+1)
  dsimp only
  field_simp
  linear_combination den (F:=F) e p q (i+1) * a i - N (i+1) * e'

theorem transfer (u : Light R e) : Light R (fun i => w (i+1)-w i) := by
  obtain ⟨h,U,v,a⟩ := u
  let N (i : ℕ) := mix e U p i - mix e U q i
  have n : (Set.range N).Finite := combine (finite_mix h v p) (finite_mix h v q) (· - ·)
  refine from_numerator s h n (fun i => ?_)
  unfold N den
  linear_combination mix_solution a p i - mix_solution a q i

omit s

noncomputable def eval (R : F) : Terms → F
  | [] => 0
  | (j,c)::p => (c:F)*R^j + eval R p

noncomputable def basis (R : F) (e : ℕ → ℕ) : ℕ → ℕ → F
  | 0,_ => 0
  | j+1,i => R*(basis R e j i - span (F:=F) e j i)

noncomputable def primitive (R : F) (e : ℕ → ℕ) : Terms → ℕ → F
  | [],_ => 0
  | (j,c)::p,i => (c:F)*basis R e j i + primitive R e p i

private theorem finite_basis (R : F) (h : Bounded e) (j : ℕ) :
    (Set.range (basis R e j)).Finite := by
  induction j with
  | zero => exact Set.finite_range_const
  | succ j ih => exact combine ih (finite_span (F:=F) h j) (fun z t => R*(z-t))

private theorem finite_primitive (R : F) (h : Bounded e) (p : Terms) :
    (Set.range (primitive R e p)).Finite := by
  induction p with
  | nil => exact Set.finite_range_const
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    exact combine (finite_basis R h j) ih (fun z t => (c:F)*z+t)

private theorem basis_step (R : F) (e : ℕ → ℕ) (j i : ℕ) :
    R * basis R e j i = R * (span (F:=F) e j i - R^j) + 2^e i * basis R e j (i+1) := by
  induction j with
  | zero => simp [span,basis]
  | succ j ih =>
    rw [basis,basis,span_succ,span_next,pow_succ]
    linear_combination R * ih

private theorem primitive_step (R : F) (e : ℕ → ℕ) (p : Terms) (i : ℕ) :
    R * primitive R e p i =
      R * (mix e (fun _ => (1:F)) p i - eval R p) + 2^e i * primitive R e p (i+1) := by
  induction p with
  | nil => simp [primitive,mix,eval]
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    rw [primitive,primitive,mix,eval]
    linear_combination (c:F) * basis_step R e j i + ih

include s in
theorem entry (h : Bounded e) (eq : eval R p = eval R q) :
    Light R (fun i => w (i+1)-w i) := by
  let N (i : ℕ) := primitive R e p i - primitive R e q i
  have n : (Set.range N).Finite :=
    combine (finite_primitive R h p) (finite_primitive R h q) (· - ·)
  refine from_numerator s h n (fun i => ?_)
  unfold N den
  linear_combination primitive_step R e p i - primitive_step R e q i - R * eq

theorem real_iff {r : ℝ} : Light r e ↔ HLScopeRange.Light r e := Iff.rfl

#print axioms real_iff
#print axioms den_ne
#print axioms from_numerator
#print axioms transfer
#print axioms entry

end CollatzConjecture.HLScopeField
