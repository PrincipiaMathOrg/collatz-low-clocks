import Collatz.Ledger.HLScopeLagScore

/-!
# Finite-range solutions under all signed schedules

Formalizes the linear comparison suggested by Matthew Hart. For every
real R, the class is closed under any schedule of integer coefficients
with a common odd denominator. The bound on the output gaps follows
from that on the input alone.
-/

namespace CollatzConjecture.HLScopeRange

open HLScopeFilter HLScopeLagScore

def Bounded (e : ℕ → ℕ) : Prop := ∃ B : ℕ, ∀ i, e i ≤ B

def Solution (R : ℝ) (e : ℕ → ℕ) : Prop :=
  ∃ U : ℕ → ℝ, (Set.range U).Finite ∧ ∀ i, R * U i = R + 2^(e i) * U (i+1)

def Light (R : ℝ) (e : ℕ → ℕ) : Prop := Bounded e ∧ Solution R e

variable {R : ℝ} {x e : ℕ → ℕ} {U : ℕ → ℝ}

theorem combine {α β γ : Type} {f : ℕ → α} {g : ℕ → β}
    (hf : (Set.range f).Finite) (hg : (Set.range g).Finite) (op : α → β → γ) :
    (Set.range (fun i => op (f i) (g i))).Finite := by
  have := hf.to_subtype
  have := hg.to_subtype
  apply (Set.finite_range (fun s : Set.range f × Set.range g => op s.1.val s.2.val)).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨(⟨f i,i,rfl⟩,⟨g i,i,rfl⟩),rfl⟩

theorem shifted {α : Type} {f : ℕ → α} (hf : (Set.range f).Finite) (j : ℕ) :
    (Set.range (fun i => f (i+j))).Finite := by
  apply hf.subset
  rintro _ ⟨i,rfl⟩
  exact ⟨i+j,rfl⟩

theorem Bounded.finite (h : Bounded e) : (Set.range e).Finite := by
  obtain ⟨B,b⟩ := h
  apply (Set.finite_Iic B).subset
  rintro _ ⟨i,rfl⟩
  exact b i

theorem Bounded.pow (h : Bounded e) : (Set.range (fun i => (2:ℝ)^(e i))).Finite := by
  apply (h.finite.image (fun n => (2:ℝ)^n)).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨e i,⟨i,rfl⟩,rfl⟩

theorem bounded_of_pow (h : (Set.range (fun i => (2:ℝ)^(e i))).Finite) : Bounded e := by
  have g : (Set.range e).Finite := by
    apply Set.Finite.of_finite_image (f := fun n => (2:ℝ)^n) _ (pow_right_injective₀
      (by norm_num : (0:ℝ) < 2) (by norm_num)).injOn
    apply h.subset
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  obtain ⟨B,b⟩ := g.bddAbove
  exact ⟨B,fun i => b ⟨i,rfl⟩⟩

noncomputable def span (e : ℕ → ℕ) (j i : ℕ) : ℝ :=
  2^date e (i+j) / 2^date e i

private theorem span_succ (e : ℕ → ℕ) (j i : ℕ) :
    span e (j+1) i = span e j i * 2^e (i+j) := by
  unfold span
  rw [← Nat.add_assoc,date,pow_add]
  ring

private theorem span_next (e : ℕ → ℕ) (j i : ℕ) :
    span e j i * 2^e (i+j) = 2^e i * span e j (i+1) := by
  unfold span
  rw [show i+1+j=i+j+1 by omega,date,date,pow_add,pow_add]
  field_simp

theorem finite_span (h : Bounded e) (j : ℕ) : (Set.range (span e j)).Finite := by
  induction j with
  | zero =>
    have v : span e 0 = fun _ => 1 := by
      ext i
      simp [span]
    rw [v]
    exact Set.finite_range_const
  | succ j ih =>
    rw [show span e (j+1) = fun i => span e j i * 2^e (i+j) from funext (span_succ e j)]
    exact combine ih (shifted h.pow j) (· * ·)

noncomputable def mix (e : ℕ → ℕ) (U : ℕ → ℝ) : Terms → ℕ → ℝ
  | [],_ => 0
  | (j,c)::s,i => (c:ℝ)*span e j i*U (i+j) + mix e U s i

theorem finite_mix (h : Bounded e) (a : (Set.range U).Finite) (p : Terms) :
    (Set.range (mix e U p)).Finite := by
  induction p with
  | nil => exact Set.finite_range_const
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    exact combine (combine (finite_span h j) (shifted a j)
      (fun s v => (c:ℝ)*s*v)) ih (· + ·)

private theorem mix_one (e : ℕ → ℕ) (p : Terms) (i : ℕ) :
    (2:ℝ)^date e i * mix e (fun _ => 1) p i = dot p (power e) i := by
  induction p with
  | nil => simp [mix,dot]
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    rw [mix,dot,mul_add,ih]
    simp only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,span]
    field_simp

private theorem mix_solution (a : ∀ i, R * U i = R + 2^(e i) * U (i+1))
    (p : Terms) (i : ℕ) :
    R * mix e U p i = R * mix e (fun _ => 1) p i + 2^e i * mix e U p (i+1) := by
  induction p with
  | nil => simp [mix]
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    rw [mix,mix,mix,show i+1+j=i+j+1 by omega]
    have b := a (i+j)
    have v := span_next e j i
    linear_combination ((c:ℝ)*span e j i)*b + ((c:ℝ)*U (i+j+1))*v + ih

variable {p q : Terms} {d D : ℕ} {w : ℕ → ℕ}

noncomputable def den (e : ℕ → ℕ) (p q : Terms) (i : ℕ) :=
  mix e (fun _ => 1) p i - mix e (fun _ => 1) q i

theorem finite_den (h : Bounded e) (p q : Terms) :
    (Set.range (den e p q)).Finite :=
  combine (finite_mix h Set.finite_range_const p)
    (finite_mix h Set.finite_range_const q) (· - ·)

variable (s : Schedule x e p q d D w)
include s

theorem den_eq (i : ℕ) :
    (2:ℝ)^date e i * den e p q i = (D:ℝ)*2^w i := by
  rw [den,mul_sub,mix_one,mix_one,s.dates]
  push_cast
  ring

theorem den_pos (i : ℕ) : 0 < den e p q i := by
  have hd : 0 < D := by
    by_contra! bad
    have z := s.oddD
    rw [show D=0 by omega] at z
    exact (by decide : ¬Nat.Coprime 0 2) z
  have h : 0 < (2:ℝ)^date e i * den e p q i := by
    rw [den_eq s]
    positivity
  exact pos_of_mul_pos_right h (by positivity)

theorem den_step (i : ℕ) :
    (2:ℝ)^(w (i+1)-w i) * den e p q i = 2^e i * den e p q (i+1) := by
  apply mul_left_cancel₀ (show (2:ℝ)^date e i ≠ 0 by positivity)
  rw [← mul_assoc,mul_comm ((2:ℝ)^date e i),mul_assoc,den_eq s,
    ← mul_assoc ((2:ℝ)^date e i),← pow_add,← date,den_eq s]
  rw [show w (i+1) = w (i+1) - w i + w i from
    (Nat.sub_add_cancel (s.inc (Nat.lt_succ_self i)).le).symm]
  rw [Nat.add_sub_cancel,pow_add]
  ring

theorem output_bounded (h : Bounded e) : Bounded (fun i => w (i+1)-w i) := by
  apply bounded_of_pow
  have b := finite_den h p q
  have eq : (fun i => (2:ℝ)^(w (i+1)-w i)) =
      fun i => (2:ℝ)^e i * den e p q (i+1) / den e p q i := by
    ext i
    exact (eq_div_iff (den_pos s i).ne').mpr (den_step s i)
  rw [eq]
  exact combine (combine h.pow (shifted b 1) (· * ·)) b (· / ·)

theorem transfer (u : Light R e) : Light R (fun i => w (i+1)-w i) := by
  obtain ⟨h,U,v,a⟩ := u
  let N (i : ℕ) := mix e U p i - mix e U q i
  have n : (Set.range N).Finite := combine (finite_mix h v p) (finite_mix h v q) (· - ·)
  refine ⟨output_bounded s h,fun i => N i / den e p q i,
    combine n (finite_den h p q) (· / ·),fun i => ?_⟩
  have z : R * N i = R * den e p q i + 2^e i * N (i+1) := by
    unfold N den
    linear_combination mix_solution a p i - mix_solution a q i
  have e' := den_step s i
  have h0 := den_pos s i
  have h1 := den_pos s (i+1)
  dsimp only
  field_simp
  linear_combination den e p q (i+1) * z - N (i+1) * e'

#print axioms den_eq
#print axioms den_step
#print axioms output_bounded
#print axioms transfer

end CollatzConjecture.HLScopeRange
