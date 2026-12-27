import Mathlib
import Collatz.Community.Ledger.TaoMarkov

/-! # Path functionals of the paired walk

Generic tools on top of `TaoMarkov` for path events of the walk:
* `Vrec_horizon_add` : splitting the horizon at a deterministic time (Markov property);
* `Vrec_map` : lifting a program along a factor map of state spaces;
* `PE k F h` : the expectation of a functional `F` of the increment history over `k` fresh iid
  `pas`-increments (history stored newest first), with `PE_shift` (only the new increments
  matter), linearity, monotonicity, and finite union bounds.
These let probabilities of path events at random (stopping) times be written as finite sums of
deterministic-time splits. -/

namespace CollatzConjecture.TaoWalk

section gen
variable {σ : Type*} {nx : σ → ℕ → σ}

/-- **Markov property at a deterministic time.** -/
theorem Vrec_horizon_add (w : σ → ℕ → ℝ) (g : σ → ℝ) (k2 : ℕ) :
    ∀ k1 s, Vrec nx w g (k1 + k2) s = Vrec nx w (Vrec nx w g k2) k1 s := by
  intro k1
  induction k1 with
  | zero => intro s; simp [Vrec_zero]
  | succ k ih =>
    intro s
    rw [show k + 1 + k2 = (k + k2) + 1 by omega, Vrec_succ, Vrec_succ]
    simp_rw [ih]

/-- **Lifting along a factor map.** -/
theorem Vrec_map {τ : Type*} {nx' : τ → ℕ → τ} (f : τ → σ) (hf : ∀ t b, f (nx' t b) = nx (f t) b)
    (w : σ → ℕ → ℝ) (g : σ → ℝ) :
    ∀ k t, Vrec nx' (fun t b => w (f t) b) (fun t => g (f t)) k t = Vrec nx w g k (f t) := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih => intro t; simp only [Vrec_succ, ih, hf]

end gen

/-! ### Histories -/

/-- History transition: the new increment goes in front. -/
def nxH (h : List ℕ) (b : ℕ) : List ℕ := b :: h

/-- Expectation of a functional of the history after `k` more iid increments. -/
noncomputable def PE (k : ℕ) (F : List ℕ → ℝ) (h : List ℕ) : ℝ :=
  Vrec nxH (fun _ _ => 1) F k h

lemma PE_zero (F : List ℕ → ℝ) (h : List ℕ) : PE 0 F h = F h := rfl

lemma PE_succ (k : ℕ) (F : List ℕ → ℝ) (h : List ℕ) :
    PE (k + 1) F h = Ex (fun b => PE k F (b :: h)) := by
  simp only [PE, Vrec_succ, one_mul]; rfl

/-- Only the new increments matter. -/
theorem PE_shift : ∀ (k : ℕ) (F : List ℕ → ℝ) (h : List ℕ),
    PE k F h = PE k (fun l => F (l ++ h)) [] := by
  intro k
  induction k with
  | zero => intro F h; simp [PE_zero]
  | succ k ih =>
    intro F h
    rw [PE_succ, PE_succ]
    congr 1; funext b
    rw [ih, ih _ [b]]
    simp only [List.append_assoc, List.singleton_append]

/-- Markov property at a deterministic time. -/
theorem PE_add (k1 k2 : ℕ) (F : List ℕ → ℝ) (h : List ℕ) :
    PE (k1 + k2) F h = PE k1 (PE k2 F) h :=
  Vrec_horizon_add (nx := nxH) _ F k2 k1 h

lemma PE_nonneg {k : ℕ} {F : List ℕ → ℝ} (hF : ∀ h, 0 ≤ F h) (h : List ℕ) : 0 ≤ PE k F h :=
  Vrec_nonneg (fun _ _ => zero_le_one) hF k h

lemma PE_mono {k : ℕ} {F G : List ℕ → ℝ} {C : ℝ} (hF : ∀ h, |F h| ≤ C) (hG : ∀ h, |G h| ≤ C)
    (hFG : ∀ h, F h ≤ G h) (h : List ℕ) : PE k F h ≤ PE k G h :=
  Vrec_mono_g (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hF hG hFG k h

lemma PE_add_fun {k : ℕ} {F G : List ℕ → ℝ} {C : ℝ} (hF : ∀ h, |F h| ≤ C) (hG : ∀ h, |G h| ≤ C)
    (h : List ℕ) : PE k (fun h => F h + G h) h = PE k F h + PE k G h :=
  Vrec_add (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hF hG k h

lemma PE_smul (c : ℝ) (F : List ℕ → ℝ) (k : ℕ) (h : List ℕ) :
    PE k (fun h => c * F h) h = c * PE k F h := Vrec_smul _ F c k h

lemma PE_const (c : ℝ) : ∀ (k : ℕ) (h : List ℕ), PE k (fun _ => c) h = c := by
  intro k
  induction k with
  | zero => intro h; rfl
  | succ k ih => intro h; rw [PE_succ]; simp_rw [ih]; exact Ex_const c

lemma PE_abs_le {k : ℕ} {F : List ℕ → ℝ} {C : ℝ} (hF : ∀ h, |F h| ≤ C) (h : List ℕ) :
    |PE k F h| ≤ C := by
  have := Vrec_abs_le (nx := nxH) (w := fun _ _ => (1:ℝ)) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) hF k h
  rwa [one_pow, one_mul] at this

/-- Finite sums. -/
lemma PE_sum {ι : Type*} (s : Finset ι) {F : ι → List ℕ → ℝ} {C : ℝ}
    (hF : ∀ i h, |F i h| ≤ C) (k : ℕ) (h : List ℕ) :
    PE k (fun h => ∑ i ∈ s, F i h) h = ∑ i ∈ s, PE k (F i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PE_const 0 k h
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [PE_add_fun (C := C + s.card * C) (fun h => (hF a h).trans (by
      have := abs_nonneg (F a h); have : 0 ≤ C := (abs_nonneg _).trans (hF a h)
      nlinarith [(Nat.cast_nonneg s.card : (0:ℝ) ≤ s.card)])) (fun h => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hF i h).trans ?_
      have : 0 ≤ C := (abs_nonneg _).trans (hF a h)
      rw [Finset.sum_const, nsmul_eq_mul]; linarith), ih]

/-! ### The walk read off the history -/

/-- Position after the history `h` (newest first), started at `(x,y)`. -/
def pos (x y : ℤ) (h : List ℕ) : ℤ × ℤ := (x + h.length, y + (h.sum : ℕ))

lemma pos_cons (x y : ℤ) (b : ℕ) (h : List ℕ) :
    pos x y (b :: h) = ((pos x y h).1 + 1, (pos x y h).2 + b) := by
  simp only [pos, List.length_cons, List.sum_cons]; push_cast; ext <;> simp only <;> ring

/-- `Qrec` as a program on histories. -/
theorem Qrec_eq_hist (w : ℤ → ℤ → ℕ → ℝ) (g : ℤ → ℤ → ℝ) (k : ℕ) (x y : ℤ) :
    Qrec w g k x y = Vrec nxH (fun h b => w (pos x y h).1 (pos x y h).2 b)
      (fun h => g (pos x y h).1 (pos x y h).2) k [] := by
  rw [Qrec_eq_Vrec]
  have := Vrec_map (nx := fun p b => (p.1 + 1, p.2 + (b : ℤ))) (nx' := nxH) (pos x y)
    (fun t b => by simp only [nxH, pos_cons]) (fun p b => w p.1 p.2 b) (fun p => g p.1 p.2) k []
  rw [this]; simp [pos]

end CollatzConjecture.TaoWalk
