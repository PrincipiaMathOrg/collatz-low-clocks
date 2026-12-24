import Collatz.Ledger.HLScopeColumns
import Collatz.Ledger.OddMergerObstruction

/-!
# A height lower bound for freely varying long trains of isolated zeros

Any 7r consecutive runs of gᵢ ones followed by a zero, where the cumulative
number of ones over each window differs from 40s times its length by at
most s, require entrance 2x+1 > 2^(20rs) if 4r ≤ 2^s. For instance one
can choose gᵢ=40s+δᵢ₊₁-δᵢ with all δᵢ independently in [0,s].
-/

namespace CollatzConjecture.HLScopeTrains

open HLScopeColumns Function

def Run (x g : ℕ) : Prop :=
  AllOddShortcutPrefix g x ∧ Even (shortcutStep^[g] x)

def atRun (x : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => shortcutStep^[g i+1] (atRun x g i)

def Train (x : ℕ) (g : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, Run (atRun x g i) (g i)

def events (g : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => events g i j + g (i+j)

def Balanced (g : ℕ → ℕ) (n s : ℕ) : Prop :=
  ∀ i j, i+j ≤ n → 40*s*j ≤ events g i j + s ∧ events g i j ≤ 40*s*j + s

variable {x u v m i j n s r : ℕ} {g V : ℕ → ℕ}

theorem run_eq (h : Run x m) :
    2^(m+1) * (2 * shortcutStep^[m+1] x + 1) = 3^m * ((2*x+1)+1) := by
  have a := shortcutIterate_add_one_of_allOdd h.1
  have z : 2 * shortcutStep^[m+1] x = shortcutStep^[m] x := by
    have e := h.2
    rw [iterate_succ_apply',shortcutStep,ite_eq_left e]
    rw [Nat.even_iff] at e
    omega
  rw [z,pow_succ]
  linear_combination 2 * a

private theorem base_lower (hs : 0 < s) (lo : 39*s ≤ m) :
    2^(m+1)*2^(16*s) ≤ 3^m := by
  let t := 16*s+1
  have h : 2*t ≤ m := by unfold t; omega
  calc
    _ = (2^3)^t * 2^(m-2*t) := by
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      unfold t
      omega
    _ ≤ (3^2)^t * 3^(m-2*t) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_mul,← pow_add,Nat.add_sub_of_le h]

private theorem base_upper (hi : m ≤ 41*s) : 3^m ≤ 2^m*2^(25*s) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(41*s-m))
  calc
    _ ≤ 3^m*3^(41*s-m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = (3^41)^s := by rw [← pow_add,Nat.add_sub_of_le hi,pow_mul]
    _ ≤ (2^66)^s := Nat.pow_le_pow_left (by decide) _
    _ = _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      omega

theorem growth (hs : 0 < s) (lo : 39*s ≤ m) (hi : m ≤ 41*s)
    (p : 0 < u) (eq : 2^(m+1)*v = 3^m*(u+1)) :
    2^(16*s)*u ≤ v ∧ v ≤ 2^(25*s)*u := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(m+1))
    rw [eq,← mul_assoc]
    exact Nat.mul_le_mul (base_lower hs lo) (by omega)
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(m+1))
    rw [eq]
    calc
      _ ≤ 2^m*2^(25*s)*(2*u) := Nat.mul_le_mul (base_upper hi) (by omega)
      _ = _ := by rw [pow_succ]; ring

private theorem count_impossible (hs : 0 < s) (hr : 0 < r) (size : 4*r ≤ 2^s) :
    (4*r * 2^(16*s) * 3^(2*s))^(3*r) < (2^(16*s))^(4*r) := by
  have k : (4*r*3^(2*s))^3 < 2^(16*s) := by
    calc
      _ ≤ (2^s * 3^(2*s))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ size) _
      _ = (18^3)^s := by
        rw [pow_mul (3:ℕ),← mul_pow,← pow_mul, mul_comm s 3, pow_mul]
        norm_num
      _ < _ := by
        rw [pow_mul (2:ℕ) 16]
        exact Nat.pow_lt_pow_left (by decide) hs.ne'
  rw [pow_mul _ 3,pow_mul _ 4]
  apply Nat.pow_lt_pow_left _ hr.ne'
  rw [mul_right_comm, mul_pow, pow_succ' _ 3]
  exact Nat.mul_lt_mul_of_pos_right k (by positivity)

private theorem band_growth (b : Balanced g n s) (hi : i < n) :
    39*s ≤ g i ∧ g i ≤ 41*s := by
  have f := b i 1 hi
  simp only [events,Nat.add_zero,Nat.zero_add] at f
  omega

theorem column_bound (hs : 0 < s) (hr : 0 < r) (size : 4*r ≤ 2^s)
    (step : ∀ i < 7*r, 2^(g i+1) * V (i+1) = 3^g i * (V i+1))
    (pv : ∀ i, 0 < V i) (b : Balanced g (7*r) s) : 2^(20*r*s) < V 0 := by
  let X (i j : ℕ) := V (i+j)
  let A (j : ℕ) := 40*s*j-s
  have h : Rows (4*r) (3*r) X (events g) A (fun _ => 2*s) := by
    refine ⟨fun _ _ => rfl,?_,?_⟩
    · intro i hi j hj
      have := b i j (by omega)
      unfold A
      omega
    · intro i hi j hj
      exact ⟨g (i+j),rfl,step (i+j) (by omega)⟩
  have inc (i : ℕ) (hi : i < 7*r) :
      2^(16*s)*V i ≤ V (i+1) ∧ V (i+1) ≤ 2^(25*s)*V i :=
    growth hs (band_growth b hi).1 (band_growth b hi).2 (pv i) (step i hi)
  have upper (i : ℕ) (hi : i ≤ 7*r) : V i ≤ 2^(25*s*i)*V 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply (inc i (by omega)).2.trans
      rw [Nat.mul_succ,pow_add,mul_comm ((2:ℕ)^(25*s*i)),mul_assoc]
      exact Nat.mul_le_mul_left _ (ih (by omega))
  by_contra! small
  have sp : Spread (4*r) (2^(16*s)) (2^(3*r + A (3*r))) (fun i => X i 0) := by
    refine ⟨pv 0,fun i hi => (inc i (by omega)).1,?_⟩
    intro i hi
    change 2^(16*s)*V i ≤ _
    calc
      _ ≤ 2^(16*s) * (2^(25*s*i)*2^(20*r*s)) := Nat.mul_le_mul_left _
        ((upper i (by omega)).trans (Nat.mul_le_mul_left _ small))
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have v := Nat.mul_le_mul_left (25*s) (show i+1 ≤ 4*r from hi)
        have w : 40*s*(3*r) ≤ A (3*r) + s := by unfold A; omega
        nlinarith only [v,w, Nat.zero_le s,Nat.zero_le r]
  have stop := count_uniform h (by omega) sp (W:=2*s) (fun _ _ => le_rfl)
  exact (not_lt_of_ge stop) (count_impossible hs hr size)

theorem height (hs : 0 < s) (hr : 0 < r) (size : 4*r ≤ 2^s)
    (h : Train x g (7*r)) (b : Balanced g (7*r) s) : 2^(20*r*s) < 2*x+1 :=
  column_bound (V:=fun i => 2 * atRun x g i + 1) hs hr size
    (fun i hi => run_eq (h i hi)) (fun _ => Nat.succ_pos _) b

theorem free (δ : ℕ → ℕ) (bound : ∀ i, δ i ≤ s)
    (jump : ∀ i < n, g i + δ i = 40*s + δ (i+1)) : Balanced g n s := by
  have seq (i j : ℕ) (h : i+j ≤ n) : events g i j + δ i = 40*s*j + δ (i+j) := by
    induction j with
    | zero => simp [events]
    | succ j ih =>
      rw [events,Nat.mul_succ,← Nat.add_assoc i j 1]
      have := ih (by omega)
      have := jump (i+j) (by omega)
      omega
  intro i j h
  have := seq i j h
  have := bound i
  have := bound (i+j)
  omega

private theorem centered (m t : ℕ) :
    2^t * (shortcutStep^[t] m + 1) ≤ 3^t * (m+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h (y : ℕ) : 2*(shortcutStep y+1) ≤ 3*(y+1) := by
      unfold shortcutStep
      split <;> omega
    rw [iterate_succ_apply',pow_succ,pow_succ',mul_assoc,mul_assoc (3:ℕ)]
    apply (Nat.mul_le_mul_left _ (h _)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ih

theorem no_early {t : ℕ} (hs : 0 < s) (hr : 0 < r) (size : 4*r ≤ 2^s)
    (time : t ≤ 30*r*s) (small : 2*(m+1) ≤ 2^(2*r*s))
    (h : Train (shortcutStep^[t] m) g (7*r)) (b : Balanced g (7*r) s) : False := by
  have p : 3^t ≤ 2^t * 2^(18*r*s) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(30*r*s-t))
    calc
      _ ≤ 3^t*3^(30*r*s-t) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = (3^30)^(r*s) := by rw [← pow_add,Nat.add_sub_of_le time,mul_assoc,pow_mul]
      _ ≤ (2^48)^(r*s) := Nat.pow_le_pow_left (by decide) _
      _ = _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        congr 1
        rw [← mul_assoc,show 48*r*s = 30*r*s+18*r*s by ring]
        omega
  have cap : 2^t * (2*shortcutStep^[t] m+1) ≤ 2^t*2^(20*r*s) := by
    calc
      _ ≤ 2 * (2^t * (shortcutStep^[t] m+1)) := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 * (3^t*(m+1)) := Nat.mul_le_mul_left _ (centered m t)
      _ = 3^t * (2*(m+1)) := by ring
      _ ≤ (2^t * 2^(18*r*s)) * 2^(2*r*s) := Nat.mul_le_mul p small
      _ = _ := by rw [mul_assoc,← pow_add,show 18*r*s+2*r*s=20*r*s by ring]
  exact not_lt_of_ge (Nat.le_of_mul_le_mul_left cap (by positivity)) (height hs hr size h b)

#print axioms no_early
#print axioms run_eq
#print axioms column_bound
#print axioms height
#print axioms free

end CollatzConjecture.HLScopeTrains
