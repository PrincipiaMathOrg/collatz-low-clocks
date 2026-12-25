import Collatz.Ledger.HLRestartPrice

/-!
# Finite real solutions with periodic forcing

For every m-periodic forcing, solve R Uᵢ=R bᵢ+2^eᵢ Uᵢ₊₁ with finite
range. This property transports through every signed schedule. A
schedule with lags divisible by m gains the property at its roots.
-/

namespace CollatzConjecture.HLScopePeriodic

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice

abbrev Data := ℕ → ℝ

def Period (m : ℕ) (b : Data) := ∀ i, b (i+m)=b i

def Solves (R : ℝ) (e : Seq) (b : Data) : Prop :=
  ∃ U : Data, (Set.range U).Finite ∧ ∀ i, R * U i = R*b i + 2^e i * U (i+1)

def Holds (m : ℕ) (R : ℝ) (e : Seq) :=
  Bounded e ∧ ∀ b, Period m b → Solves R e b

def Aligned (m : ℕ) (p : Terms) := ∀ t ∈ p, m ∣ t.1

variable {x e : Seq} {m : ℕ} {R : ℝ} {b : Data} {p q : Terms} {d D : ℕ} {w : Seq}

theorem Period.add (u : Period m b) (i k : ℕ) (div : m ∣ k) : b (i+k)=b i := by
  obtain ⟨j,rfl⟩ := div
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,u,ih]

theorem Period.shift (u : Period m b) (k : ℕ) : Period m (fun i => b (i+k)) := by
  intro i
  dsimp only
  rw [show i+m+k=i+k+m by omega,u]

theorem Period.finite (u : Period m b) (pm : 0 < m) : (Set.range b).Finite := by
  apply (Set.finite_range (fun i : Fin m => b i.val)).subset
  rintro _ ⟨n,rfl⟩
  refine ⟨⟨n%m,Nat.mod_lt _ pm⟩,?_⟩
  have t := u.add (n%m) (m*(n/m)) (dvd_mul_right _ _)
  rw [Nat.mod_add_div] at t
  exact t.symm

theorem Period.back (u : Period m b) (pm : 0 < m) (k : ℕ) :
    ∃ b' : Data, Period m b' ∧ ∀ i, b' (i+k)=b i := by
  have hk : k ≤ m*k := Nat.le_mul_of_pos_left _ pm
  refine ⟨_,u.shift (m*k-k),fun i => ?_⟩
  rw [show i+k+(m*k-k)=i+m*k by omega]
  exact u.add i _ (dvd_mul_right _ _)

theorem Holds.tail (h : Holds m R e) (pm : 0 < m) (k : ℕ) :
    Holds m R (fun i => e (k+i)) := by
  obtain ⟨⟨M,w⟩,u⟩ := h
  refine ⟨⟨M,fun i => w (k+i)⟩,fun b t => ?_⟩
  obtain ⟨a,pa,v⟩ := t.back pm k
  obtain ⟨U,fin,eq⟩ := u a pa
  refine ⟨fun i => U (k+i),?_,fun i => ?_⟩
  · apply fin.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨k+n,rfl⟩
  have z := eq (k+i)
  rw [show a (k+i)=b i by rw [Nat.add_comm,v],Nat.add_assoc] at z
  exact z

theorem Holds.back (h : Holds m R e) (nz : R ≠ 0) (k : ℕ) :
    Holds m R (cons k e) := by
  obtain ⟨⟨M,w⟩,u⟩ := h
  refine ⟨⟨max k M,?_⟩,fun b t => ?_⟩
  · rintro (_|n)
    · exact le_max_left _ _
    exact (w n).trans (le_max_right _ _)
  obtain ⟨U,f,a⟩ := u _ (t.shift 1)
  let z := (R*b 0+2^k*U 0)/R
  let V : Data := fun n => match n with | 0 => z | j+1 => U j
  refine ⟨V,?_,?_⟩
  · apply (f.insert z).subset
    rintro _ ⟨(_|n),rfl⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (show U n ∈ Set.range U from ⟨n,rfl⟩)
  rintro (_|n)
  · change R*((R*b 0+2^k*U 0)/R)=R*b 0+2^k*U 0
    field_simp
  exact a n

private theorem next (e : Seq) (j i : ℕ) :
    span e j i * 2^e (i+j)=2^e i * span e j (i+1) := by
  unfold span
  rw [show i+1+j=i+j+1 by omega,date,date,pow_add,pow_add]
  field_simp

private theorem Holds.mix (h : Holds m R e) (pm : 0 < m) (u : Period m b) (p : Terms) :
    ∃ N : Data, (Set.range N).Finite ∧ ∀ i, R*N i =
      R*b i * HLScopeRange.mix e (fun _ => 1) p i + 2^e i * N (i+1) := by
  induction p with
  | nil => exact ⟨fun _ => 0,Set.finite_range_const,fun i => by simp [HLScopeRange.mix]⟩
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    obtain ⟨N,f,a⟩ := ih
    obtain ⟨b',v,t⟩ := u.back pm j
    obtain ⟨U,g,s⟩ := h.2 b' v
    refine ⟨_,combine (combine (finite_span h.1 j) (shifted g j)
      (fun w z => (c:ℝ)*w*z)) f (· + ·),fun i => ?_⟩
    simp only [HLScopeRange.mix,show i+1+j=i+j+1 by omega]
    have l := s (i+j)
    rw [t] at l
    linear_combination ((c:ℝ)*span e j i)*l + ((c:ℝ)*U (i+j+1))*next e j i + a i

private theorem from_num (s : Schedule x e p q d D w) (h : Bounded e)
    {N : Data} (n : (Set.range N).Finite)
    (a : ∀ i, R*N i = R*b i*den e p q i + 2^e i*N (i+1)) :
    Solves R (fun i => w (i+1)-w i) b := by
  refine ⟨fun i => N i / den e p q i,combine n (finite_den h p q) (· / ·),fun i => ?_⟩
  have e' := den_step s i
  have h0 := den_pos s i
  have h1 := den_pos s (i+1)
  dsimp only
  field_simp
  linear_combination den e p q (i+1) * a i - N (i+1) * e'

theorem transfer (s : Schedule x e p q d D w) (pm : 0 < m) (h : Holds m R e) :
    Holds m R (fun i => w (i+1)-w i) := by
  refine ⟨output_bounded s h.1,fun b u => ?_⟩
  obtain ⟨N,n,a⟩ := h.mix pm u p
  obtain ⟨M,t,c⟩ := h.mix pm u q
  apply from_num s h.1 (combine n t (· - ·))
  intro i
  unfold den
  linear_combination a i - c i

def test (pm : 0 < m) (R : ℝ) : Test where
  holds := Holds m R
  tail := fun h => Holds.tail h pm
  signed := fun s => transfer s pm

theorem stable (pm : 0 < m) (nz : R≠0) : Prefix (test pm R) :=
  fun h => Holds.back h nz

noncomputable def basis (R : ℝ) (e : Seq) (b : Data) : ℕ → Data
  | 0,_ => 0
  | j+1,i => R*(basis R e b j i - span e j i*b (i+j))

private theorem finite_basis (R : ℝ) (h : Bounded e) (u : Period m b)
    (pm : 0 < m) (j : ℕ) : (Set.range (basis R e b j)).Finite := by
  induction j with
  | zero => exact Set.finite_range_const
  | succ j ih =>
    exact combine ih (combine (finite_span h j) (shifted (u.finite pm) j) (· * ·))
      (fun x y => R*(x-y))

private theorem basis_step (R : ℝ) (e : Seq) (b : Data) (j i : ℕ) :
    R*basis R e b j i = R*(span e j i*b (i+j) - R^j*b i) +
      2^e i*basis R e b j (i+1) := by
  induction j with
  | zero => simp [span,basis]
  | succ j ih =>
    have a : span e (j+1) i = 2^e i*span e j (i+1) := by
      rw [← next]
      unfold span
      rw [← Nat.add_assoc,date,pow_add]
      ring
    rw [basis,basis,pow_succ,a,show i+1+j=i+(j+1) by omega]
    linear_combination R * ih

private theorem primitive (R : ℝ) (h : Bounded e) (u : Period m b) (pm : 0 < m)
    (p : Terms) (v : Aligned m p) :
    ∃ N : Data, (Set.range N).Finite ∧ ∀ i,
      R*N i=R*b i*(mix e (fun _ => 1) p i - HLScopeField.eval R p) + 2^e i*N (i+1) := by
  induction p with
  | nil => exact ⟨fun _ => 0,Set.finite_range_const,fun i => by simp [mix,HLScopeField.eval]⟩
  | cons t p ih =>
    obtain ⟨j,c⟩ := t
    obtain ⟨N,f,a⟩ := ih (fun _ w => v _ (List.mem_cons_of_mem _ w))
    have d : m ∣ j := v _ List.mem_cons_self
    refine ⟨_,combine (finite_basis R h u pm j) f
      (fun x y => (c:ℝ)*x+y),fun i => ?_⟩
    simp only [mix,HLScopeField.eval]
    have l := basis_step R e b j i
    rw [u.add i j d] at l
    linear_combination (c:ℝ)*l + a i

theorem entry (s : Schedule x e p q d D w) (h : Bounded e)
    (pm : 0 < m) (a : Aligned m p) (c : Aligned m q)
    (eq : HLScopeField.eval R p = HLScopeField.eval R q) :
    Holds m R (fun i => w (i+1)-w i) := by
  refine ⟨output_bounded s h,fun b u => ?_⟩
  obtain ⟨N,n,t⟩ := primitive R h u pm p a
  obtain ⟨M,f,v⟩ := primitive R h u pm q c
  apply from_num s h (combine n f (· - ·))
  intro i
  unfold den
  linear_combination t i - v i - R*b i*eq

#print axioms entry
#print axioms transfer
#print axioms stable

end CollatzConjecture.HLScopePeriodic
