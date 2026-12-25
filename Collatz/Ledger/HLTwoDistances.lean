import Collatz.Ledger.HLPriority

/-!
# Two distances between gaps of size two

Let 1 ≤ s < r ≤ 2s. The positions carrying 2 can be separated by either
distance in any order. A signed polynomial of degree r forces a finite
solution at 2. Its values between the 2s decode every choice of distance.
-/

namespace CollatzConjecture.HLTwoDistances

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority

variable {x e P : Seq} {s r : ℕ}

/-- P marks the 2s, starting at a 2. All intermediate gaps equal 1. -/
structure Code (e P : Seq) (s r : ℕ) : Prop where
  pos : 0 < s
  lt : s < r
  zero : P 0 = 0
  step : ∀ n, P (n+1) = P n+s ∨ P (n+1) = P n+r
  two : ∀ n, e (P n) = 2
  one : ∀ n i, P n < i → i < P (n+1) → e i = 1

theorem Code.inc (c : Code e P s r) : StrictMono P := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := c.pos
  have := c.lt
  have := c.step n
  omega

theorem Code.cover (c : Code e P s r) (i : ℕ) :
    ∃ n, P n ≤ i ∧ i < P (n+1) := by
  induction i with
  | zero => exact ⟨0,c.zero.le,lt_of_le_of_lt (Nat.zero_le (P 0)) (c.inc (by decide : 0 < 0+1))⟩
  | succ i ih =>
    obtain ⟨n,p,q⟩ := ih
    by_cases a : i+1 < P (n+1)
    · exact ⟨n,by omega,a⟩
    have t : P (n+1) < P (n+1+1) := c.inc (Nat.lt_succ_self (n+1))
    exact ⟨n+1,by omega,by omega⟩

theorem Code.binary (c : Code e P s r) (i : ℕ) : e i = 1 ∨ e i = 2 := by
  obtain ⟨n,p,q⟩ := c.cover i
  rcases p.eq_or_lt with a|a
  · exact Or.inr (a ▸ c.two n)
  exact Or.inl (c.one n i a q)

theorem Code.bounded (c : Code e P s r) : Bounded e :=
  ⟨2,fun i => by have := c.binary i; omega⟩

theorem Code.out (c : Code e P s r) (i : ℕ) :
    e i < e (i+r) + e (i+s) := by
  have := c.binary (i+r)
  have := c.binary (i+s)
  obtain ⟨n,p,q⟩ := c.cover i
  rcases p.eq_or_lt with a|a
  · have t := c.two (n+1)
    rcases c.step n with h|h <;> rw [h,a] at t <;> have := c.binary i <;> omega
  have := c.one n i a q
  omega

private theorem flat {i j : ℕ} (le : i ≤ j)
    (ones : ∀ k, i ≤ k → k < j → e k=1) :
    date e j + i = date e i + j := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    have := ih (fun k h g => ones k h (by omega))
    rw [date,ones j le (by omega)]
    omega

private theorem Code.window (c : Code e P s r) {i n a : ℕ}
    (p : i ≤ P n) (q : P n < i+a) (z : i+a ≤ P (n+1))
    (b : ∀ k, i ≤ k → k < P n → e k=1) :
    date e (i+a) = date e i+a+1 := by
  have l := flat p b
  have t := flat (show P n+1 ≤ i+a by omega)
    (fun k h g => c.one n k h (by omega))
  rw [date,c.two] at t
  omega

theorem Code.either (c : Code e P s r) (cap : r ≤ 2*s) (i : ℕ) :
    date e (i+r) = date e i+r+1 ∨ date e (i+s) = date e i+s+1 := by
  obtain ⟨n,p,q⟩ := c.cover i
  have := c.pos
  have := c.lt
  have := c.step n
  have := c.step (n+1)
  rcases p.eq_or_lt with a|a
  · exact Or.inr (c.window a.ge (by omega) (by omega) (fun _ _ _ => by omega))
  have b : ∀ k, i ≤ k → k < P (n+1) → e k=1 :=
    fun k h g => c.one n k (by omega) g
  by_cases h : P (n+1) < i+s
  · exact Or.inr (c.window q.le h (by omega) b)
  exact Or.inl (c.window q.le (by omega) (by omega) b)

def plus (r s : ℕ) : Terms := [(r,1),(s,2^(r-s))]
def minus (r : ℕ) : Terms := [(0,2^(r+1))]
def output (e : Seq) (r s i : ℕ) :=
  date e (i+r) + date e (i+s) - (date e i+s+1)

theorem Code.mono (c : Code e P s r) (cap : r ≤ 2*s) : StrictMono (output e r s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.out i
  have := c.either cap i
  have := c.lt
  unfold output
  rw [show i+1+r=i+r+1 by omega,show i+1+s=i+s+1 by omega,
    date,date,date]
  omega

theorem Code.powers (c : Code e P s r) (cap : r ≤ 2*s) (i : ℕ) :
    dot (plus r s) (power e) i = dot (minus r) (power e) i + 1*2^(output e r s i) := by
  simp only [plus,minus,power,dot,one_mul,add_zero]
  rw [← pow_add,← pow_add]
  have := c.lt
  unfold output
  rcases c.either cap i with h|h
  · rw [show date e (i+r)+(date e (i+s))-(date e i+s+1)=r-s+date e (i+s) by omega,
      show date e (i+r)=r+1+date e i by omega]
  rw [show date e (i+r)+date e (i+s)-(date e i+s+1)=date e (i+r) by omega,
    show r-s+date e (i+s)=r+1+date e i by omega,add_comm]

theorem Code.slope (c : Code e P s r) : leading (minus r) < leading (plus r s) := by
  simp only [plus,minus,leading,pow_zero,one_mul,mul_one,add_zero]
  have := c.lt
  have := c.pos
  have a : (2:ℕ)^r < 3^r := Nat.pow_lt_pow_left (by decide) (by omega)
  have b := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (by decide : (2:ℕ)<3) c.pos.ne') (by positivity : 0 < (2:ℕ)^(r-s))
  rw [← pow_add,Nat.sub_add_cancel c.lt.le] at b
  rw [pow_succ]
  omega

theorem Code.root (c : Code e P s r) :
    HLScopeField.eval (2:ℝ) (plus r s) = HLScopeField.eval (2:ℝ) (minus r) := by
  simp only [plus,minus,HLScopeField.eval,pow_zero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    one_mul,mul_one,add_zero]
  rw [← pow_add,Nat.sub_add_cancel c.lt.le,pow_succ]
  ring

theorem Code.schedule (c : Code e P s r) (cap : r ≤ 2*s) (hx : Marks x e) :
    Schedule x e (plus r s) (minus r) r 1 (output e r s) := by
  refine ⟨hx,?_,?_,c.slope,by decide,c.mono cap,c.powers cap,?_⟩
  · simp [Fits,plus,c.lt.le]
  · simp [Fits,minus]
  · simp [Nat.ModEq,Nat.mod_one]

#print axioms Code.either
#print axioms Code.root
#print axioms Code.schedule

private theorem collide {Z : ℕ → ℝ} (fin : (Set.range Z).Finite) :
    ∃ i j : ℕ, i < j ∧ Z i = Z j := by
  have := fin.to_subtype
  obtain ⟨i,j,n,r⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨Z k,k,rfl⟩ : Set.range Z))
  have e : Z i = Z j := congrArg Subtype.val r
  rcases lt_or_gt_of_ne n with q|q
  · exact ⟨i,j,q,e⟩
  · exact ⟨j,i,q,e.symm⟩

/-- A first disagreement would produce exact dyadic denominators tending
to infinity inside a fixed finite set of differences. -/
private theorem separate {Z : ℕ → ℝ} (fin : (Set.range Z).Finite)
    (digit : ∀ n, Z n = 2*Z (n+1) ∨ Z n = 1+2*Z (n+1))
    {i j : ℕ} (eq : Z i = Z j) : Z (i+1) = Z (j+1) := by
  by_contra bad
  let f (n : ℕ) := Z (i+1+n)-Z (j+1+n)
  have fr : (Set.range f).Finite := by
    apply (combine (HLScopeRange.shifted fin (i+1)) (HLScopeRange.shifted fin (j+1))
      (· - ·)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨n,by simp [f,Nat.add_comm]⟩
  have grow (n : ℕ) : ∃ a : ℤ, 2^(n+1) * f n = 2*(a:ℝ)+1 := by
    induction n with
    | zero =>
      simp only [f,add_zero]
      rcases digit i with p|p <;> rcases digit j with q|q
      · exact (bad (by linarith)).elim
      · exact ⟨0,by push_cast; linarith⟩
      · exact ⟨-1,by push_cast; linarith⟩
      · exact (bad (by linarith)).elim
    | succ n ih =>
      obtain ⟨a,t⟩ := ih
      have step : ∃ c : ℤ, 2*f (n+1) = f n + c := by
        simp only [f,← Nat.add_assoc]
        rcases digit (i+1+n) with p|p <;> rcases digit (j+1+n) with q|q
        · exact ⟨0,by push_cast; linarith⟩
        · exact ⟨1,by push_cast; linarith⟩
        · exact ⟨-1,by push_cast; linarith⟩
        · exact ⟨0,by push_cast; linarith⟩
      obtain ⟨c,h⟩ := step
      refine ⟨a+2^n*c,?_⟩
      push_cast
      simp only [pow_succ] at t ⊢
      linear_combination t + 2*(2:ℝ)^n*h
  obtain ⟨k,l,lt,u⟩ := collide fr
  obtain ⟨a,p⟩ := grow k
  obtain ⟨b,q⟩ := grow l
  let d := l-k-1
  rw [← u,show l+1=(d+1)+(k+1) by unfold d; omega,pow_add,mul_assoc,p] at q
  have v : (2:ℤ)^(d+1)*(2*a+1)=2*b+1 := by exact_mod_cast q
  rw [pow_succ'] at v
  rw [mul_assoc] at v
  omega

private theorem advance {U : ℕ → ℝ} (step : ∀ i, (2:ℝ)*U i=2+2^(e i)*U (i+1))
    {i j : ℕ} (le : i ≤ j) (ones : ∀ k, i ≤ k → k < j → e k=1) :
    U i + i = (j:ℝ)+U j := by
  induction j, le using Nat.le_induction with
  | base => ring
  | succ j le ih =>
    have a := ih (fun k h g => ones k h (by omega))
    have t := step j
    rw [ones j le (by omega),pow_one] at t
    push_cast
    linarith

private theorem Code.repeats (c : Code e P s r) (l : Light 2 e) :
    ∃ i j : ℕ, i < j ∧ ∀ n, P (i+n) + P j = P (j+n) + P i := by
  obtain ⟨_,U,fin,step⟩ := l
  let Z (n : ℕ) := (U (P n+1)+s)/((r:ℝ)-s)
  have fr : (Set.range Z).Finite := by
    apply (fin.image (fun x => (x+s)/((r:ℝ)-s))).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨_,⟨P n+1,rfl⟩,rfl⟩
  have diff : (0:ℝ)<(r:ℝ)-s := sub_pos.mpr (by exact_mod_cast c.lt)
  have recU (n : ℕ) :
      U (P n+1)+(P n:ℝ) = P (n+1)+2*U (P (n+1)+1) := by
    have a := advance step (show P n+1 ≤ P (n+1) from c.inc (Nat.lt_succ_self n))
      (fun k h g => c.one n k h g)
    have b := step (P (n+1))
    rw [c.two] at b
    push_cast at a
    linarith
  have d (n : ℕ) : Z n = 2*Z (n+1) ∨ Z n = 1+2*Z (n+1) := by
    have t := recU n
    rcases c.step n with h|h
    · left
      rw [h] at t
      push_cast at t
      unfold Z
      rw [h]
      field_simp
      linarith
    right
    rw [h] at t
    push_cast at t
    unfold Z
    rw [h]
    field_simp
    linarith
  obtain ⟨i,j,lt,eq⟩ := collide fr
  have same (n : ℕ) : U (P (i+n)+1) = U (P (j+n)+1) := by
    have v : Z (i+n) = Z (j+n) := by
      induction n with
      | zero => exact eq
      | succ n ih => exact separate fr d ih
    unfold Z at v
    field_simp at v
    linarith
  refine ⟨i,j,lt,fun n => ?_⟩
  induction n with
  | zero => exact Nat.add_comm _ _
  | succ n ih =>
    have p := recU (i+n)
    have q := recU (j+n)
    have t := same (n+1)
    rw [← Nat.add_assoc i n 1,← Nat.add_assoc j n 1] at t
    have a : (P (i+n+1):ℝ)+P (j+n)=P (j+n+1)+(P (i+n):ℝ) := by
      linarith only [p,q,same n,t]
    have b : P (i+n+1)+P (j+n)=P (j+n+1)+P (i+n) := by exact_mod_cast a
    rw [← Nat.add_assoc i n 1,← Nat.add_assoc j n 1]
    omega

/-- Decoding needs no bound on the ratio of the two distances. -/
theorem Code.heavy (c : Code e P s r) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    ¬ Light 2 e := by
  intro l
  obtain ⟨i,j,lt,h⟩ := c.repeats l
  apply (c.inc lt).ne
  apply HLScopeLift.distinct hx u
  intro n
  obtain ⟨k,a,b⟩ := c.cover (P i+n)
  have ge : i ≤ k := by
    by_contra! v
    have := c.inc.monotone (show k+1 ≤ i by omega)
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := h m
  have h1 := h (m+1)
  rw [← Nat.add_assoc i m 1,← Nat.add_assoc j m 1] at h1
  by_cases z : P i+n=P (i+m)
  · rw [z,show P j+n=P (j+m) by omega,c.two,c.two]
  rw [c.one (i+m) (P i+n) (by omega) b,c.one (j+m) (P j+n) (by omega) (by omega)]

theorem no_tail {L : List Test} (h : Compared L x e) (i : ℕ)
    (c : Code (fun n => e (i+n)) P s r) (cap : r ≤ 2*s) : False := by
  have hx := HLScopeCommon.shift h.marks i
  have u := HLScopeCommon.unb_shift h.marks h.escapes i
  exact c.heavy hx u (h.two i (c.schedule cap hx) c.bounded c.root)

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLPriority.Remaining L x e
  distances : ∀ i P s r, r ≤ 2*s → ¬ Code (fun n => e (i+n)) P s r

theorem reduce (L : List Test) {m : ℕ} (hp : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLPriority.reduce L hp hu
  exact ⟨x,e,h,fun i _ _ _ b c => no_tail h.first.compared i c b⟩

theorem noDivergentOrbit_iff (L : List Test) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLPriority.noDivergentOrbit_iff L).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce L hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms Code.heavy
#print axioms no_tail
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLTwoDistances
