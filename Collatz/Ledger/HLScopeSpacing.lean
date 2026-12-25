import Collatz.Ledger.HLScopePadic

/-!
# Two distances to the d-th successor, d ≥ 2

If every d-th successor among positions carrying gap 2 lies at distance
s or r, and consecutive spacings are at least r−s, each starting position
has exactly d such positions in its length s or length r window. This
gives a visitor at a root of one shared transported 2-adic test whenever
r−s is odd. No finite menu of d, r, s is needed.
-/

namespace CollatzConjecture.HLScopeSpacing

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLScopePadic

variable {x e P : Seq} {d s r : ℕ}

/-- P enumerates the positions of gap 2. No other gap exceeds 1. -/
structure Code (e P : Seq) (d s r : ℕ) : Prop where
  len : 2 ≤ d
  lt : s < r
  odd : Odd (r-s)
  zero : P 0=0
  sep : ∀ n, P n + (r-s) ≤ P (n+1)
  step : ∀ n, P (n+d) = P n+s ∨ P (n+d) = P n+r
  two : ∀ n, e (P n) = 2
  one : ∀ n i, P n < i → i < P (n+1) → e i = 1

theorem Code.inc (c : Code e P d s r) : StrictMono P := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := c.sep n
  have := c.lt
  omega

theorem Code.cover (c : Code e P d s r) (i : ℕ) :
    ∃ n, P n ≤ i ∧ i < P (n+1) := by
  induction i with
  | zero => exact ⟨0,c.zero.le,lt_of_le_of_lt (Nat.zero_le (P 0)) (c.inc (by decide : 0 < 0+1))⟩
  | succ i ih =>
    obtain ⟨n,p,q⟩ := ih
    by_cases a : i+1 < P (n+1)
    · exact ⟨n,by omega,a⟩
    have t : P (n+1) < P (n+1+1) := c.inc (Nat.lt_succ_self (n+1))
    exact ⟨n+1,by omega,by omega⟩

theorem Code.binary (c : Code e P d s r) (i : ℕ) : e i=1 ∨ e i=2 := by
  obtain ⟨n,p,q⟩ := c.cover i
  rcases p.eq_or_lt with a|a
  · exact Or.inr (a ▸ c.two n)
  exact Or.inl (c.one n i a q)

theorem Code.bounded (c : Code e P d s r) : Bounded e :=
  ⟨2,fun i => by have := c.binary i; omega⟩

private theorem Code.out (c : Code e P d s r) (i : ℕ) :
    e i < e (i+r) + e (i+s) := by
  have := c.binary (i+r)
  have := c.binary (i+s)
  obtain ⟨n,p,q⟩ := c.cover i
  rcases p.eq_or_lt with a|a
  · have t := c.two (n+d)
    rcases c.step n with h|h <;> rw [h,a] at t <;> have := c.binary i <;> omega
  have := c.one n i a q
  omega

private theorem Code.date_inside (c : Code e P d s r) {n : ℕ}
    (h : date e (P n)=P n+n) (i : ℕ) (a : P n < i) (b : i ≤ P (n+1)) :
    date e i=i+(n+1) := by
  induction i,a using Nat.le_induction with
  | base => rw [date,c.two,h]; omega
  | succ i a ih =>
    rw [date,c.one n i a b,ih (by omega)]
    omega

theorem Code.date_two (c : Code e P d s r) (n : ℕ) : date e (P n)=P n+n := by
  induction n with
  | zero => rw [c.zero,date,zero_add]
  | succ n ih => exact c.date_inside ih _ (c.inc (Nat.lt_succ_self n)) le_rfl

theorem Code.either (c : Code e P d s r) (i : ℕ) :
    date e (i+r)=date e i+r+d ∨ date e (i+s)=date e i+s+d := by
  obtain ⟨n,p,q⟩ := c.cover i
  have u := c.step n
  rcases p.eq_or_lt with a|a
  · subst i
    rcases u with h|h
    · right
      rw [← h,c.date_two,c.date_two,h]
      omega
    left
    rw [← h,c.date_two,c.date_two,h]
    omega
  have h0 := c.date_inside (c.date_two n) i a q.le
  have h1 := c.step (n+1)
  rw [show n+1+d=n+d+1 by omega] at h1
  have h2 := c.sep (n+d)
  have := c.lt
  by_cases t : P (n+d) < i+s
  · right
    have := c.date_inside (c.date_two (n+d)) (i+s) t (by omega)
    omega
  left
  have := c.date_inside (c.date_two (n+d)) (i+r) (by omega) (by omega)
  omega

def plus (r s : ℕ) : Terms := [(r,1),(s,2^(r-s))]
def minus (r d : ℕ) : Terms := [(0,2^(r+d))]
def output (e : Seq) (d r s i : ℕ) :=
  date e (i+r)+date e (i+s)-(date e i+s+d)

theorem Code.mono (c : Code e P d s r) : StrictMono (output e d r s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.out i
  have := c.either i
  have := c.lt
  unfold output
  rw [show i+1+r=i+r+1 by omega,show i+1+s=i+s+1 by omega,date,date,date]
  omega

theorem Code.powers (c : Code e P d s r) (i : ℕ) :
    dot (plus r s) (power e) i = dot (minus r d) (power e) i + 1*2^(output e d r s i) := by
  simp only [plus,minus,power,dot,one_mul,add_zero]
  rw [← pow_add,← pow_add]
  have := c.lt
  unfold output
  rcases c.either i with h|h
  · rw [show date e (i+r)+date e (i+s)-(date e i+s+d)=r-s+date e (i+s) by omega,
      show date e (i+r)=r+d+date e i by omega]
  rw [show date e (i+r)+date e (i+s)-(date e i+s+d)=date e (i+r) by omega,
    show r-s+date e (i+s)=r+d+date e i by omega,add_comm]

theorem Code.schedule (c : Code e P d s r) (hx : Marks x e) (gain : 2^(r+d)≤3^r) :
    Schedule x e (plus r s) (minus r d) r 1 (output e d r s) := by
  refine ⟨hx,?_,?_,?_,by decide,c.mono,c.powers,?_⟩
  · simp [Fits,plus,c.lt.le]
  · simp [Fits,minus]
  · simp only [plus,minus,leading,pow_zero,one_mul,mul_one,add_zero]
    exact gain.trans_lt (Nat.lt_add_of_pos_right (by positivity))
  · simp [Nat.ModEq,Nat.mod_one]

theorem Code.root (c : Code e P d s r) :
    ∃ q : ℚ_[2], Close q ∧ HLScopeField.eval (2/q) (plus r s) =
      HLScopeField.eval (2/q) (minus r d) := by
  obtain ⟨q,a,b⟩ := HLScopePadic.root (r:=r) c.len c.odd
  refine ⟨q,a,?_⟩
  simp only [plus,minus,HLScopeField.eval,pow_zero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    one_mul,mul_one,add_zero]
  have p := a.ne
  apply mul_left_cancel₀ (show q^r≠0 from pow_ne_zero _ p)
  rw [mul_add,div_pow,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ p)]
  have h : q^r * (2^(r-s)*(2^s/q^s)) = 2^r*q^(r-s) := by
    have t : q^r = q^(r-s)*q^s := by rw [← pow_add,Nat.sub_add_cancel c.lt.le]
    have u : (2:ℚ_[2])^r = 2^(r-s)*2^s := by rw [← pow_add,Nat.sub_add_cancel c.lt.le]
    rw [t,u]
    field_simp
  rw [h,← mul_one ((2:ℚ_[2])^r),mul_assoc,← mul_add,one_mul,b,pow_add]
  ring


private theorem Code.grow (c : Code e P d s r) (k : ℕ) :
    (r+d)*k ≤ date e (r*k) := by
  have u (i n : ℕ) : date e i+n ≤ date e (i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc i n 1,date]
      have := c.binary (i+n)
      omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    rcases c.either (r*k) with h|h
    · omega
    have : date e (r*k+s)+(r-s) ≤ date e (r*k+r) := by
      simpa only [Nat.add_assoc,Nat.add_sub_of_le c.lt.le] using u (r*k+s) (r-s)
    have := c.lt
    omega

private theorem shift_date (e : Seq) (i j : ℕ) :
    date e (i+j) = date e i + date (fun n => e (i+n)) j := by
  induction j with
  | zero => simp [date]
  | succ j ih => rw [← Nat.add_assoc,date,ih,date,Nat.add_assoc]

theorem Code.gain {i : ℕ} (c : Code (fun n => e (i+n)) P d s r)
    (crit : ∀ j, 2^date e j ≤ 3^j) : 2^(r+d) ≤ 3^r := by
  by_contra! bad
  have h : (1:ℝ) < 2^(r+d)/3^r := by
    rw [one_lt_div (by positivity : 0 < (3:ℝ)^r)]
    exact_mod_cast bad
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((3:ℝ)^i) h
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,← pow_mul,← pow_add] at hk
  have t : (3:ℕ)^(i+r*k) < 2^((r+d)*k) := by exact_mod_cast hk
  have b : (r+d)*k ≤ date e (i+r*k) := by
    rw [shift_date]
    exact (c.grow k).trans (Nat.le_add_left _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) b).trans
    (crit (i+r*k)))) t

def spacing (P : Seq) (n : ℕ) : ℕ := P (n+1)-P n

private theorem through_ones {q : ℚ_[2]} {V : ℕ → ℚ_[2]}
    (v : ∀ i, e i = 1 → V i-1=q*(V (i+1)-1)) {i j : ℕ} (le : i ≤ j)
    (ones : ∀ k, i ≤ k → k < j → e k = 1) :
    V i-1=q^(j-i)*(V j-1) := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    rw [ih (fun k h g => ones k h (by omega)),v j (ones j le (by omega)),
      show j+1-i=j-i+1 by omega,pow_succ,mul_assoc]

theorem Code.compress (c : Code e P d s r) {q : ℚ_[2]} (a : Close q)
    (l : HLScopeField.Light (2/q) e) :
    ∃ Z : ℕ → ℚ_[2], (Set.range Z).Finite ∧
      ∀ i, Z i=1+2*q^(spacing P i)*Z (i+1) := by
  obtain ⟨_,U,fin,step⟩ := l
  let V (i : ℕ) := 2*(1-q)*U i-1
  have eq (i : ℕ) : 2*U i=2+q*2^(e i)*U (i+1) := by
    have p := a.ne
    have t := step i
    field_simp at t
    linear_combination t
  have ones (i : ℕ) (h : e i=1) : V i-1=q*(V (i+1)-1) := by
    have t := eq i
    rw [h,pow_one] at t
    unfold V
    linear_combination (1-q)*t
  have two (n : ℕ) : V (P n)-1=2*q*V (P n+1) := by
    have t := eq (P n)
    rw [c.two] at t
    unfold V
    linear_combination (1-q)*t
  refine ⟨fun i => V (P i+1),?_,fun n => ?_⟩
  · apply (fin.image (fun z => 2*(1-q)*z-1)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨_,⟨P n+1,rfl⟩,rfl⟩
  have b : P n+1 ≤ P (n+1) := c.inc (Nat.lt_succ_self n)
  have h := through_ones ones b (fun k h g => c.one n k h g)
  rw [two] at h
  rw [show spacing P n=P (n+1)-(P n+1)+1 by unfold spacing; omega,pow_succ]
  linear_combination h

private theorem Code.collide (c : Code e P d s r) {Z : ℕ → ℚ_[2]}
    (fin : (Set.range Z).Finite) :
    ∃ i j, i < j ∧ Z (i+(d-1)) = Z (j+(d-1)) ∧
      ∀ k, k < d → P (i+k)+P j=P (j+k)+P i := by
  let pat (i : ℕ) (k : Fin d) : Fin (r+1) :=
    ⟨P (i+k.val)-P i,by
      have := c.inc.monotone (show i+k.val ≤ i+d by omega)
      have := c.step i
      have := c.lt
      omega⟩
  have := fin.to_subtype
  let F (i : ℕ) : Set.range Z × (Fin d → Fin (r+1)) :=
    (⟨Z (i+(d-1)),i+(d-1),rfl⟩,pat i)
  have same (i j : ℕ) (eq : F i=F j) (lt : i<j) :
      ∃ i j, i < j ∧ Z (i+(d-1)) = Z (j+(d-1)) ∧
        ∀ k, k < d → P (i+k)+P j=P (j+k)+P i := by
    refine ⟨i,j,lt,congrArg (fun p => p.1.val) eq,fun k hk => ?_⟩
    have a : P (i+k)-P i = P (j+k)-P j :=
      congrArg (fun p => (p.2 ⟨k,hk⟩).val) eq
    have := c.inc.monotone (Nat.le_add_right i k)
    have := c.inc.monotone (Nat.le_add_right j k)
    omega
  obtain ⟨i,j,n,u⟩ := Finite.exists_ne_map_eq_of_infinite F
  rcases lt_or_gt_of_ne n with h|h
  · exact same i j u h
  exact same j i u.symm h

theorem Code.repeats (c : Code e P d s r) (l : packetTest.holds e) :
    ∃ i j : ℕ, i < j ∧ ∀ n, P (i+n)+P j=P (j+n)+P i := by
  obtain ⟨q,a,u⟩ := l
  obtain ⟨Z,fin,recZ⟩ := c.compress a u
  obtain ⟨i,j,lt,eq,pat⟩ := c.collide fin
  have ld := c.len
  have ls := c.lt
  have go (n : ℕ) :
      Z (i+n+(d-1))=Z (j+n+(d-1)) ∧
      ∀ k, k < d → P (i+n+k)+P j=P (j+n+k)+P i := by
    induction n with
    | zero => exact ⟨eq,pat⟩
    | succ n ih =>
      obtain ⟨z,t⟩ := ih
      have a0 := t 0 (by omega)
      simp only [Nat.add_zero] at a0
      have a1 := t (d-1) (by omega)
      have h : P (i+n+d)+P j=P (j+n+d)+P i := by
        rcases c.step (i+n) with b|b <;> rcases c.step (j+n) with g|g
        · omega
        · apply False.elim
          apply a.distinguish fin recZ z c.odd
          unfold spacing
          rw [show i+n+(d-1)+1=i+n+d by omega,show j+n+(d-1)+1=j+n+d by omega]
          have : P (i+n+(d-1)) ≤ P (i+n+d) := c.inc.monotone (by omega)
          omega
        · apply False.elim
          apply a.distinguish fin recZ z.symm c.odd
          unfold spacing
          rw [show i+n+(d-1)+1=i+n+d by omega,show j+n+(d-1)+1=j+n+d by omega]
          have : P (j+n+(d-1)) ≤ P (j+n+d) := c.inc.monotone (by omega)
          omega
        omega
      constructor
      · have p : spacing P (i+n+(d-1))=spacing P (j+n+(d-1)) := by
          unfold spacing
          rw [show i+n+(d-1)+1=i+n+d by omega,show j+n+(d-1)+1=j+n+d by omega]
          omega
        rw [recZ,recZ (j+n+(d-1)),p] at z
        replace z := mul_left_cancel₀
          (mul_ne_zero two_ne_zero (pow_ne_zero _ a.ne)) (add_left_cancel z)
        rw [show i+(n+1)+(d-1)=i+n+(d-1)+1 by omega,
          show j+(n+1)+(d-1)=j+n+(d-1)+1 by omega]
        exact z
      intro k hk
      rw [show i+(n+1)+k=i+n+(k+1) by omega,show j+(n+1)+k=j+n+(k+1) by omega]
      rcases (show k+1 ≤ d by omega).eq_or_lt with h0|h0
      · rw [h0]
        exact h
      exact t _ h0
  exact ⟨i,j,lt,fun n => (go n).2 0 (by omega)⟩

theorem Code.heavy (c : Code e P d s r) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    ¬ packetTest.holds e := by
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

theorem no_tail {L : List Test} (h : Compared L x e) (m : packetTest ∈ tests L) (i : ℕ)
    (c : Code (fun n => e (i+n)) P d s r) : False := by
  have hx := HLScopeCommon.shift h.marks i
  have u := HLScopeCommon.unb_shift h.marks h.escapes i
  have v := c.schedule hx (c.gain h.critical)
  obtain ⟨q,a,z⟩ := c.root
  apply c.heavy hx u
  apply packetTest.tail _ i
  apply (h.suffix i v).1 _ m
  exact ⟨q,a,HLScopeField.entry v c.bounded z⟩

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLTwoDistances.Remaining (packetTest :: L) x e
  spacing : ∀ i P d s r, ¬ Code (fun n => e (i+n)) P d s r

theorem reduce (L : List Test) {m : ℕ} (hp : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLTwoDistances.reduce (packetTest :: L) hp hu
  have mem : packetTest ∈ tests (packetTest :: L) := by simp [tests]
  exact ⟨x,e,h,fun i _ _ _ _ c => no_tail h.prior.first.compared mem i c⟩

theorem noDivergentOrbit_iff (L : List Test) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLTwoDistances.noDivergentOrbit_iff (packetTest :: L)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce L hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms Code.heavy
#print axioms no_tail
#print axioms reduce
#print axioms noDivergentOrbit_iff
#print axioms Code.compress
#print axioms Code.gain
#print axioms Code.either
#print axioms Code.root
#print axioms Code.schedule

end CollatzConjecture.HLScopeSpacing
