import Collatz.Ledger.HLUnboundedGaps

/-!
# A finite maximum for proportional block restarts

Every long gap marks a grid of future blocks. On an escaping trajectory
the intercepts on any one such grid cannot all exceed a fixed integer.
This yields a primary test ruling out any comparison raising all the
intercepts strictly, even if the new orbit changes all later labels.
-/

namespace CollatzConjecture.HLGridBound

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLScopeCommon (pos_shift unb_shift score_shift)
open HLPrimePacket

variable {x y e f : Seq} {k b i : ℕ}

def drop (e : Seq) (i n : ℕ) := e (i+n)

theorem drop_add (e : Seq) (i j : ℕ) : drop (drop e i) j=drop e (i+j) := by
  funext n
  simp [drop,Nat.add_assoc]

theorem date_add (e : Seq) (i k : ℕ) :
    date e (i+k)=date e i+date (drop e i) k := by
  induction k with
  | zero => simp [date]
  | succ k ih =>
    rw [← Nat.add_assoc i k 1,date,ih,date,Nat.add_assoc]
    rfl

theorem offset_add (e : Seq) (i k : ℕ) :
    offset e (i+k)=3^k*offset e i+2^date e i*offset (drop e i) k := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    rw [← Nat.add_assoc i k 1,offset,ih,date_add,offset,pow_add]
    ring

theorem offset_eq (hx : Marks x e) (k : ℕ) :
    2^date e k*x k=3^k*x 0+offset e k := by
  induction k with
  | zero => simp [date,offset]
  | succ k ih =>
    rw [date,pow_add,mul_assoc,hx.step,offset]
    calc
      _ = 3*(2^date e k*x k)+2^date e k := by ring
      _ = _ := by rw [ih]; ring

theorem offset_pos (e : Seq) (hk : 0<k) : 0<offset e k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [offset]
  positivity

theorem offset_bound (e : Seq) (k : ℕ) : offset e k ≤ 4^k*2^date e k := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    rw [offset,date,pow_succ,pow_add]
    have t : 1 ≤ (4:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    have v := Nat.mul_le_mul_left (4^k*4*2^date e k)
      (Nat.one_le_pow (e k) 2 (by decide))
    have z := Nat.mul_le_mul_right (2^date e k) t
    nlinarith

theorem short_block (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (k : ℕ) :
    ∃ n, 2^date (drop e (k*n)) k ≤ 3^k := by
  by_contra! bad
  have grow (n : ℕ) : (3^k+1)^n ≤ 2^date e (k*n) := by
    induction n with
    | zero => simp [date]
    | succ n ih =>
      rw [Nat.mul_succ,date_add,pow_add (2:ℕ),pow_succ _ n]
      exact Nat.mul_le_mul ih (bad n)
  have h : (1:ℝ) < (3^k+1)/3^k := by
    rw [one_lt_div (by positivity : 0 < (3:ℝ)^k)]
    linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (shortcutLimitScore (x 0)) h
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,mul_comm] at hn
  have le : 1 ≤ shortcutLimitScore (x (k*n)) :=
    le_trans (by exact_mod_cast (show 1 ≤ x (k*n) from pos_shift hx _))
      (shortcutLimitScore_ge_start (pos_shift hx _) (unb_shift hx u _))
  rw [score_shift hx u,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at le
  have r : ((3:ℝ)^k+1)^n ≤ 2^date e (k*n) := by exact_mod_cast grow n
  exact (not_lt_of_ge (r.trans le)) hn

/-- For all sufficiently large gaps, bound every intercept on the
following k-grid from below. The phase is determined by that gap. -/
def High (e : Seq) (k b : ℕ) : Prop :=
  ∃ B, ∀ i, B<e i → ∀ n, b ≤ offset (drop e (i+1+k*n)) k

theorem High.zero (e : Seq) (k : ℕ) : High e k 0 := ⟨0,fun _ _ _ => Nat.zero_le _⟩

theorem High.cap (h : High e k b) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (un : ¬Bounded e) : b ≤ 4^k*3^k := by
  obtain ⟨B,v⟩ := h
  obtain ⟨i,p⟩ : ∃ i, B < e i := by
    by_contra! a
    exact un ⟨B,a⟩
  obtain ⟨n,z⟩ := short_block (e:=drop e (i+1)) (HLScopeCommon.shift hx (i+1))
    (unb_shift hx u _) k
  rw [drop_add] at z
  exact (v i p n).trans ((offset_bound _ _).trans (Nat.mul_le_mul_left _ z))

theorem High.tail (h : High e k b) (j : ℕ) : High (drop e j) k b := by
  obtain ⟨B,p⟩ := h
  refine ⟨B,fun i v n => ?_⟩
  rw [drop_add,←Nat.add_assoc,←Nat.add_assoc]
  exact p (j+i) v n

theorem High.pre (h : High e k b) (j : ℕ) : High (cons j e) k b := by
  obtain ⟨B,p⟩ := h
  refine ⟨max B j,?_⟩
  intro i v n
  cases i with
  | zero => simp [cons] at v
  | succ i =>
    rw [cons] at v
    have t : drop (cons j e) (i.succ+1+k*n)=drop e (i+1+k*n) := by
      funext a
      simp only [drop]
      rw [show i.succ+1+k*n+a=(i+1+k*n+a)+1 by omega,cons]
    rw [t]
    exact p i (by omega) n

#print axioms offset_eq
#print axioms short_block
#print axioms High.cap

/-- Grid lengths may depend on the gap sequence. A comparison at that
width will require the two lengths to agree. -/
structure Rule where
  width : Seq → ℕ
  tail : ∀ e i, width (drop e i) = width e

def fixed (k : ℕ) : Rule := ⟨fun _ => k,fun _ _ => rfl⟩

variable {R : Rule} {L : List Test}

theorem Rule.pre (R : Rule) (e : Seq) (j : ℕ) : R.width (cons j e) = R.width e := by
  have a : drop (cons j e) 1=e := by
    funext i
    rw [drop,Nat.add_comm,cons]
  rw [← R.tail (cons j e) 1,a]

def Extreme (R : Rule) (e : Seq) : Prop :=
  ∀ {y f b}, Marks y f → HasUnboundedOrbit (y 0) → ¬Bounded f →
    R.width f=R.width e → High f (R.width e) b → High e (R.width e) b

theorem Extreme.tail (h : Extreme R e) (i : ℕ) : Extreme R (drop e i) := by
  intro y f b hy u q t a
  rw [R.tail] at t a ⊢
  exact (h hy u q t a).tail i

theorem Extreme.pre (h : Extreme R e) (j : ℕ) : Extreme R (cons j e) := by
  intro y f b hy u q t a
  rw [R.pre] at t a ⊢
  exact (h hy u q t a).pre j

def test (R : Rule) := HLUnboundedGaps.test (Extreme R) (fun p i => p.tail i)

theorem stable (R : Rule) : Prefix (test R) :=
  HLUnboundedGaps.stable _ _ (fun p j => p.pre j)

theorem accepts (R : Rule) : Accepts (test R) :=
  HLUnboundedGaps.accepts _ _

theorem available (R : Rule) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    Available (test R).holds := by
  classical
  by_cases b : Bounded e
  · exact ⟨x,e,hx,u,Or.inl b⟩
  let k := R.width e
  let P (n : ℕ) := ∃ y f, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ ¬Bounded f ∧
    R.width f=k ∧ High f k n
  let S := (Finset.range (4^k*3^k+1)).filter P
  have ne : S.Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),x,e,hx,u,b,rfl,High.zero e k⟩⟩
  obtain ⟨_,y,f,hy,v,q,t,a⟩ := Finset.mem_filter.mp (Finset.max'_mem S ne)
  refine ⟨y,f,hy,v,Or.inr ?_⟩
  intro z g n hz w r eq h
  rw [t] at eq h ⊢
  have m : n ∈ S := Finset.mem_filter.mpr ⟨
    Finset.mem_range.mpr (Nat.lt_succ_of_le (h.cap hz w r)),z,g,hz,w,r,eq,h⟩
  have le := Finset.le_max' S n m
  obtain ⟨B,p⟩ := a
  exact ⟨B,fun i s n => le.trans (p i s n)⟩

theorem selected (h : Preferred (test R) L x e) (m : test R ∈ L)
    (p : keep (tests L) e f) (q : ¬Bounded f) : Extreme R f :=
  (p (test R) (by simp [tests,m]) (h.priority (available R h.min.marks h.min.escapes))).resolve_left q

#print axioms stable
#print axioms accepts
#print axioms available
#print axioms selected

/-- The second sequence has strictly greater intercept at every
successive grid point following any sufficiently large gap. -/
def Raises (e f : Seq) (k : ℕ) : Prop :=
  ∃ C, ∀ i, C < f i → ∀ n,
    offset (drop e (i+1+k*n)) k < offset (drop f (i+1+k*n)) k

theorem Raises.step (r : Raises e f k) (le : ∃ c, ∀ i, f i ≤ e i+c)
    (h : High e k b) : High f k (b+1) := by
  obtain ⟨B,p⟩ := h
  obtain ⟨C,q⟩ := r
  obtain ⟨c,t⟩ := le
  refine ⟨max (B+c) C,?_⟩
  intro i v n
  exact lt_of_le_of_lt (p i (by have := t i; omega) n) (q i (by omega) n)

theorem Extreme.no_raise (h : Extreme R e) (hy : Marks y f)
    (u : HasUnboundedOrbit (y 0)) (q : ¬ Bounded f)
    (eq : R.width f=R.width e) (le : ∃ c, ∀ i, f i ≤ e i+c) :
    ¬ Raises e f (R.width e) := by
  intro r
  have a (b : ℕ) : High e (R.width e) b := by
    induction b with
    | zero => exact High.zero _ _
    | succ b ih => exact h hy u q eq (r.step le ih)
  have t := (r.step le (a (4^R.width e*3^R.width e))).cap hy u q
  omega

#print axioms Extreme.no_raise

end CollatzConjecture.HLGridBound
