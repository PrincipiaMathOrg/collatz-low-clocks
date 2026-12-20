import Collatz.Ledger.HLHighEleven
import Collatz.Ledger.HLBranchPause

/-!
# Choosing the binary precision from delayed visits

A single primary test excludes every recognizable odd ratio within
a prescribed precision. If all high enough residue levels branch
at arbitrarily large pauses it excludes every nonidentity odd ratio.
-/

namespace CollatzConjecture.HLDelayLevels

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLClippedClock HLBranchPause

variable {x y e f g m s : Seq} {D : ℕ → ℤ} {a b n k i K C z : ℕ}
variable {L : List Test} {R : Rule}

def FullFrom (e : Seq) (n : ℕ) : Prop := ∀ k≥n, Branch e k

noncomputable def precision (K : ℕ) (e : Seq) : ℕ := by
  classical
  exact if h : ∃ n, FullFrom e n then max K (Nat.find h) else K

theorem precision_eq (K : ℕ) (p : ∀ k, Branch e k ↔ Branch f k) :
    precision K e = precision K f := by
  have h : FullFrom e=FullFrom f := by
    funext n
    apply propext
    simp only [FullFrom,p]
  unfold precision
  rw [h]

noncomputable def rule (K : ℕ) : Rule where
  width := precision K
  tail _ i := precision_eq _ (fun _ => ⟨fun v => v.pre,fun v => v.tail i⟩)

theorem precision_min (K : ℕ) (e : Seq) : K ≤ precision K e := by
  classical
  unfold precision
  split
  · exact le_max_left _ _
  exact le_rfl

theorem precision_full (K : ℕ) (u : ∃ n, FullFrom e n) :
    FullFrom e (precision K e) := by
  classical
  unfold precision
  rw [dite_eq_left u]
  exact fun k p => Nat.find_spec u k ((le_max_right _ _).trans p)

def ReachScore (e : Seq) (k b : ℕ) : Prop :=
  ∀ B, ∃ i, B<e i ∧ b ≤ score k (drop e (i+1))

theorem ReachScore.zero (e : Seq) (k : ℕ) (un : ¬Bounded e) : ReachScore e k 0 := by
  intro B
  obtain ⟨i,v⟩ : ∃ i, B<e i := by by_contra! t; exact un ⟨_,t⟩
  exact ⟨i,v,Nat.zero_le _⟩

theorem ReachScore.cap (h : ReachScore e k b) : b ≤ k*k := by
  obtain ⟨_,_,p⟩ := h 0
  exact p.trans (HLClippedClock.cap _ _)

theorem ReachScore.tail (h : ReachScore e k b) (j : ℕ) : ReachScore (drop e j) k b := by
  intro B
  let M := (Finset.range j).sup e
  obtain ⟨i,p,q⟩ := h (max M B)
  have le : j ≤ i := by
    by_contra! v
    have t : e i ≤ M := Finset.le_sup (f:=e) (Finset.mem_range.mpr v)
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨i,by rw [drop]; omega,?_⟩
  rwa [drop_add,←Nat.add_assoc]

theorem ReachScore.pre (h : ReachScore e k b) (j : ℕ) : ReachScore (cons j e) k b := by
  intro B
  obtain ⟨i,p,q⟩ := h B
  have w : drop (cons j e) (i+1+1)=drop e (i+1) := by
    funext t
    rw [drop,show i+1+1+t=i+1+t+1 by omega,cons]
    rfl
  exact ⟨i+1,p,by rw [w]; exact q⟩

def Optimal (R : Rule) (e : Seq) : Prop :=
  ∀ {y f b}, Marks y f → HasUnboundedOrbit (y 0) → ¬Bounded f →
    R.width f=R.width e → ReachScore f (R.width e) b → ReachScore e (R.width e) b

theorem Optimal.tail (h : Optimal R e) (i : ℕ) : Optimal R (drop e i) := by
  intro y f b hy u q t a
  rw [R.tail] at t a ⊢
  exact (h hy u q t a).tail i

theorem Optimal.pre (h : Optimal R e) (j : ℕ) : Optimal R (cons j e) := by
  intro y f b hy u q t a
  rw [R.pre] at t a ⊢
  exact (h hy u q t a).pre j

def test (R : Rule) := HLUnboundedGaps.test (Optimal R) (fun p i => p.tail i)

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
    R.width f=k ∧ ReachScore f k n
  let S := (Finset.range (k*k+1)).filter P
  have ne : S.Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),x,e,hx,u,b,rfl,ReachScore.zero e k b⟩⟩
  obtain ⟨_,y,f,hy,v,q,t,a⟩ := Finset.mem_filter.mp (Finset.max'_mem S ne)
  refine ⟨y,f,hy,v,Or.inr ?_⟩
  intro z g n hz w r eq h
  rw [t] at eq h ⊢
  have m : n ∈ S := Finset.mem_filter.mpr ⟨
    Finset.mem_range.mpr (Nat.lt_succ_of_le (h.cap)),z,g,hz,w,r,eq,h⟩
  have le := Finset.le_max' S n m
  intro B
  obtain ⟨i,p,q⟩ := a B
  exact ⟨i,p,le.trans q⟩

theorem selected (h : Preferred (test R) L x e) (m : test R ∈ L)
    (p : keep (tests L) e f) (q : ¬Bounded f) : Optimal R f :=
  (p (test R) (by simp [tests,m]) (h.priority (available R h.min.marks h.min.escapes))).resolve_left q

#print axioms stable
#print axioms accepts
#print axioms available
#print axioms selected

theorem forced_same (o : Optimal (rule K) e) (un : ¬Bounded e)
    (h : Ratio x e y f a b) (d : Delays x e y f a b)
    (u : HasUnboundedOrbit (y 0)) : Same (precision K e) b a := by
  have fu : ¬Bounded f := by
    rintro ⟨B,p⟩
    obtain ⟨M,v⟩ := h.v B
    exact un ⟨M,fun i => le_of_not_gt (fun t => (p i).not_gt (v i t))⟩
  have eq : (rule K).width f=(rule K).width e :=
    (precision_eq K h.invariant).symm
  by_contra l
  obtain ⟨C,q⟩ := d.gain h l
  have grow (n : ℕ) : ReachScore e (precision K e) n := by
    induction n with
    | zero => exact ReachScore.zero _ _ un
    | succ n ih =>
      apply o h.out u fu eq
      intro B
      obtain ⟨E,p⟩ := h.v B
      obtain ⟨i,z,r⟩ := ih (max C E)
      exact ⟨i,p i (by omega),lt_of_le_of_lt r (q i (by omega))⟩
  have v := (grow (precision K e*precision K e+1)).cap
  omega

theorem Same_smaller {j : ℕ} (t : Same k a b) (l : j ≤ k) : Same j a b :=
  dvd_trans (pow_dvd_pow (2:ℤ) l) t

private theorem equal_of_all (t : ∀ k, Same k b a) : a=b := by
  obtain ⟨m,w⟩ := t (a+b)
  have s : (a:ℤ)+b < 2^(a+b) := by exact_mod_cast Nat.lt_two_pow_self (n:=a+b)
  rcases lt_trichotomy m 0 with n|n|n
  · have q := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega)
      (show (0:ℤ) ≤ 2^(a+b) by positivity)
    linarith
  · rw [n,mul_zero] at w
    omega
  have q := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega)
    (show (0:ℤ) ≤ 2^(a+b) by positivity)
  linarith

theorem equal_of_branch (o : Optimal (rule K) e) (un : ¬Bounded e)
    (h : Ratio x e y f a b) (d : Delays x e y f a b)
    (u : HasUnboundedOrbit (y 0)) (m : ∃ n, FullFrom e n) : a=b := by
  have s := forced_same o un h d u
  have p := precision_full K m
  apply equal_of_all
  intro k
  induction k with
  | zero => exact Same_smaller s (Nat.zero_le _)
  | succ k ih =>
    by_cases t : k+1 ≤ precision K e
    · exact Same_smaller s t
    by_contra v
    exact no_branch h d ⟨ih,v⟩ (p k (by omega))

theorem no_path (o : Optimal (rule K) e) (un : ¬Bounded e)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (h : Path e f s D a b 0 C) (start : At (node a b 0 s D 0) (x 0) z)
    (domain : ¬Same K b a ∨ ((∃ n, FullFrom e n) ∧ a≠b)) : False := by
  obtain ⟨y,hy,v,_,t⟩ := h.visitor hx u start
  obtain ⟨g,d⟩ := delays_of_path h hx hy t
  rcases domain with q | ⟨m,q⟩
  · exact q (Same_smaller (forced_same o un g d v) (precision_min K e))
  exact q (equal_of_branch o un g d v m)

#print axioms forced_same
#print axioms equal_of_branch
#print axioms no_path

theorem no_words {P : List ℕ → Prop}
    (m₀ : Preferred (test (rule K)) L m g) (mem : test (rule K) ∈ L)
    (v : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded e) (h : HLRestartMachine.Concatenation P e) (oa : Odd a) (ob : Odd b)
    (read : ∀ l, P l → HLHighLanguage.Steps a b C (0,0) l (0,0))
    (enter : b ∣ a*x 0)
    (domain : ¬Same K b a ∨ ((∃ n, FullFrom e n) ∧ a≠b)) : False := by
  obtain ⟨f,s,D,w,r,p⟩ := HLHighLanguage.path h oa ob read
  obtain ⟨k,q⟩ := enter
  refine no_path (selected m₀ mem v un) un hx u w (z:=k) ?_ domain
  simp only [At,node,r,p,pow_zero,mul_one,add_zero]
  exact_mod_cast q.symm

theorem eleven (m₀ : Preferred (test (rule K)) L m g) (mem : test (rule K) ∈ L)
    (v : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded e) (h : HLRestartMachine.Concatenation HLHighEleven.Block e)
    (le : 2 ≤ K) : False :=
  no_words (a:=11) (b:=1) m₀ mem v hx u un h (by decide) (by decide)
    (fun _ => HLHighEleven.read) (one_dvd _)
    (Or.inl (fun t => (by unfold Same; decide : ¬Same 2 1 11) (Same_smaller t le)))

#print axioms no_words
#print axioms eleven

end CollatzConjecture.HLDelayLevels
