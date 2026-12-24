import Collatz.Ledger.HLBlockRestart

/-!
# Aperiodic residues survive all signed schedules

A nonzero polynomial over a finite field cannot turn a sequence with
distinct tails into a sequence with a repeated tail. Apply this fact to
a signed schedule after removing the common prime powers in its coefficients.
-/

namespace CollatzConjecture.HLResidue

open HLScopeFilter HLScopeLagScore HLPriority
open Finset

variable {F : Type} [Field F] [Finite F] {X Y : ℕ → F}
variable {x e f : Seq} {p q : Terms} {D d : ℕ} {w : Seq}

def Free {α : Type} (X : ℕ → α) : Prop :=
  ∀ i j : ℕ, (∀ n, X (i+n)=X (j+n)) → i=j

omit [Field F] [Finite F] in
theorem Free.tail (h : Free X) (k : ℕ) : Free (fun n => X (k+n)) := by
  intro i j eq
  have t := h (k+i) (k+j) (fun n => by rw [Nat.add_assoc,Nat.add_assoc]; exact eq n)
  omega

omit [Field F] [Finite F] in
theorem Free.unshift (k : ℕ) (h : Free (fun n => X (k+n))) : Free X := by
  intro i j eq
  exact h i j (fun n => by
    dsimp only
    rw [show k+(i+n)=i+(k+n) by omega,show k+(j+n)=j+(k+n) by omega,eq])

omit [Finite F] in
theorem Free.of_mul (h : Free Y) {a : F} (eq : ∀ n, Y n = a*X n) : Free X := by
  intro i j v
  exact h i j (fun n => by rw [eq,eq,v])

omit [Field F] in
private theorem synchronized {i j : ℕ} (lt : i<j) (v : ∀ n, Y (i+n)=Y (j+n))
    (X : ℕ → F) (d : ℕ) :
    ∃ u v : ℕ, u ≠ v ∧ (∀ n, Y (u+n)=Y (v+n)) ∧ ∀ n < d, X (u+n)=X (v+n) := by
  let r := j-i
  have hr : 0 < r := by unfold r; omega
  have rep (a n : ℕ) : Y (i+n) = Y (i+a*r+n) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul]
      have b := v (a*r+n)
      rw [← Nat.add_assoc i (a*r) n] at b
      exact ih.trans (by rwa [show i+(a*r+r)+n=j+(a*r+n) by unfold r; omega])
  let u (a : ℕ) (k : Fin d) := X (i+a*r+k.val)
  obtain ⟨a,b,n,h⟩ := Finite.exists_ne_map_eq_of_infinite u
  refine ⟨i+a*r,i+b*r,?_,fun t => (rep a t).symm.trans (rep b t),fun k hk => ?_⟩
  · intro v
    exact n (Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel v))
  exact congrFun h ⟨k,hk⟩

private theorem top (h : Free X) (c : ℕ → F) (a : c d ≠ 0) :
    Free (fun n => ∑ j ∈ range (d+1), c j*X (n+j)) := by
  let Y (n : ℕ) := ∑ j ∈ range (d+1), c j*X (n+j)
  have no {i j : ℕ} (lt : i<j) (eq : ∀ n, Y (i+n)=Y (j+n)) : False := by
    obtain ⟨u,v,p,b,z⟩ := synchronized lt eq X d
    apply p
    apply h
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases lo : n < d
      · exact z n lo
      have r := b (n-d)
      unfold Y at r
      rw [sum_range_succ,sum_range_succ] at r
      have l : (∑ j ∈ range d, c j*X (u+(n-d)+j)) =
          ∑ j ∈ range d, c j*X (v+(n-d)+j) := by
        apply sum_congr rfl
        intro j h
        have := mem_range.mp h
        rw [Nat.add_assoc u,Nat.add_assoc v,ih (n-d+j) (by omega)]
      rw [l,show u+(n-d)+d=u+n by omega,show v+(n-d)+d=v+n by omega] at r
      exact mul_left_cancel₀ a (add_left_cancel r)
  intro i j r
  exact le_antisymm (le_of_not_gt (fun b => no b (fun n => (r n).symm)))
    (le_of_not_gt (fun b => no b r))

theorem filtered (h : Free X) (c : ℕ → F) (a : ∃ j ≤ d, c j ≠ 0) :
    Free (fun n => ∑ j ∈ range (d+1), c j*X (n+j)) := by
  induction d with
  | zero =>
    obtain ⟨j,b,u⟩ := a
    rw [show j=0 by omega] at u
    exact top h c u
  | succ d ih =>
    by_cases b : c (d+1) = 0
    · obtain ⟨j,k,m⟩ := a
      have : j ≤ d := by
        by_contra! t
        rw [show j=d+1 by omega,b] at m
        contradiction
      have w := ih ⟨j,this,m⟩
      simp only [sum_range_succ _ (d+1),b,zero_mul,add_zero]
      exact w
    exact top h c b

private def coeff : Terms → ℕ → ℤ
  | [],_ => 0
  | (k,a)::p,j => (if j=k then (a:ℤ) else 0) + coeff p j

private theorem eval (h : Fits p d) (u : Seq) (i : ℕ) :
    (dot p u i:ℤ) = ∑ j ∈ range (d+1), coeff p j*(u (i+j):ℤ) := by
  induction p with
  | nil => simp [dot,coeff]
  | cons a p ih =>
    obtain ⟨k,a⟩ := a
    have hd : k ≤ d := h (k,a) (by simp)
    have ht : Fits p d := fun t m => h t (List.mem_cons_of_mem _ m)
    simp only [dot,coeff,Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,ih ht]
    simp [ite_mul,hd]

variable {l : ℕ} [Fact l.Prime]

private theorem primitive (h : Free (fun i => (2:ZMod l)^(date e i)))
    (two : (2:ZMod l) ≠ 0) (pos : 0<D) (c : ℕ → ℤ)
    (eq : ∀ i, (∑ j ∈ range (d+1), c j*(2:ℤ)^(date e (i+j))) = (D:ℤ)*2^w i) :
    Free (fun i => (2:ZMod l)^w i) := by
  induction D using Nat.strong_induction_on generalizing c with
  | ind D ih =>
    have field (i : ℕ) : (∑ j ∈ range (d+1), (c j:ZMod l)*2^(date e (i+j))) =
        (D:ZMod l)*2^w i := by
      have a := congrArg (fun z : ℤ => (z : ZMod l)) (eq i)
      push_cast at a
      exact a
    by_cases u : ∃ j ≤ d, (c j:ZMod l) ≠ 0
    · exact (filtered h (fun j => (c j:ZMod l)) u).of_mul field
    push Not at u
    have z : (D:ZMod l)=0 := by
      have a := field 0
      have b : (∑ j ∈ range (d+1), (c j:ZMod l)*2^(date e (0+j))) = 0 := by
        apply sum_eq_zero
        intro j hj
        rw [u j (by have := mem_range.mp hj; omega),zero_mul]
      exact (mul_eq_zero.mp (a.symm.trans b)).resolve_right (pow_ne_zero _ two)
    have div : l ∣ D := by
      have zz : ((D:ℤ):ZMod l) = 0 := by simpa using z
      have di := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp zz
      exact_mod_cast di
    obtain ⟨k,hk⟩ := div
    have pr := (Fact.out : l.Prime)
    have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pos : 0 < l*k)
    have kl : k < D := by
      rw [hk]
      exact lt_mul_of_one_lt_left kp pr.one_lt
    apply ih k kl kp (fun j => c j/(l:ℤ))
    intro i
    apply mul_left_cancel₀ (by exact_mod_cast pr.ne_zero : (l:ℤ) ≠ 0)
    rw [Finset.mul_sum,← mul_assoc,← Nat.cast_mul,← hk,← eq i]
    apply sum_congr rfl
    intro j hj
    have b : (l:ℤ) ∣ c j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp
      (u j (by have := mem_range.mp hj; omega))
    rw [← mul_assoc,Int.mul_ediv_cancel' b]

def Aperiodic (l : ℕ) (e : Seq) : Prop :=
  Free (fun n => (2:ZMod l)^date e n)

private theorem translated (e : Seq) (k n : ℕ) :
    date e (k+n) = date e k + date (fun i => e (k+i)) n := by
  induction n with
  | zero => simp [date]
  | succ n ih =>
    rw [← Nat.add_assoc k n 1,date,ih,date,Nat.add_assoc]

theorem tail (h : Aperiodic l e) (k : ℕ) : Aperiodic l (fun i => e (k+i)) := by
  unfold Aperiodic at *
  apply (h.tail k).of_mul (a:=(2:ZMod l)^date e k)
  intro n
  rw [translated,pow_add]

theorem unshift (two : (2:ZMod l) ≠ 0) (k : ℕ)
    (h : Aperiodic l (fun i => e (k+i))) : Aperiodic l e := by
  unfold Aperiodic at *
  apply Free.unshift k
  intro i j v
  apply h
  intro n
  apply mul_left_cancel₀ (pow_ne_zero (date e k) two)
  have t := v n
  dsimp only at t
  rw [translated e k,translated e k,pow_add,pow_add] at t
  exact t

theorem transfer (two : (2:ZMod l) ≠ 0) (s : Schedule x e p q d D w)
    (h : Aperiodic l e) : Aperiodic l (fun i => w (i+1)-w i) := by
  have pos : 0 < D := by
    by_contra! a
    have b := s.oddD
    rw [show D=0 by omega] at b
    exact (by decide : ¬Nat.Coprime 0 2) b
  let c (j : ℕ) := coeff p j - coeff q j
  have eq (i : ℕ) : (∑ j ∈ range (d+1), c j*(2:ℤ)^(date e (i+j))) = (D:ℤ)*2^w i := by
    have a := eval s.fitsP (power e) i
    have b := eval s.fitsQ (power e) i
    rw [s.dates] at a
    simp only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at a b
    simp only [c,sub_mul,sum_sub_distrib,← a,← b]
    ring
  have g := primitive h two pos c eq
  let f (i : ℕ) := w (i+1)-w i
  have wk (n : ℕ) : w n = w 0+date f n := by
    induction n with
    | zero => simp [date]
    | succ n ih =>
      rw [date,← Nat.add_assoc,← ih]
      exact (Nat.add_sub_of_le (s.inc (Nat.lt_succ_self n)).le).symm
  apply g.of_mul (a:=(2:ZMod l)^w 0)
  intro n
  rw [wk n,pow_add]

def test (two : (2:ZMod l) ≠ 0) : Test where
  holds := Aperiodic l
  tail := fun h i => tail h i
  signed := fun s h => transfer two s h

theorem stable (two : (2:ZMod l) ≠ 0) : HLRestartPrice.Prefix (test two) := by
  intro f h k
  apply unshift two 1
  have eq : (fun i => HLRestartPrice.cons k f (1+i)) = f := by
    funext i
    rw [Nat.add_comm]
    rfl
  rwa [eq]

#print axioms filtered
#print axioms tail
#print axioms unshift
#print axioms transfer
#print axioms stable

end CollatzConjecture.HLResidue
