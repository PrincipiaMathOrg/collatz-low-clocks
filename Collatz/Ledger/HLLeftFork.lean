import Collatz.Ledger.HLFlatPrimitive
import Collatz.Ledger.HLResidue

/-!
# A nonzero predecessor difference that is zero at a prime

The normalized signed rows for two occurrences of a long word
agree except at the first tap. Thus a difference between their
predecessors survives, with its congruence, even when signed
coefficients have arbitrary cancellation.
-/
namespace CollatzConjecture.HLLeftFork

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice
open HLResidue Finset

variable {e f w x : Seq} {p q : Terms} {l d D u v i j n a b : ℕ}
variable {S : Finset ℕ} {c : ℕ → ℤ}

def Rows (e w : Seq) (S : Finset ℕ) (c : ℕ → ℤ) (D : ℕ) : Prop :=
  ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i

theorem Rows.primitive [Fact l.Prime] (h : Aperiodic l e)
    (r : Rows e w S c D) (hd : 0 < D) (nz : ∀ j ∈ S, c j ≠ 0) (mx : ∀ j ∈ S, j ≤ v) :
    ∃ (b : ℕ → ℤ) (B : ℕ), Rows e w S b B ∧ (B : ZMod l) ≠ 0 ∧ ∀ j ∈ S, b j ≠ 0 := by
  induction D using Nat.strong_induction_on generalizing c with
  | ind D ih =>
    by_cases bad : (D:ZMod l) = 0
    · have all (i : ℕ) (hi : i ∈ S) : (l:ℤ) ∣ c i := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        by_contra b
        let g (j : ℕ) : ZMod l := if j ∈ S then c j else 0
        have y := filtered (d:=v) h g ⟨i,mx i hi,by simpa [g,hi] using b⟩
        have z (k : ℕ) : (∑ j ∈ range (v+1), g j*(2:ZMod l)^date e (k+j))=0 := by
          have t := congrArg (fun a : ℤ => (a : ZMod l)) (r k)
          push_cast at t
          rw [bad,zero_mul] at t
          rw [← sum_subset (s₁:=S) (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mx j hj)))
            (fun j _ hj => by simp [g,hj]),←t]
          apply sum_congr rfl
          intro j hj
          simp [g,hj]
        exact Nat.zero_ne_one (y 0 1 (fun n => (z _).trans (z _).symm))
      have div : l ∣ D := by
        have zz : ((D:ℤ):ZMod l) = 0 := by simpa using bad
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp zz
      obtain ⟨k,hk⟩ := div
      have pr := (Fact.out : l.Prime)
      have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hd : 0 < l*k)
      have kl : k < D := by rw [hk]; exact lt_mul_of_one_lt_left kp pr.one_lt
      apply ih k kl (c:=fun i => c i/(l:ℤ)) _ kp
      · intro i hi t
        apply nz i hi
        rw [← Int.mul_ediv_cancel' (all i hi),t,mul_zero]
      intro i
      apply mul_left_cancel₀ (by exact_mod_cast pr.ne_zero : (l:ℤ)≠0)
      rw [mul_sum,←mul_assoc,←Nat.cast_mul,←hk,←r i]
      apply sum_congr rfl
      intro j hj
      rw [←mul_assoc,Int.mul_ediv_cancel' (all j hj)]
    exact ⟨c,D,r,bad,nz⟩

def Pair (l : ℕ) (e : Seq) (i j n : ℕ) : Prop :=
  e i ≠ e j ∧ (2:ZMod l)^e i=2^e j ∧ ∀ k<n, e (i+1+k)=e (j+1+k)

def Fork (l : ℕ) (e : Seq) : Prop :=
  ∀ n, ∃ i j, n ≤ i ∧ n ≤ j ∧ Pair l e i j n

theorem Pair.balance (h : Pair l e i j n) (k : ℕ) (lo : 1≤k) (hi : k≤n+1) :
    date e (i+k)+date e (j+1) = date e (j+k)+date e (i+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction k with
  | zero => simp [Nat.add_comm]
  | succ k ih =>
    have u := ih (by omega)
    simp only [←Nat.add_assoc] at u ⊢
    rw [show date e (i+1+k+1)=date e (i+1+k)+e (i+1+k) from rfl,
      show date e (j+1+k+1)=date e (j+1+k)+e (j+1+k) from rfl,h.2.2 k (by omega)]
    omega

#print axioms Rows.primitive
#print axioms Pair.balance

theorem Rows.sub (r : Rows e w S c D) (i j a b : ℕ) :
    (D:ℤ)*(2^(w i+b)-2^(w j+a))=
      ∑ h ∈ S, c h*((2:ℤ)^(date e (i+h)+b)-2^(date e (j+h)+a)) := by
  simp only [pow_add,mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul,r i,r j]

theorem Pair.after (h : Pair l e (i+u) (j+u) (n+v)) (r : Rows e w S c D)
    (nz : D ≠ 0) (mn : ∀ a ∈ S, u ≤ a) (mx : ∀ a ∈ S, a ≤ v)
    (k : ℕ) (lo : 1≤k) (hi : k≤n+1) :
    w (i+k)+date e (j+u+1) = w (j+k)+date e (i+u+1) := by
  have t := r.sub (i+k) (j+k) (date e (i+u+1)) (date e (j+u+1))
  have a := (mul_eq_zero.mp (t.trans (sum_eq_zero (fun b hb => by
    have z := h.balance (k+b-u) (by have := mn b hb; omega) (by have := mx b hb; omega)
    rw [show i+u+(k+b-u)=i+k+b by have := mn b hb; omega,
      show j+u+(k+b-u)=j+k+b by have := mn b hb; omega] at z
    rw [z,sub_self,mul_zero])))).resolve_left (by exact_mod_cast nz)
  exact (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective (sub_eq_zero.mp a)

theorem Pair.front (h : Pair l e (i+u) (j+u) n) (r : Rows e w S c D)
    (mem : u ∈ S) (mn : ∀ a ∈ S, u ≤ a) (mx : ∀ a ∈ S, a ≤ n) :
    (D:ℤ)*(2^(w i+date e (j+u+1))-2^(w j+date e (i+u+1)))=
      c u*((2:ℤ)^(date e (i+u)+date e (j+u+1))-2^(date e (j+u)+date e (i+u+1))) := by
  rw [r.sub]
  apply sum_eq_single_of_mem u mem
  intro b hb ne
  have z := h.balance (b-u) (by have := mn b hb; omega) (by have := mx b hb; omega)
  rw [show i+u+(b-u)=i+b by have := mn b hb; omega,
    show j+u+(b-u)=j+b by have := mn b hb; omega] at z
  rw [z,sub_self,mul_zero]

#print axioms Rows.sub
#print axioms Pair.after
#print axioms Pair.front

theorem Pair.image [Fact l.Prime] (two : (2:ZMod l) ≠ 0)
    (h : Pair l e (i+u) (j+u) (n+v)) (r : Rows e w S c D)
    (nz : (D:ZMod l) ≠ 0) (ne : c u ≠ 0) (inc : StrictMono w)
    (mem : u ∈ S) (mn : ∀ a ∈ S, u ≤ a) (mx : ∀ a ∈ S, a ≤ v) :
    Pair l (fun k => w (k+1)-w k) i j n := by
  have dp : D ≠ 0 := by rintro rfl; simp at nz
  have t := h.front r mem mn (fun a ha => (mx a ha).trans (Nat.le_add_left _ _))
  have next := h.after r dp mn mx 1 le_rfl (by omega)
  have pi : w i < w (i+1) := inc (by omega)
  have pj : w j < w (j+1) := inc (by omega)
  let a := w i + date e (j+u+1)
  let b := w j + date e (i+u+1)
  have bal : a+(w (i+1)-w i)=b+(w (j+1)-w j) := by unfold a b; omega
  refine ⟨?_,?_,?_⟩
  · have diff : a≠b := by
      intro eq
      unfold a b at eq
      rw [eq,sub_self,mul_zero] at t
      have m := (mul_eq_zero.mp t.symm).resolve_left ne
      have g := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective (sub_eq_zero.mp m)
      rw [date,date] at g
      exact h.1 (by omega)
    dsimp only
    omega
  · have z := congrArg (fun k : ℤ => (k:ZMod l)) t
    push_cast at z
    have eq : date e (i+u)+date e (j+u+1)=date e (i+u)+date e (j+u)+e (j+u) := by
      rw [date,add_assoc]
    have fq : date e (j+u)+date e (i+u+1)=date e (i+u)+date e (j+u)+e (i+u) := by
      rw [date]; omega
    rw [eq,fq,pow_add _ _ (e (j+u)),pow_add _ _ (e (i+u)),h.2.1,sub_self,mul_zero] at z
    have g : (2:ZMod l)^a=2^b := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)
    have y := congrArg (fun k => (2:ZMod l)^k) bal
    rw [pow_add _ a (w (i+1)-w i),pow_add _ b (w (j+1)-w j),g] at y
    exact mul_left_cancel₀ (pow_ne_zero _ two) y
  · intro k hk
    have p := h.after r dp mn mx (1+k) (by omega) (by omega)
    have q := h.after r dp mn mx (1+k+1) (by omega) (by omega)
    simp only [← Nat.add_assoc] at p q
    dsimp only
    omega

theorem Fork.signed [Fact l.Prime] (two : (2:ZMod l) ≠ 0) (s : Schedule x e p q d D w)
    (h : Fork l e) (ap : Aperiodic l e) : Fork l (fun i => w (i+1)-w i) := by
  obtain ⟨c,S,ns,nz,r⟩ := HLFlatHeight.representation s
  let u := S.min' ns
  let v := S.max' ns
  have hu : u ∈ S := min'_mem _ _
  have mn : ∀ j ∈ S, u ≤ j := fun _ hj => min'_le _ _ hj
  have mx : ∀ j ∈ S, j ≤ v := fun _ hj => le_max' _ _ hj
  have dp : 0<D := (Nat.coprime_two_right.mp s.oddD).pos
  obtain ⟨b,B,g,a,t⟩ := Rows.primitive ap (show Rows e w S c D from r) dp nz mx
  intro n
  obtain ⟨i,j,li,lj,f⟩ := h (n+v)
  have := mx u hu
  refine ⟨i-u,j-u,by omega,by omega,?_⟩
  apply Pair.image two _ g a (t u hu) s.inc hu mn mx
  rwa [Nat.sub_add_cancel (by omega : u ≤ i),Nat.sub_add_cancel (by omega : u ≤ j)]

#print axioms Pair.image
#print axioms Fork.signed

theorem Fork.tail (h : Fork l e) (k : ℕ) : Fork l (fun i => e (k+i)) := by
  intro n
  obtain ⟨i,j,a,b,p⟩ := h (k+n)
  refine ⟨i-k,j-k,by omega,by omega,?_⟩
  unfold Pair
  dsimp only
  rw [Nat.add_sub_of_le (by omega : k ≤ i),Nat.add_sub_of_le (by omega : k ≤ j)]
  refine ⟨p.1,p.2.1,fun r hr => ?_⟩
  rw [show k+(i-k+1+r)=i+1+r by omega,show k+(j-k+1+r)=j+1+r by omega]
  exact p.2.2 r (by omega)

theorem Fork.pre (h : Fork l (fun i => e (a+i))) : Fork l e := by
  intro n
  obtain ⟨i,j,u,v,p⟩ := h n
  refine ⟨a+i,a+j,by omega,by omega,p.1,p.2.1,?_⟩
  intro k hk
  simpa only [Nat.add_assoc] using p.2.2 k hk

theorem Fork.cons (h : Fork l e) (k : ℕ) : Fork l (HLRestartPrice.cons k e) := by
  apply Fork.pre (a:=1)
  simpa only [Nat.add_comm 1,HLRestartPrice.cons] using h

theorem Fork.big (h : Fork 3 e) (pos : ∀ i, 0<e i) (n : ℕ) :
    ∃ j, n ≤ j ∧ 2<e j := by
  obtain ⟨i,j,a,b,g⟩ := h n
  by_cases u : 2<e i
  · exact ⟨i,a,u⟩
  by_cases v : 2<e j
  · exact ⟨j,b,v⟩
  have p := g.1
  have t := g.2.1
  rcases (show e i = 1 ∧ e j=2 ∨ e i=2 ∧ e j=1 by have := pos i; have := pos j; omega)
    with ⟨c,d⟩|⟨c,d⟩ <;> rw [c,d] at t
  · exact False.elim ((by decide : (2:ZMod 3)^1≠2^2) t)
  exact False.elim ((by decide : (2:ZMod 3)^2≠2^1) t)

def test [Fact l.Prime] (two : (2:ZMod l) ≠ 0) : Test where
  holds f := Aperiodic l f ∧ Fork l f
  tail := fun h i => ⟨HLResidue.tail h.1 i,h.2.tail i⟩
  signed := fun s h => ⟨HLResidue.transfer two s h.1,Fork.signed two s h.2 h.1⟩

theorem stable [Fact l.Prime] (two : (2:ZMod l) ≠ 0) : Prefix (test two) :=
  fun h i => ⟨HLResidue.stable two h.1 i,h.2.cons i⟩

#print axioms Fork.tail
#print axioms Fork.pre
#print axioms Fork.cons
#print axioms Fork.big
#print axioms stable

end CollatzConjecture.HLLeftFork
