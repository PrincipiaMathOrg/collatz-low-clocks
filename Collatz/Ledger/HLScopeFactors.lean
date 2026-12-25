import Collatz.Ledger.HLScopeMany
import Collatz.Ledger.HLFlatPrimitive

/-!
# Counting finite factors of a gap stream

Hot k is a discrete exponential lower bound. A fixed multiplicative loss
in the number of factors preserves it, without changing k.
-/

namespace CollatzConjecture.HLScopeFactors

open HLPriority HLRestartPrice
open HLScopeRange (Bounded)

variable {e f : Seq} {m n r i j k : ℕ}

def word (e : Seq) (n i : ℕ) (t : Fin n) := e (i+t)
abbrev Words (e : Seq) (n : ℕ) := Set.range (word e n)

def read (e : Seq) (n i : ℕ) : Words e n := ⟨word e n i,i,rfl⟩

noncomputable def count (e : Seq) (n : ℕ) := Nat.card (Words e n)

def Hot (k : ℕ) (e : Seq) :=
  0 < k ∧ Bounded e ∧ ∀ C : ℕ, ∃ n, C*2^n < count e (k*n)

theorem finite (h : Bounded e) (n : ℕ) : Finite (Words e n) := by
  obtain ⟨B,w⟩ := h
  let v (i : ℕ) (j : Fin n) : Fin (B+1) := ⟨e (i+j),Nat.lt_succ_of_le (w _)⟩
  have f := Set.finite_range (fun a : Fin n → Fin (B+1) => (fun j => (a j).val))
  apply Set.Finite.to_subtype
  apply f.subset
  rintro _ ⟨i,rfl⟩
  exact ⟨v i,rfl⟩

theorem get (h : read e n i=read e n j) (t : ℕ) (l : t < n) : e (i+t)=e (j+t) :=
  congrArg (fun x : Words e n => x.val ⟨t,l⟩) h

theorem agree (h : ∀ t, t < n → e (i+t)=e (j+t)) : read e n i=read e n j := by
  exact Subtype.ext (funext (fun t => h t.val t.isLt))

theorem code {T : Type} [Finite T] (q : ℕ → T)
    (det : ∀ i j, q i=q j → read e n i=read e n j) : count e n ≤ Nat.card T := by
  choose a p using (fun t : Words e n => t.property)
  have inj : Function.Injective (fun t => q (a t)) := by
    intro i j t
    apply Subtype.ext
    rw [← p i,← p j]
    exact congrArg Subtype.val (det _ _ t)
  exact Nat.card_le_card_of_injective _ inj

theorem mono (h : Bounded e) (l : m ≤ n) : count e m ≤ count e n := by
  have := finite h n
  exact code (read e n) (fun i j h => agree (fun t u => get h t (u.trans_le l)))

theorem append (h : Bounded e) (m n : ℕ) :
    count e (m+n) ≤ count e m * count e n := by
  have := finite h m
  have := finite h n
  unfold count
  rw [← Nat.card_prod]
  apply code (fun i => (read e m i,read e n (i+m)))
  intro i j w
  apply agree
  intro t l
  rcases lt_or_ge t m with v|v
  · exact get (congrArg Prod.fst w) t v
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact get (congrArg Prod.snd w) r (by omega)

theorem Hot.transport (h : Hot k e) (b : Bounded f) {M : ℕ}
    (c : ∀ n, count e n ≤ M * count f n) : Hot k f := by
  refine ⟨h.1,b,fun C => ?_⟩
  obtain ⟨n,l⟩ := h.2.2 (M*C)
  refine ⟨n,?_⟩
  rw [Nat.mul_assoc] at l
  exact Nat.lt_of_mul_lt_mul_left (l.trans_le (c _))

theorem Hot.tail (h : Hot k e) (i : ℕ) : Hot k (fun n => e (i+n)) := by
  obtain ⟨B,g⟩ := h.2.1
  have b : Bounded (fun n => e (i+n)) := ⟨B,fun n => g _⟩
  apply h.transport b (M:=count e i)
  intro n
  have := finite h.2.1 i
  have := finite b n
  unfold count
  rw [← Nat.card_prod]
  apply code (fun j => (read e i j,read (fun n => e (i+n)) n j))
  intro j l t
  apply agree
  intro m v
  rcases lt_or_ge m i with s|s
  · exact get (congrArg Prod.fst t) m s
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le s
  rw [show j+(i+r)=i+(j+r) by omega,show l+(i+r)=i+(l+r) by omega]
  exact get (congrArg Prod.snd t) r (by omega)

theorem Hot.cons (h : Hot k e) (i : ℕ) : Hot k (HLRestartPrice.cons i e) := by
  obtain ⟨B,g⟩ := h.2.1
  have b : Bounded (HLRestartPrice.cons i e) := by
    refine ⟨max B i,?_⟩
    rintro (_|n)
    · exact le_max_right _ _
    exact (g n).trans (le_max_left _ _)
  apply h.transport b (M:=1)
  intro n
  have := finite b n
  rw [one_mul]
  apply code (fun j => read (HLRestartPrice.cons i e) n (j+1))
  intro j l t
  apply agree
  intro m v
  have w := get t m v
  rw [show j+1+m=j+m+1 by omega,show l+1+m=l+m+1 by omega] at w
  exact w

theorem power (k : ℕ) : k*(2*k+1)+1 ≤ 2^(2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
    nlinarith only [ih,Nat.zero_le k,Nat.le_mul_self k]

theorem slow (h : Bounded e) (c : count e (k*r) ≤ 2^r) (pr : 0 < r) (n : ℕ) :
    count e (k*n) ≤ 2^r*2^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n r with l|l
    · exact ((mono h (Nat.mul_le_mul_left k l)).trans c).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have a := ih (n-r) (by omega)
    have b := append h (k*(n-r)) (k*r)
    rw [← Nat.mul_add,Nat.sub_add_cancel l.le] at b
    apply b.trans
    apply (Nat.mul_le_mul a c).trans
    rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel l.le]

theorem cold (h : Bounded f) {M : ℕ}
    (c : ∀ n, count e n ≤ M*count f n)
    (p : count f (k*(2*k+1)) ≤ k*(2*k+1)+1) : ¬ Hot k e := by
  intro hot
  obtain ⟨n,t⟩ := hot.2.2 (M*2^(2*k+1))
  rw [Nat.mul_assoc] at t
  exact (not_le_of_gt t) ((c _).trans (Nat.mul_le_mul_left _ (slow h (p.trans (power k)) (by omega) n)))

#print axioms finite
#print axioms code
#print axioms append
#print axioms Hot.transport
#print axioms Hot.tail
#print axioms Hot.cons
#print axioms cold

end CollatzConjecture.HLScopeFactors
