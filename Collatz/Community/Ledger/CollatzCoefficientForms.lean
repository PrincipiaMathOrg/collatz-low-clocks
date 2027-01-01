import Mathlib.Init

namespace CollatzConjecture.CoefficientForms

def shortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n/2 else (3*n+1)/2

def upper (n : Nat) := 9*n-1

/-- The coefficient at zero can be discarded. All the assertions about
constancy and nonconstancy refer to strictly positive coefficients. -/
def Invariant (a : Nat → Bool) : Prop :=
  ∀ n, a n = a (shortcut n)

/-- Coefficient sections of a formal series over the two-element field. -/
theorem section_equations (a : Nat → Bool) :
    Invariant a ↔ (∀ n, a (2*n) = a n) ∧ (∀ n, a (2*n+1) = a (3*n+2)) := by
  have e (n : Nat) : shortcut (2*n) = n := by unfold shortcut; split <;> omega
  have o (n : Nat) : shortcut (2*n+1) = 3*n+2 := by unfold shortcut; split <;> omega
  constructor
  · intro h
    exact ⟨fun n => (h (2*n)).trans (congrArg a (e n)),
      fun n => (h (2*n+1)).trans (congrArg a (o n))⟩
  · intro ⟨he,ho⟩ n
    by_cases p : n%2=0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
      simpa only [e] using he m
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
      simpa only [o] using ho m

/-- Finite forward reachability of 1. -/
inductive Hits : Nat → Prop where
  | one : Hits 1
  | before {n} : Hits (shortcut n) → Hits n

theorem hits_step (n : Nat) : Hits n ↔ Hits (shortcut n) := by
  constructor
  · intro h
    cases h with
    | one => exact Hits.before (by exact Hits.one)
    | before h => exact h
  · exact Hits.before

/-- A nonconstant invariant series exists exactly when some positive input
fails to reach 1. The witness uses one coefficient per positive integer. -/
theorem separating_series_iff :
    (∃ a : Nat → Bool, Invariant a ∧ ∃ n, 0<n ∧ a n ≠ a 1) ↔
    (∃ n, 0<n ∧ ¬Hits n) := by
  classical
  constructor
  · rintro ⟨a,ha,n,hn,hne⟩
    refine ⟨n,hn,fun hit => hne ?_⟩
    clear hn hne
    induction hit with
    | one => rfl
    | before _ ih => exact (ha _).trans ih
  · rintro ⟨n,hn,h⟩
    refine ⟨fun k => decide (Hits k), ?_, n, hn, ?_⟩
    · intro k
      exact congrArg (fun p : Prop => decide p) (propext (hits_step k))
    · simp only [h, Hits.one, decide_false, decide_true]
      decide

/-- allow c specifies the exact set of admitted cheaper comparisons at
one fixed buyer. There is no change of budget along a path. -/
inductive Joined (allow : Nat → Prop) : Nat → Nat → Prop where
  | refl (n) : Joined allow n n
  | step (n) : Joined allow n (shortcut n)
  | gate {c} : allow c → Joined allow c (upper c)
  | symm {x y} : Joined allow x y → Joined allow y x
  | trans {x y z} : Joined allow x y → Joined allow y z → Joined allow x z

def Funded (allow : Nat → Prop) (a : Nat → Bool) : Prop :=
  Invariant a ∧ ∀ c, allow c → a c = a (upper c)

theorem constant_on_path {allow a x y} (f : Funded allow a) (p : Joined allow x y) :
    a x = a y := by
  induction p with
  | refl => rfl
  | step n => exact f.1 n
  | gate h => exact f.2 _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private noncomputable def indicator (allow : Nat → Prop) (x n : Nat) : Bool :=
  @decide (Joined allow x n) (Classical.propDecidable _)

private theorem indicator_funded (allow : Nat → Prop) (x : Nat) :
    Funded allow (indicator allow x) := by
  classical
  have same {y z} (p : Joined allow y z) : indicator allow x y = indicator allow x z := by
    have eq : Joined allow x y ↔ Joined allow x z :=
      ⟨fun h => h.trans p,fun h => h.trans p.symm⟩
    exact congrArg (fun q : Prop => decide q) (propext eq)
  exact ⟨fun n => same (.step n),fun _ h => same (.gate h)⟩

private theorem three_pairings {allow a b c d}
    (law : ∀ f, Funded allow f → (f a = f b ↔ f c = f d)) :
    (Joined allow a b ∧ Joined allow c d) ∨
    (Joined allow a c ∧ Joined allow b d) ∨ (Joined allow a d ∧ Joined allow b c) := by
  classical
  have test (x : Nat) := law (indicator allow x) (indicator_funded allow x)
  have self (x : Nat) : Joined allow x x := .refl x
  by_cases ab : Joined allow a b
  · left
    have cd := (test c).mp (constant_on_path (indicator_funded allow c) ab)
    exact ⟨ab, by simpa [indicator, self] using cd.symm⟩
  · right
    have parity := test a
    by_cases ac : Joined allow a c
    · left
      have bp := test b
      have bc : ¬Joined allow b c := fun p => ab (ac.trans p.symm)
      have ba : ¬Joined allow b a := fun p => ab p.symm
      exact ⟨ac, by apply Classical.byContradiction; intro no; simp [indicator, self, ba, bc, no] at bp⟩
    · right
      have ad : Joined allow a d := by
        apply Classical.byContradiction; intro no; simp [indicator, self, ab, ac, no] at parity
      have bp := test b
      have bd : ¬Joined allow b d := fun p => ab (ad.trans p.symm)
      have ba : ¬Joined allow b a := fun p => ab p.symm
      exact ⟨ad, by apply Classical.byContradiction; intro no; simp [indicator, self, ba, bd, no] at bp⟩

/-- Exact completeness of finite funded paths for a four-coefficient relation
in the unrestricted invariant coefficient space at a single original wallet. -/
theorem four_point_iff {allow : Nat → Prop} (a b c d : Nat) :
    (∀ f, Funded allow f → (f a = f b ↔ f c = f d)) ↔
      (Joined allow a b ∧ Joined allow c d) ∨
      (Joined allow a c ∧ Joined allow b d) ∨
      (Joined allow a d ∧ Joined allow b c) := by
  constructor
  · exact three_pairings
  · intro pairs f hf
    rcases pairs with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
    · exact ⟨fun _ => constant_on_path hf q,fun _ => constant_on_path hf p⟩
    · rw [constant_on_path hf p,constant_on_path hf q]
    · rw [constant_on_path hf p,constant_on_path hf q]
      exact eq_comm

end CollatzConjecture.CoefficientForms


namespace CollatzConjecture.Row314FourTermTrace

/-- At parameter a the two physical integers are a + 1 and 9a + 8.
Two applications of the upper-arm map replace a by 70 + 81a. -/
def argument (a : Nat) : Nat → Nat
  | 0 => a
  | i+1 => 70 + 81 * argument a i

private def address (a : Nat) : Nat → Nat
  | 0 => a % 512
  | i+1 => (70 + 81 * address a i) % 512

private theorem mod_argument (a i : Nat) :
    argument a i % 512 = address a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [argument, address]
    omega

private theorem address_congr {a b : Nat} (h : a % 512 = b % 512) (i : Nat) :
    address a i = address b i := by
  induction i with
  | zero => exact h
  | succ i ih => simp only [address, ih]

def length (i : Fin 8) : Nat := #[142,46,206,110,14,174,78,238][i]

private theorem all_addresses :
    ∀ i : Fin 8, address (81 + 576*i.val) (length i) = 293 := by decide +kernel

/-- The two-step orbit of the comparison's lower physical argument, minus one. -/
def start (t i : Nat) : Nat := argument (81 + 576*t) i

/-- Agreement between the two physical labels at a single stage. -/
def agree (P : Nat → Prop) (t i : Nat) : Prop :=
  P (start t i + 1) ↔ P (9 * start t i + 8)

def count (t : Nat) : Nat := length ⟨t % 8, Nat.mod_lt _ (by decide)⟩

/-- One physical clock-nine comparison per caller ends the trace. -/
theorem end_address (t : Nat) : start t (count t) % 512 = 293 := by
  unfold start count
  rw [mod_argument]
  let i : Fin 8 := ⟨t%8, Nat.mod_lt _ (by decide)⟩
  have h : (81 + 576*t)%512 = (81 + 576*i.val)%512 := by dsimp [i]; omega
  exact (address_congr h (length i)).trans (all_addresses i)

/-- Under the four-label law at the original wallet, transport agreement back
from the funded endpoint. Each transition is required only on this caller's
finite chain. No hypothesis is taken at a new wallet. -/
theorem pay (P : Nat → Prop) (t : Nat)
    (terminal : ∀ z : Nat, P (294 + 512*z) ↔ P (2645 + 4608*z))
    (trace : ∀ i, i < count t → (agree P t i ↔ agree P t (i+1))) :
    P (82 + 576*t) ↔ P (9*(82 + 576*t)-1) := by
  have go (i : Nat) (hi : i ≤ count t) : agree P t 0 ↔ agree P t i := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih => exact (ih (by omega)).trans (trace i (by omega))
  have hend : agree P t (count t) := by
    have h := end_address t
    let z := start t (count t) / 512
    have lo : start t (count t) + 1 = 294 + 512*z := by dsimp [z]; omega
    have high : 9*start t (count t) + 8 = 2645 + 4608*z := by dsimp [z]; omega
    simpa only [agree, lo, high] using terminal z
  have h := (go (count t) (Nat.le_refl _)).mpr hend
  change P ((81+576*t)+1) ↔ P (9*(81+576*t)+8) at h
  have h1 : (81+576*t)+1 = 82+576*t := by omega
  have h2 : 9*(81+576*t)+8 = 9*(82+576*t)-1 := by omega
  simpa only [h1, h2] using h

private theorem clock_nine (P : Nat → Prop)
    (inv : ∀ n, P n ↔ P (CoefficientForms.shortcut n)) (z : Nat) :
    P (294 + 512*z) ↔ P (2645 + 4608*z) := by
  have link (a b c d : Nat) (h : CoefficientForms.shortcut (a+b*z) = c+d*z) :
      P (a+b*z) ↔ P (c+d*z) := by rw [← h]; exact inv _
  have lower : P (294+512*z) ↔ P (47+81*z) :=
    calc
      P (294+512*z) ↔ P (147+256*z) := link 294 512 147 256
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (221+384*z) := link 147 256 221 384
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (332+576*z) := link 221 384 332 576
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (166+288*z) := link 332 576 166 288
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (83+144*z) := link 166 288 83 144
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (125+216*z) := link 83 144 125 216
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (188+324*z) := link 125 216 188 324
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (94+162*z) := link 188 324 94 162
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (47+81*z) := link 94 162 47 81
        (by unfold CoefficientForms.shortcut; split <;> omega)
  have upper : P (2645+4608*z) ↔ P (47+81*z) :=
    calc
      P (2645+4608*z) ↔ P (3968+6912*z) := link 2645 4608 3968 6912
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (1984+3456*z) := link 3968 6912 1984 3456
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (992+1728*z) := link 1984 3456 992 1728
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (496+864*z) := link 992 1728 496 864
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (248+432*z) := link 496 864 248 432
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (124+216*z) := link 248 432 124 216
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (62+108*z) := link 124 216 62 108
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (31+54*z) := link 62 108 31 54
        (by unfold CoefficientForms.shortcut; split <;> omega)
      _ ↔ P (47+81*z) := link 31 54 47 81
        (by unfold CoefficientForms.shortcut; split <;> omega)
  exact lower.trans upper.symm

/-- The four-label identity need only hold for the explicitly bounded stages.
The invariant hypothesis alone proves the terminal agreement. -/
theorem pay_at_original (P : Nat → Prop) (t : Nat)
    (inv : ∀ n, P n ↔ P (CoefficientForms.shortcut n))
    (trace : ∀ i, i < count t → (agree P t i ↔ agree P t (i+1))) :
    P (82 + 576*t) ↔ P (9*(82 + 576*t)-1) :=
  pay P t (clock_nine P inv) trace

end CollatzConjecture.Row314FourTermTrace


#print axioms CollatzConjecture.CoefficientForms.four_point_iff
#print axioms CollatzConjecture.CoefficientForms.separating_series_iff
#print axioms CollatzConjecture.Row314FourTermTrace.pay_at_original
