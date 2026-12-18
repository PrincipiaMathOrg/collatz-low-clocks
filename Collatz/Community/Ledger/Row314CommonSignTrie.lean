import Collatz.Community.Ledger.Row314OriginalTernaryCover

namespace CollatzConjecture.Row314CommonSignTrie
open Row314OriginalTernaryCover

structure Ticket where
  id : Nat
  residue : Nat
  modulus : Nat
  signs : Nat
  deriving DecidableEq

def Ticket.grant (a : Ticket) : Grant :=
  ⟨a.residue, a.modulus, a.signs.testBit⟩

def Ticket.score (a : Ticket) (base stride : Nat) : Nat :=
  if 0 < a.modulus ∧ base % a.modulus = a.residue ∧ stride % a.modulus = 0 then a.signs else 0

private theorem admits {a : Ticket} {b d i : Nat}
    (ok : (a.score b d).testBit i = true) (n : Nat) :
    Applies a.grant i (b+d*n) := by
  unfold Ticket.score at ok
  split at ok
  · rename_i valid
    obtain ⟨pos, rb, step⟩ := valid
    refine ⟨pos,ok,?_⟩
    change (b+d*n)%a.modulus=a.residue
    rw [Nat.add_mod, Nat.mul_mod, step, Nat.zero_mul]
    simpa using rb
  · simp at ok

def localScore (base stride : Nat) : List Ticket → Nat
  | [] => 0
  | a :: xs => a.score base stride ||| localScore base stride xs

private theorem findLocal {b d i : Nat} (xs : List Ticket)
    (ok : (localScore b d xs).testBit i = true) (n : Nat) :
    ∃ a ∈ xs, Applies a.grant i (b+d*n) := by
  induction xs with
  | nil => simp [localScore] at ok
  | cons a xs ih =>
    simp only [localScore, Nat.testBit_or, Bool.or_eq_true] at ok
    rcases ok with first | later
    · exact ⟨a,List.mem_cons_self,admits first n⟩
    · obtain ⟨z,m,h⟩ := ih later
      exact ⟨z,List.mem_cons_of_mem _ m,h⟩

inductive Trie where
  | leaf (xs : List Ticket)
  | split (xs : List Ticket) (zero one two : Trie)

def Trie.score : Trie → Nat → Nat → Nat
  | .leaf xs, b, d => localScore b d xs
  | .split xs a c e, b, d =>
    localScore b d xs ||| (a.score b (3*d) &&& (c.score (b+d) (3*d) &&& e.score (b+d+d) (3*d)))

def Trie.Contains : Trie → Ticket → Prop
  | .leaf xs, g => g ∈ xs
  | .split xs a c e, g => g ∈ xs ∨ a.Contains g ∨ c.Contains g ∨ e.Contains g

theorem Trie.sound (t : Trie) {b d i : Nat}
    (ok : (t.score b d).testBit i = true) (n : Nat) :
    ∃ g, t.Contains g ∧ Applies g.grant i (b+d*n) := by
  induction t generalizing b d n with
  | leaf xs => exact findLocal xs ok n
  | split xs a c e ha hc he =>
    simp only [Trie.score,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with here | ⟨h0,h1,h2⟩
    · obtain ⟨g,h,p⟩ := findLocal xs here n
      exact ⟨g,Or.inl h,p⟩
    · have lift : b+d*n = b+d*(n%3)+(3*d)*(n/3) := by
        calc
          b+d*n = b+d*(n%3 + 3*(n/3)) := congrArg (fun x => b+d*x) (Nat.mod_add_div n 3).symm
          _ = _ := by simp only [Nat.mul_add,Nat.add_assoc,Nat.mul_assoc,Nat.mul_left_comm]
      rcases Nat.lt_trichotomy (n%3) 1 with z | o | v
      · have z' : n%3=0 := by omega
        obtain ⟨g,h,p⟩ := ha h0 (n/3)
        exact ⟨g,Or.inr (Or.inl h),by simpa [lift,z'] using p⟩
      · obtain ⟨g,h,p⟩ := hc h1 (n/3)
        exact ⟨g,Or.inr (Or.inr (Or.inl h)),by simpa [lift,o] using p⟩
      · have v' : n%3=2 := by omega
        obtain ⟨g,h,p⟩ := he h2 (n/3)
        exact ⟨g,Or.inr (Or.inr (Or.inr h)),by simpa [lift,v',Nat.mul_succ,Nat.add_assoc] using p⟩

theorem Trie.useTickets (t : Trie) {b d i signs : Nat}
    (full : t.score b d = 2^signs-1) (valid : i<signs) {Paid : Nat → Prop}
    (price : ∀ g n, t.Contains g → Applies g.grant i n → Paid n) (n : Nat) :
    Paid (b+d*n) := by
  have ok : (t.score b d).testBit i = true := by
    rw [full,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true valid
  obtain ⟨g,h,domain⟩ := t.sound ok n
  exact price g _ h domain

#print axioms Trie.useTickets
end CollatzConjecture.Row314CommonSignTrie
