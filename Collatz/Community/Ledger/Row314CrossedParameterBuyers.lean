import Collatz.Community.Ledger.Row314CrossedWordProgressions
import Collatz.Community.Ledger.Row314CrossedSignBudget

namespace CollatzConjecture.Row314CrossedParameterBuyers
open Row314CrossedWordProgressions Row314CrossedWordTransport
open private meet from Collatz.Community.Ledger.Row314CrossedWordProgressions
set_option exponentiation.threshold 8192
set_option maxRecDepth 16000

/-- Pull a funded raw class back to the canonical natural buyer parameter, including its least lift. -/
theorem parameter_class {b m : ℕ} (small : b<9*m) (phase : b%9=1) (odd : m%2=1)
    (a k : ℕ) : ∃ r < m, ∀ u : ℕ, ∃ q : ℕ, 1+9*(a+2^k*(r+m*u))=b+9*m*q := by
  obtain ⟨j,h,contact⟩ := meet (b/9) a m k odd
  have splitb : 1+9*(b/9)=b := by omega
  let r := h%m
  have splith : r+m*(h/m)=h := Nat.mod_add_div h m
  let start := 1+9*(a+2^k*r)
  have shift (s : ℕ) : 1+9*(a+2^k*(r+m*s))=start+(9*m)*(2^k*s) := by
    dsimp [start]
    ring
  have base : b+(9*m)*j=start+(9*m)*(2^k*(h/m)) := calc
    _ = (1+9*(b/9))+(9*m)*j := by rw [splitb]
    _ = 1+9*(b/9+m*j) := by ring
    _ = 1+9*(a+2^k*h) := by rw [contact]
    _ = 1+9*(a+2^k*(r+m*(h/m))) := by rw [splith]
    _ = _ := shift _
  have modbase := congrArg (fun z : ℕ => z%(9*m)) base
  have same : b=start%(9*m) := by
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small] using modbase
  refine ⟨r,Nat.mod_lt _ (by omega),?_⟩
  intro u
  refine ⟨start/(9*m)+2^k*u,?_⟩
  have normal : b+(9*m)*(start/(9*m))=start := by
    simpa only [← same] using Nat.mod_add_div start (9*m)
  rw [shift,Nat.mul_add,← Nat.add_assoc,normal]

/-- A complete original even-buyer cofactor class for each compatible 181-letter word. -/
theorem three_original (p : ℕ × ℕ) (w : List (ℕ × ℕ))
    (good : ∀ z ∈ p::w, z ∈ letters) (phase : p.2%9=1) (length : (p::w).length=181) :
    ∃ r<3^3618, ∀ u : ℕ, ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
      Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(r+3^3618*u)) →
      ThreeLowPairRank.Q P (82+576*(r+3^3618*u)) := by
  obtain ⟨b,hb,path⟩ := entire_word (p::w) good
  rw [length] at hb path
  have modulus : (3^20)^181=9*3^3618 := by decide +kernel
  rw [modulus] at hb path
  obtain ⟨_,first⟩ := path 0
  have firstPhase : b%9=1 := by simpa using (first_residue first).trans phase
  obtain ⟨r,hr,forms⟩ := parameter_class hb firstPhase (by decide +kernel) 9 6
  refine ⟨r,hr,?_⟩
  intro u P inv below
  obtain ⟨q,hq⟩ := forms u
  have actual : 82+576*(r+3^3618*u)=b+9*3^3618*q := by
    calc
      _ = 1+9*(9+2^6*(r+3^3618*u)) := by ring
      _ = _ := hq
  obtain ⟨x,paid⟩ := path q
  have steps := paid.chain good
  rw [length,← actual] at steps
  exact Row314CrossedSignBudget.original inv steps below

#print axioms parameter_class
#print axioms three_original
end CollatzConjecture.Row314CrossedParameterBuyers
