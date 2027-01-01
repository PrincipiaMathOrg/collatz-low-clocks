import Collatz.Community.Ledger.OneFamilySparseTwoSiblings

namespace CollatzConjecture.OneFamilySparseSplitSources
open private contact label from Collatz.Community.Ledger.OneFamilySparseTwoSiblings

inductive Header | q6159 | q12184 | q12186 deriving DecidableEq

def head : Header → ℕ
  | .q6159 => 867327
  | .q12184 => 535551
  | .q12186 => 701439

def source (r : Header) (t : ℕ) : ℕ := head r + 497664*t

def profile : Header → Bool → ℕ × ℕ × ℕ
  | .q6159, false => (685295, 786432, 18)
  | .q6159, true => (1023743, 746496, 10)
  | .q12184, false => (423151, 786432, 18)
  | .q12184, true => (774911, 746496, 10)
  | .q12186, false => (526079, 746496, 10)
  | .q12186, true => (947439, 786432, 18)

def bit (odd : Bool) : ℕ := if odd then 1 else 0

theorem cell (r : Header) (odd : Bool) (v : ℕ) :
    let m := source r (bit odd + 2*v)
    let p := profile r odd
    let y := p.1 + p.2.1*v
    0 < y ∧ y < m ∧ shortcutStep^[12] m = shortcutStep^[p.2.2] y := by
  dsimp only
  have addr : source r (bit odd + 2*v) = (head r + 497664*bit odd) + 995328*v := by
    unfold source
    ring
  rw [addr]
  constructor
  · cases r <;> cases odd <;> simp [profile]
  constructor
  · cases r <;> cases odd <;> simp [profile, head, bit] <;> omega
  · cases r <;> cases odd <;> apply contact <;> decide +kernel

theorem ordinary (r : Header) (t : ℕ) :
    ∃ y j, 0 < y ∧ y < source r t ∧ shortcutStep^[12] (source r t) = shortcutStep^[j] y := by
  let odd := decide (t % 2 = 1)
  have rebase : t = bit odd + 2*(t/2) := by
    by_cases h : t % 2 = 1 <;> simp [bit, odd, h] <;> omega
  obtain ⟨pos, earlier, meeting⟩ := cell r odd (t/2)
  rw [←rebase] at earlier meeting
  exact ⟨_,_,pos,earlier,meeting⟩

theorem cannot_be_first {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (r : Header) (t : ℕ) (prior : ∀ y, 0 < y → y < source r t → P y) : P (source r t) := by
  obtain ⟨y,j,pos,earlier,meeting⟩ := ordinary r t
  exact (label inv 12 _).mpr (meeting ▸ (label inv j _).mp (prior y pos earlier))

#print axioms ordinary
#print axioms cannot_be_first
end CollatzConjecture.OneFamilySparseSplitSources
