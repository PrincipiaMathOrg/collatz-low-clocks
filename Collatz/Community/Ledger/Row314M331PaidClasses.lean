import Collatz.Community.Ledger.Row314M331PairedWords
import Collatz.Community.Ledger.Row314M331TritDispatch

namespace CollatzConjecture.Row314M331PaidClasses

open Row314M331MiddleDonor (owner issuer stock)
open Row314M331PairedWords (words ArithmeticChain connector)
open Row314M331TritDispatch (terminal Realizes)
open Row314CommonRank (Paid)

private theorem word_bounds : words.all (fun p => decide (p.2 < 3^19)) = true := by decide +kernel
private theorem last_allowed : terminal ∈ words := by decide +kernel

/-- An original parameter whose connector and final Carry support precisely this itinerary. -/
def Address (letters : List (ℕ×ℕ)) (s : ℕ) : Prop :=
  ∃ v d, s = 18+27*v ∧ Realizes (terminal::letters) (Row314M331ReturnLicence.donor d) (connector v)

/-- Closing a specified itinerary uses just one original-stock purchase, for all
    natural cofactors, including the first member of the congruence class. -/
theorem full_class (letters : List (ℕ×ℕ)) (allowed : ∀ w ∈ letters, w ∈ words) :
    ∃ s₀ < 3^(19*letters.length+37), ∀ n, Address letters (s₀+3^(19*letters.length+37)*n) := by
  have bound (w) (hw : w ∈ letters) : w.2 < 3^19 :=
    of_decide_eq_true (List.all_eq_true.mp word_bounds w (allowed w hw))
  obtain ⟨r,hr,all⟩ := Row314M331TritDispatch.carry_class letters bound
  let m := (3^19)^letters.length*3^34
  have period : 3^(19*letters.length+37)=27*m := by
    dsimp [m]
    rw [pow_add, pow_mul]
    ring
  refine ⟨18+27*r, by rw [period]; change r < m at hr; omega, ?_⟩
  intro n
  obtain ⟨d,chain⟩ := all n
  refine ⟨r+m*n,d,?_,chain⟩
  rw [period]
  ring

private theorem to_arithmetic {ws : List (ℕ×ℕ)} {x y : ℕ}
    (h : Realizes ws x y) (allowed : ∀ w ∈ ws, w ∈ words) :
    ArithmeticChain ws.length x y := by
  induction ws generalizing x with
  | nil => exact h
  | cons w tail ih =>
    obtain ⟨a,b⟩ := w
    obtain ⟨q,e,rest⟩ := h
    exact ⟨a,b,q,allowed (a,b) (by simp),e,ih rest (fun x hx => allowed x (List.mem_cons_of_mem _ hx))⟩

theorem pays {letters : List (ℕ×ℕ)} {s : ℕ} (allowed : ∀ w ∈ letters, w ∈ words)
    (address : Address letters s) : Paid stock (issuer s) := by
  obtain ⟨v,d,rfl,chain⟩ := address
  apply Row314M331PairedWords.paid (k:=letters.length+1) (d:=d)
  apply to_arithmetic (ws:=terminal::letters) chain
  intro w hw
  rcases List.mem_cons.mp hw with h | h
  · simpa [h] using last_allowed
  · exact allowed w h

/-- For each word of length k, seal it with the designated Carry and obtain
    an entire original M331 payment progression at exact modulus 3^(19k+37). -/
theorem paid_progression (letters : List (ℕ×ℕ)) (allowed : ∀ w ∈ letters, w ∈ words) :
    ∃ s₀ < 3^(19*letters.length+37), ∀ n, Paid stock (issuer (s₀+3^(19*letters.length+37)*n)) := by
  obtain ⟨r,hr,h⟩ := full_class letters allowed
  exact ⟨r,hr,fun n => pays allowed (h n)⟩

end CollatzConjecture.Row314M331PaidClasses
