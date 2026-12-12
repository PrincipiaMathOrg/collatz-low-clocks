import Collatz.Community.Ledger.RegistryBallotWords

/-! A dynamic count with a separately specified terminal test includes
the empty word when the terminal test accepts weight zero. -/
namespace CollatzConjecture.RegistryEndpointCounts
open RegistryBallotWords FullHorizonOccupancy FullHorizonShare

def terminalGate (g : Gate) (m : ℕ) (e : ℕ → Bool) : Gate :=
  fun i k => g i k && (if i=m then e k else true)

noncomputable def selected (g : Gate) (m : ℕ) (e : ℕ → Bool) : Finset (List Bool) := by
  classical
  exact (family g m).filter fun w => e (w.count true)=true

def count (g : Gate) (m : ℕ) (e : ℕ → Bool) : ℕ :=
  if m=0 then if e 0 then 1 else 0 else (ballotRow (terminalGate g m e) m).sum

theorem mem_selected {g : Gate} {m : ℕ} {e : ℕ → Bool} {w : List Bool} :
    w ∈ selected g m e ↔ w.length=m ∧ Pass g w ∧ e (w.count true)=true := by
  classical
  simp only [selected,Finset.mem_filter,mem_family,and_assoc]

theorem card_selected (g : Gate) (m : ℕ) (e : ℕ → Bool) : (selected g m e).card=count g m e := by
  classical
  by_cases zero : m=0
  · subst m
    by_cases yes : e 0=true
    · have val : selected g 0 e={[]} := by
        ext w
        rw [mem_selected,Finset.mem_singleton]
        constructor
        · rintro ⟨len,_,_⟩; exact List.length_eq_zero_iff.mp len
        · rintro rfl;exact ⟨rfl,by intro i ip le;simp at le;omega,by simpa using yes⟩
      simp [val,count,yes]
    · have val : selected g 0 e=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w mem
        obtain ⟨len,_,hit⟩ := mem_selected.mp mem
        obtain rfl := List.length_eq_zero_iff.mp len
        exact yes (by simpa using hit)
      simp [val,count,yes]
  have same : selected g m e=family (terminalGate g m e) m := by
    ext w
    rw [mem_selected,mem_family]
    constructor
    · rintro ⟨len,ok,endp⟩
      refine ⟨len,?_⟩
      intro i ip hi
      simp only [terminalGate,Bool.and_eq_true]
      refine ⟨ok i ip hi,?_⟩
      by_cases last : i=m
      · subst i;simpa [←len] using endp
      · simp [last]
    · rintro ⟨len,ok⟩
      refine ⟨len,?_,?_⟩
      · intro i ip hi
        exact (Bool.and_eq_true_iff.mp (ok i ip hi)).1
      · have term := (Bool.and_eq_true_iff.mp (ok m (by omega) len.ge)).2
        simpa [←len] using term
  rw [same,family_card]
  simp only [count,zero,if_false,tot,sum_ballotRow]

end CollatzConjecture.RegistryEndpointCounts
