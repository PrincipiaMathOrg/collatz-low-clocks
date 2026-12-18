import Collatz.Community.Ledger.Row314M331PaidClasses

namespace CollatzConjecture.Row314M331WordDisjoint
open Row314M331PairedWords (words)
open Row314M331TritDispatch (Realizes finalDonor terminal)

set_option maxRecDepth 15000

private def tagged (w : ℕ × ℕ) : Bool :=
  decide (w.2 < 3^19 ∧ w.2 % 9 = 8)

private def separates (w v : ℕ × ℕ) : Bool :=
  decide (w.2 = v.2 → w = v)

private theorem letters_tagged : words.all tagged = true := by decide +kernel

private theorem letters_separate : words.all (fun w => words.all (separates w)) = true := by
  decide +kernel

private theorem tag {w : ℕ × ℕ} (mem : w ∈ words) : w.2 < 3^19 ∧ w.2 % 9 = 8 :=
  of_decide_eq_true (List.all_eq_true.mp letters_tagged w mem)

private theorem same_letter {w v : ℕ × ℕ} (hw : w ∈ words) (hv : v ∈ words)
    (eq : w.2 = v.2) : w = v :=
  (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp letters_separate w hw) v hv)) eq

/-- The terminal-to-donor itinerary has a unique stopping residue. -/
private inductive ReversePath : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | stop {d : ℕ} : d%9 = 1 → ReversePath d [] d
  | step {a b q : ℕ} {ws : List (ℕ × ℕ)} {d : ℕ} :
    (a,b) ∈ words → ReversePath (a+2^30*q) ws d →
    ReversePath (b+3^19*q) ((a,b)::ws) d

private theorem extend_path {ws : List (ℕ×ℕ)} {x c d : ℕ} {past : List (ℕ×ℕ)}
    (ok : ∀ w ∈ ws, w ∈ words) (h : Realizes ws x c) (old : ReversePath x past d) :
    ReversePath c (ws.reverse ++ past) d := by
  induction ws generalizing x past with
  | nil =>
    change x = c at h
    subst x
    simpa using old
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    obtain ⟨q,rfl,rest⟩ := h
    have last : ReversePath (b+3^19*q) ((a,b)::past) d :=
      .step (ok _ (by simp)) old
    have back := ih (fun w hw => ok w (List.mem_cons_of_mem _ hw)) rest last
    simpa [List.reverse_cons,List.append_assoc] using back

private theorem reverse_unique {x : ℕ} {ws : List (ℕ×ℕ)} {d : ℕ}
    (p : ReversePath x ws d) :
    ∀ {y : ℕ} {vs : List (ℕ×ℕ)} {e : ℕ}, x = y → ReversePath y vs e → ws = vs ∧ d = e := by
  induction p with
  | stop stop_d =>
    intro y vs e eq other
    cases other with
    | stop _ => exact ⟨rfl,eq⟩
    | step mem _ =>
      obtain ⟨_,res⟩ := tag mem
      change _ % 9 = 8 at res
      omega
  | @step a b q ws d mem prev ih =>
    intro y vs e eq other
    obtain ⟨hb,br⟩ := tag mem
    change b < 3^19 at hb
    change b % 9 = 8 at br
    cases other with
    | stop end_e => omega
    | @step a' b' q' tail e' mem' prev' =>
      obtain ⟨hb',_⟩ := tag mem'
      change b' < 3^19 at hb'
      have bb : b = b' := by omega
      have letter : (a,b) = (a',b') := same_letter mem mem' bb
      have aa : a = a' := congrArg Prod.fst letter
      have qq : q = q' := by omega
      obtain ⟨tails,donors⟩ := ih (show a+2^30*q = a'+2^30*q' by rw [aa,qq]) prev'
      exact ⟨by rw [letter,tails],donors⟩

/-- At any given endpoint, valid itineraries started at 1 modulo 9 have unique words
and a unique physical donor, with no common-length premise. -/
theorem unique {ws vs : List (ℕ×ℕ)} {d e c : ℕ}
    (ws_ok : ∀ w ∈ ws, w ∈ words) (vs_ok : ∀ w ∈ vs, w ∈ words)
    (d_one : d%9=1) (e_one : e%9=1)
    (p : Realizes ws d c) (q : Realizes vs e c) : ws=vs ∧ d=e := by
  have from_d : ReversePath c ws.reverse d := by simpa using extend_path ws_ok p (.stop d_one)
  have from_e : ReversePath c vs.reverse e := by simpa using extend_path vs_ok q (.stop e_one)
  obtain ⟨eq,donors⟩ := reverse_unique from_d rfl from_e
  exact ⟨by simpa using congrArg List.reverse eq,donors⟩

/-- At a common connector the first terminal, remaining words, and licensed
Carry parameter determine a disjoint family even across different depths. -/
theorem carry_unique {ws vs : List (ℕ×ℕ)} {d e c : ℕ}
    (ws_ok : ∀ w ∈ ws, w ∈ words) (vs_ok : ∀ w ∈ vs, w ∈ words)
    (p : Realizes (terminal::ws) (finalDonor d) c)
    (q : Realizes (terminal::vs) (finalDonor e) c) : ws=vs ∧ d=e := by
  have t : terminal ∈ words := by decide +kernel
  have add (ls : List (ℕ×ℕ)) (h : ∀ w ∈ ls, w ∈ words) :
      ∀ w ∈ terminal::ls, w ∈ words := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact t
    · exact h _ hw
  obtain ⟨lists,same⟩ := unique (add _ ws_ok) (add _ vs_ok)
    (show finalDonor d%9=1 by dsimp [finalDonor]; omega)
    (show finalDonor e%9=1 by dsimp [finalDonor]; omega) p q
  have tails := congrArg List.tail lists
  exact ⟨by simpa using tails, by dsimp [finalDonor] at same; omega⟩

/-- Two accepted address classes at the same physical owner parameter have the same itinerary. -/
theorem address_unique {ws vs : List (ℕ×ℕ)} {s : ℕ}
    (ws_ok : ∀ w ∈ ws, w ∈ words) (vs_ok : ∀ w ∈ vs, w ∈ words)
    (left : Row314M331PaidClasses.Address ws s)
    (right : Row314M331PaidClasses.Address vs s) : ws=vs := by
  obtain ⟨v,d,hs,p⟩ := left
  obtain ⟨v',e,hs',q⟩ := right
  have same_v : v'=v := by omega
  subst v'
  exact (carry_unique ws_ok vs_ok p q).1

end CollatzConjecture.Row314M331WordDisjoint
