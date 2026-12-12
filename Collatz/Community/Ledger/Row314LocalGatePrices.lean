import Collatz.Community.Ledger.Row314SmallerPaths

namespace CollatzConjecture.Row314LocalGatePrices
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open Row314SmallerPaths (Book Smaller)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private live from Collatz.Community.Ledger.Row314SmallerPaths

private theorem path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (Smaller f g)) = true) (links : connects x gs y = true)
    (t : ℕ) (buy : ∀ g ∈ gs, Q P (value g.form t)) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true links
    rw [eq]
  | cons g gs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨entry,tail⟩ := Bool.and_eq_true_iff.mp links
    have e : x=g.entry := of_decide_eq_true entry
    rw [e]
    obtain ⟨rf,prec,_,_⟩ := of_decide_eq_true first
    have source : 0<g.form.constant := by have := rf.2.1; omega
    obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) source prec
    have forward := (left.symm.trans (buy g (List.mem_cons_self ..))).trans right
    have labels : P (value g.entry t) ↔ P (value g.exit t) := by
      cases h : g.backwards
      · simpa [Gate.entry, Gate.exit, h] using forward
      · simpa [Gate.entry, Gate.exit, h] using forward.symm
    exact labels.trans (ih rest tail fun q mem => buy q (List.mem_cons_of_mem g mem))

/-- It suffices to check the price at the actual gates of this path. -/
theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {clock : ℕ} {gs : List Gate} (ok : Book f clock gs) (t : ℕ)
    (prices : ∀ g ∈ gs, W (value g.form t) < W (value f t))
    (below : TriplingAgreementBelowWith W P (value f t)) : Q P (value f t) := by
  obtain ⟨rf,prec,safe,links⟩ := ok
  have source : 0<f.constant := by have := rf.2.1; omega
  obtain ⟨left,right⟩ := endpoints_labels inv (k:=t) source prec
  have buy (g : Gate) (mem : g∈gs) : Q P (value g.form t) := by
    obtain ⟨gr,_,_,_⟩ := of_decide_eq_true (List.all_eq_true.mp safe g mem)
    have residue := (live gr t).2
    have positive : 0<value g.form t := by
      have hp : 0<g.form.constant := by have := gr.2.1; omega
      unfold value
      omega
    exact below _ positive (by omega) (prices g mem)
  exact left.trans ((path inv safe links t buy).trans right.symm)

/-- A finite mixed-price path can be excluded at the same rank without changing the older guards. -/
def Covered (W : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ (f : Form) (clock : ℕ) (gs : List Gate) (t : ℕ), Book f clock gs ∧ value f t=82+288*h ∧
    ∀ g ∈ gs, W (value g.form t)<W (value f t)

theorem covered_step {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (hit : Covered W h) (below : TriplingAgreementBelowWith W P (82+288*h)) :
    Q P (82+288*h) := by
  obtain ⟨f,clock,gs,t,book,eq,prices⟩ := hit
  rw [←eq] at below ⊢
  exact pay inv book t prices below

theorem callback_iff {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (guard : ℕ → Prop) :
    (∀ h, guard h → TriplingAgreementBelowWith W P (82+288*h) → Q P (82+288*h)) ↔
    (∀ h, guard h → ¬Covered W h → TriplingAgreementBelowWith W P (82+288*h) → Q P (82+288*h)) := by
  constructor
  · intro done h scope _ below
    exact done h scope below
  · intro next h scope below
    by_cases hit : Covered W h
    · exact covered_step inv hit below
    · exact next h scope hit below

#print axioms pay
#print axioms covered_step
#print axioms callback_iff
end CollatzConjecture.Row314LocalGatePrices
