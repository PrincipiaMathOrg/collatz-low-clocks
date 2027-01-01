import Collatz.Community.Ledger.TriplingReceiverUnionGraph
import Collatz.Community.Ledger.ThreeLowPairRank
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.AffineParity
open AffineHelperChain (Chain Hop chainOK)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open TriplingReceiverUnionGraph (Edge)
open Relation
/- Definitionally the Path and proof from Collatz.Ledger.Row314FundedBasin
(f8da3bfa64f7). Importing that file in Community brings two copies of
Row314BatchShieldGeometry into the aggregate target. -/
private def Supports (W : ℕ → ℕ) (x B : ℕ) :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ c, 0<c → c%9=1 → W c<B → Q P c) → Q P x

private def price (W : ℕ → ℕ) (B n : ℕ) := if n=0 then B else W n
def Path (W : ℕ → ℕ) (B x y : ℕ) : Prop :=
  EqvGen (Edge (price W B) 0 (fun _ => True)) x y

theorem label {W : ℕ → ℕ} {B x y : ℕ} {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : ∀ c, 0<c → c%9=1 → W c<B → Q P c) (path : Path W B x y) : P x ↔ P y := by
  apply TriplingReceiverUnionGraph.label_of_eqvGen inv _ path
  intro c _ cp cu lt
  exact below c cp cu (by simpa [price,cp.ne'] using lt)

private theorem supports_iff_path (W : ℕ → ℕ) (x B : ℕ) : Supports W x B ↔ Path W B x (9*x-1) := by
  constructor
  · intro proof
    let E := Edge (price W B) 0 (fun _ => True)
    have move {a b : ℕ} (edge : E a b) : EqvGen E x a ↔ EqvGen E x b := by
      have go := EqvGen.rel _ _ edge
      exact ⟨fun p => EqvGen.trans _ _ _ p go,fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ go)⟩
    apply (proof (EqvGen E x) (fun n => move (Or.inl rfl)) ?_).mp (EqvGen.refl x)
    intro c cp cu lt
    exact move (Or.inr ⟨trivial,cp,cu,by simpa [price,cp.ne'] using lt,rfl⟩)
  · intro path P inv below
    exact label inv below path


open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open scoped Classical
set_option maxHeartbeats 1200000

def values (hs : List Hop) (z : ℕ) := hs.map fun h => value h.form z
noncomputable def failures (P : ℕ → Prop) (xs : List ℕ) :=
  (xs.filter fun x => decide (¬Q P x)).length

theorem hop_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : Hop}
    (ok : h.Valid) (z : ℕ) :
    (P (value h.entry z) ↔ P (value h.exit z)) ↔ Q P (value h.form z) := by
  obtain ⟨pos, pin, pout⟩ := ok
  obtain ⟨lin, hin⟩ := endpoints_labels inv (k := z) pos pin
  obtain ⟨lout, hout⟩ := endpoints_labels inv (k := z) pos pout
  cases hb : h.backwards
  · simp only [Hop.entry, Hop.exit, hb]
    exact iff_congr lin.symm hout.symm
  · simp only [Hop.entry, Hop.exit, hb]
    exact (iff_congr hin.symm lout.symm).trans iff_comm

theorem chain_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (hs : List Hop) (x y : Form) (valid : (hs.all fun h => decide h.Valid) = true)
    (good : chainOK x hs y = true) :
    (P (value x z) ↔ P (value y z)) ↔ Even (failures P (values hs z)) := by
  induction hs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true good
    simp [eq,values,failures]
  | cons h hs ih =>
    obtain ⟨v,vs⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨e,g⟩ := Bool.and_eq_true_iff.mp good
    have ex : x=h.entry := of_decide_eq_true e
    rw [ex]
    have step := hop_iff inv (show h.Valid from of_decide_eq_true v) z
    have tail := ih h.exit vs g
    by_cases q : Q P (value h.form z)
    · have eq : failures P (values (h::hs) z) = failures P (values hs z) := by
        simp [values,failures,q]
      rw [eq,←tail,step.mpr q]
    · have eq : failures P (values (h::hs) z) = failures P (values hs z)+1 := by
        simp [values,failures,q]
      have flip : Even (failures P (values hs z)+1) ↔ ¬Even (failures P (values hs z)) := by
        rw [Nat.even_iff,Nat.even_iff]; omega
      rw [eq,flip,←tail]
      have bad := mt step.mp q
      tauto

theorem parity {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {C : Chain}
    (ok : C.Valid) (z : ℕ) :
    Q P (value C.caller z) ↔ Even (failures P (values C.hops z)) := by
  obtain ⟨pos,ps,pe,hv,path⟩ := ok
  obtain ⟨lo,-⟩ := endpoints_labels inv (k := z) pos ps
  obtain ⟨-,hi⟩ := endpoints_labels inv (k := z) pos pe
  exact (iff_congr lo hi).trans (chain_iff inv z _ _ _ hv path)

private theorem tally (xs : List ℕ) (S : Finset ℕ) (incl : ∀ x ∈ xs, x ∈ S) :
    (∑ x ∈ S, xs.count x) = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have mem := incl a (by simp)
    have add (x : ℕ) : (a::xs).count x = xs.count x + if a=x then 1 else 0 := by
      simp [List.count_cons]
    simp_rw [add]
    rw [Finset.sum_add_distrib,ih (fun x hx => incl x (by simp [hx]))]
    simp [mem]

private theorem all_even {P : ℕ → Prop} {xs : List ℕ}
    (pay : ∀ x, Odd (xs.count x) → Q P x) : Even (failures P xs) := by
  let ys := xs.filter fun x => decide (¬Q P x)
  change Even ys.length
  rw [←tally ys ys.toFinset (by simp),even_iff_two_dvd]
  apply Finset.dvd_sum
  intro x hx
  have bad : ¬ Q P x := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  have eq : ys.count x=xs.count x := by simp [ys,List.count_filter,bad]
  rw [eq,←even_iff_two_dvd,←Nat.not_odd_iff_even]
  exact fun o => bad (pay x o)

private theorem one_left {P : ℕ → Prop} {xs : List ℕ} {d : ℕ}
    (odd : Odd (xs.count d))
    (pay : ∀ x, x≠d → Odd (xs.count x) → Q P x) :
    Even (failures P xs) ↔ Q P d := by
  constructor
  · intro even
    by_contra miss
    have other : Even (failures P (d::xs)) := by
      apply all_even
      intro x o
      by_cases e : x=d
      · subst x
        simp only [List.count_cons_self] at o
        rw [Nat.odd_iff] at o odd
        omega
      · apply pay x e
        simpa [List.count_cons,Ne.symm e] using o
    have eq : failures P (d::xs)=failures P xs+1 := by simp [failures,miss]
    rw [eq,Nat.even_iff] at other
    rw [Nat.even_iff] at even
    omega
  · intro yes
    apply all_even
    intro x o
    by_cases e : x=d
    · rwa [e]
    · exact pay x e o

theorem pay {W : ℕ → ℕ} {k : ℕ} {C : Chain} (ok : C.Valid) (z : ℕ)
    (fund : ∀ x, Odd ((values C.hops z).count x) → Path W k x (9*x-1)) :
    Path W k (value C.caller z) (9*value C.caller z-1) := by
  apply (supports_iff_path _ _ _).mp
  intro P inv below
  apply (parity inv ok z).mpr
  exact all_even (fun x o => label inv below (fund x o))

theorem survivor {W : ℕ → ℕ} {k d : ℕ} {C : Chain} (ok : C.Valid) (z : ℕ)
    (odd : Odd ((values C.hops z).count d))
    (fund : ∀ x, x≠d → Odd ((values C.hops z).count x) → Path W k x (9*x-1)) :
    Path W k (value C.caller z) (9*value C.caller z-1) ↔ Path W k d (9*d-1) := by
  rw [←supports_iff_path,←supports_iff_path]
  constructor
  · intro left P inv below
    exact (one_left odd (fun x ne o => label inv below (fund x ne o))).mp
      ((parity inv ok z).mp (left P inv below))
  · intro right P inv below
    apply (parity inv ok z).mpr
    exact (one_left odd (fun x ne o => label inv below (fund x ne o))).mpr
      (right P inv below)

#print axioms parity
#print axioms pay
#print axioms survivor
end CollatzConjecture.AffineParity
