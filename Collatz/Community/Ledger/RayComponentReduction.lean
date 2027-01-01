import Collatz.Community.Ledger.NativeUpperPathAPI

/-! Reusable affine comparison checker. Vertices are (constant, slope).
Every entry of a map records a proved equivalence. Truncating a lookup
can lose a contact but cannot create a false positive. -/
namespace CollatzConjecture.RayComponentCore
abbrev Label := ℕ × ℕ
attribute [local instance] lexOrd
abbrev Edge := Label × Label
abbrev Links := Std.TreeMap Label Label
def evalAt (x : Label) (z : ℕ) := x.1+x.2*z
def Holds (P : ℕ → Prop) (z : ℕ) (e : Edge) : Prop :=
  P (evalAt e.1 z) ↔ P (evalAt e.2 z)
def Valid (P : ℕ → Prop) (z : ℕ) (m : Links) : Prop :=
  ∀ a b, m[a]? = some b → Holds P z (a,b)
def Paid (P : ℕ → Prop) (z : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, Holds P z e

def find (m : Links) (a : Label) : ℕ → Label
  | 0 => a
  | n+1 => match m[a]? with
    | none => a
    | some b => find m b n

def join (m : Links) (e : Edge) : Links :=
  let a := find m e.1 128
  let b := find m e.2 128
  if a == b then m else m.insert a b

def merge (es : List Edge) := es.foldl join (∅ : Links)

def restrict (r : ℕ) (x : Label) : Label := (evalAt x r,2*x.2)
def advance (x : Label) : Label :=
  if x.2%2=0 then
    if x.1%2=0 then (x.1/2,x.2/2) else ((3*x.1+1)/2,3*(x.2/2))
  else x
def child (r : ℕ) (x : Label) : Label := advance (restrict r x)
def lower (r : ℕ) (e : Edge) : Edge := (child r e.1,child r e.2)

def verify : ℕ → Edge → List Edge → Bool
  | fuel, goal, es =>
    let m := merge es
    if find m goal.1 128 == find m goal.2 128 then true else
    match fuel with
    | 0 => false
    | k+1 =>
      let reduced := m.toList
      verify k (lower 0 goal) (reduced.map (lower 0)) &&
      verify k (lower 1 goal) (reduced.map (lower 1))

variable {P : ℕ → Prop} {z : ℕ} {m : Links} {es : List Edge}

theorem Valid.find_sound (ok : Valid P z m) (a : Label) (n : ℕ) :
    P (evalAt a z) ↔ P (evalAt (find m a n) z) := by
  induction n generalizing a with
  | zero => exact Iff.rfl
  | succ n ih =>
    cases h : m[a]? with
    | none => simp only [find,h]
    | some b =>
      rw [find,h]
      exact (ok a b h).trans (ih b)

theorem Valid.join_sound (ok : Valid P z m) {e : Edge} (h : Holds P z e) :
    Valid P z (join m e) := by
  unfold join
  dsimp only
  split
  · exact ok
  intro a b eq
  rw [Std.TreeMap.getElem?_insert] at eq
  split at eq
  · rename_i he
    have ha := Std.LawfulEqCmp.eq_of_compare he
    have hb := Option.some.inj eq
    subst a b
    exact (ok.find_sound _ _).symm.trans (h.trans (ok.find_sound _ _))
  · exact ok a b eq

theorem Paid.merge_sound (h : Paid P z es) : Valid P z (merge es) := by
  have go (xs : List Edge) (hx : Paid P z xs) (q : Links) (hq : Valid P z q) :
      Valid P z (xs.foldl join q) := by
    induction xs generalizing q with
    | nil => exact hq
    | cons e xs ih =>
      exact ih (fun u hu => hx u (List.mem_cons_of_mem e hu)) _
        (hq.join_sound (hx e (List.mem_cons_self ..)))
  exact go es h ∅ (by intro a b eq; simp at eq)

theorem Valid.compress (h : Valid P z m) : Paid P z m.toList := by
  rintro ⟨a,b⟩ mem
  exact h a b (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem)

theorem advance_sound (inv : ∀ n, P n ↔ P (shortcutStep n)) (x : Label) (t : ℕ) :
    P (evalAt x t) ↔ P (evalAt (advance x) t) := by
  unfold advance
  split
  · rename_i h
    refine (inv _).trans ?_
    have e : x.2*t=2*(x.2/2*t) := by rw [←Nat.mul_assoc,show 2*(x.2/2)=x.2 by omega]
    apply iff_of_eq
    apply congrArg P
    unfold shortcutStep evalAt
    simp only [Nat.even_iff]
    rw [e]
    split <;> split <;> simp only [Nat.mul_assoc] <;> omega
  · exact Iff.rfl

theorem child_sound (inv : ∀ n, P n ↔ P (shortcutStep n)) (x : Label) (r t : ℕ) :
    P (evalAt x (r+2*t)) ↔ P (evalAt (child r x) t) := by
  rw [show evalAt x (r+2*t)=evalAt (restrict r x) t by simp only [evalAt,restrict];ring]
  exact advance_sound inv _ _

theorem lower_sound (inv : ∀ n, P n ↔ P (shortcutStep n)) (e : Edge) (r t : ℕ) :
    Holds P (r+2*t) e ↔ Holds P t (lower r e) :=
  iff_congr (child_sound inv e.1 r t) (child_sound inv e.2 r t)

theorem Paid.lower_paid (inv : ∀ n, P n ↔ P (shortcutStep n)) {r t : ℕ}
    (h : Paid P (r+2*t) es) : Paid P t (es.map (lower r)) := by
  intro f hf
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hf
  exact (lower_sound inv e r t).mp (h e he)

theorem sound (inv : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ} {goal : Edge}
    (ok : verify n goal es=true) (paid : Paid P z es) : Holds P z goal := by
  induction n generalizing z es goal with
  | zero =>
    rw [verify] at ok
    have h := paid.merge_sound
    split at ok
    · rename_i hit
      exact (h.find_sound goal.1 128).trans (by rw [eq_of_beq hit];exact (h.find_sound _ _).symm)
    · contradiction
  | succ n ih =>
    rw [verify] at ok
    have h := paid.merge_sound
    dsimp only at ok
    split at ok
    · rename_i hit
      exact (h.find_sound goal.1 128).trans (by rw [eq_of_beq hit];exact (h.find_sound _ _).symm)
    · obtain ⟨ev,od⟩ := Bool.and_eq_true_iff.mp ok
      by_cases even : z%2=0
      · obtain ⟨t,rfl⟩ : ∃ t, z=0+2*t := ⟨z/2,by omega⟩
        exact (lower_sound inv _ _ _).mpr (ih ev (h.compress.lower_paid inv))
      · obtain ⟨t,rfl⟩ : ∃ t, z=1+2*t := ⟨z/2,by omega⟩
        exact (lower_sound inv _ _ _).mpr (ih od (h.compress.lower_paid inv))

#print axioms advance_sound
#print axioms sound
end CollatzConjecture.RayComponentCore


namespace CollatzConjecture.RayComponentCore
open NativeUpperPathAPI (Form value upper Q Wallet)
def norm (x : Label) : ℕ → Label
  | 0 => x
  | n+1 => norm (advance x) n
def vertex (f : Form) := norm (f.a,f.s) f.e
def link (f : Form) : Edge := (vertex f,vertex (upper f))

theorem norm_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (x : Label)
    (n t : ℕ) : P (evalAt x t) ↔ P (evalAt (norm x n) t) := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => exact (advance_sound inv x t).trans (ih _)

theorem link_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {f : Form}
    (pos : 0<f.a) (z : ℕ) : Q P (value f z) ↔ Holds P z (link f) := by
  unfold Q
  rw [←NativeUpperPathAPI.upper_value pos]
  exact iff_congr (norm_sound inv (f.a,f.s) f.e z)
    (norm_sound inv ((upper f).a,(upper f).s) (upper f).e z)

theorem paid_links {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {z : ℕ}
    {forms : List Form} (fund : Wallet forms.toArray P z) : Paid P z (forms.map link) := by
  intro e mem
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hf
  have bj : j<forms.toArray.size := by simpa using hj
  have paid : 0<forms.toArray[j].a ∧ Q P (value forms.toArray[j] z) := fund ⟨j,bj⟩
  simp only [List.getElem_toArray] at paid
  exact (link_iff inv paid.1 z).mp paid.2

theorem wallet_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {z depth : ℕ}
    {forms : List Form} {b : Form} (pos : 0<b.a)
    (ok : verify depth (link b) (forms.map link)=true)
    (fund : Wallet forms.toArray P z) : Q P (value b z) :=
  (link_iff inv pos z).mpr (sound inv ok (paid_links inv fund))
#print axioms link_iff
#print axioms paid_links
#print axioms wallet_sound
end CollatzConjecture.RayComponentCore

/-! Physical specialization to z = 45 + 128t on the h=2 odd chart.
The lower child uses helpers 1, 166, 76 and the upper child uses 1, 76.
Only the three already-priced edges are input. Neither path is input. -/
namespace CollatzConjecture.RayComponentPair
open RayComponentCore
open NativeUpperPathAPI (Form value Wallet Q)
def b : Form := ⟨31411773845303226130,88644351465533472768,52⟩
def helpers : List Form := [
  ⟨90363874270542317166898,255007790074960841539584,73⟩,
  ⟨5922086864194257812931796786,16712190530352633711138177024,89⟩,
  ⟨17349863859944124304476466,48961495694392481575600128,79⟩]
set_option maxRecDepth 65000
set_option maxHeartbeats 2500000
theorem split_required : verify 0 (link b) (helpers.map link) = false := by decide +kernel
theorem split_sufficient : verify 1 (link b) (helpers.map link) = true := by decide +kernel
theorem pair_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (fund : Wallet helpers.toArray P t) : Q P (247744033201614610+692533995824480256*(45+128*t)) := by
  rw [show 247744033201614610+692533995824480256*(45+128*t)=value b t by unfold value b;dsimp;ring]
  exact wallet_sound inv (by decide +kernel) split_sufficient fund
#print axioms split_required
#print axioms split_sufficient
#print axioms pair_paid
end CollatzConjecture.RayComponentPair
