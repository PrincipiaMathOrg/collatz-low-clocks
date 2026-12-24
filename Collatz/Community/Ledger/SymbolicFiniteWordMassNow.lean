import Collatz.Community.Ledger.SymbolicMergerTailNow
import Collatz.Community.Ledger.SymbolicFiniteFailureNow

namespace CollatzConjecture.SymbolicFiniteWordMassNow
open SymbolicAffineFairBits SymbolicSurvivalDirectNow Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | H+1 => (words H).image (List.cons false) ∪ (words H).image (List.cons true)

theorem mem_words (H : ℕ) (w : List Bool) : w∈words H ↔ w.length=H := by
  induction H generalizing w with
  | zero => simp [words]
  | succ H ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

private theorem disj_heads (A B : Finset (List Bool)) :
    Disjoint (A.image (List.cons false)) (B.image (List.cons true)) := by
  apply Finset.disjoint_left.mpr
  intro w hw hv
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨v,_,he⟩ := Finset.mem_image.mp hv
  simp at he

private theorem card_cons (A : Finset (List Bool)) (b : Bool) :
    (A.image (List.cons b)).card=A.card := by
  apply Finset.card_image_of_injective
  intro u v h
  simpa using h

theorem words_card (H : ℕ) : (words H).card=2^H := by
  induction H with
  | zero => simp [words]
  | succ H ih =>
    rw [words,Finset.card_union_of_disjoint (disj_heads _ _),card_cons,card_cons,ih,pow_succ]
    omega

def badWords (s : State) (H : ℕ) : Finset (List Bool) :=
  (words H).filter (fun w => trace s w≠(0,0))

theorem mem_bad (s : State) (H : ℕ) (w : List Bool) :
    w∈badWords s H ↔ w.length=H ∧ trace s w≠(0,0) := by
  simp [badWords,mem_words]

@[simp] theorem absorb_next (b : Bool) : next (0,0) b=(0,0) := by
  cases b <;> norm_num [next]

theorem absorb_trace (w : List Bool) : trace (0,0) w=(0,0) := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [trace] using ih

theorem bad_absorb (H : ℕ) : badWords (0,0) H=∅ := by
  ext w
  simp [mem_bad,absorb_trace]

theorem bad_succ (s : State) (H : ℕ) :
    badWords s (H+1)= (badWords (next s false) H).image (List.cons false) ∪
      (badWords (next s true) H).image (List.cons true) := by
  ext w
  cases w with
  | nil => simp [mem_bad]
  | cons b w => cases b <;> simp [mem_bad,trace]

theorem bad_mass (H : ℕ) (s : State) :
    ((badWords s H).card:ℝ)/(2:ℝ)^H=surv absorb H s := by
  induction H generalizing s with
  | zero =>
    by_cases h : s=(0,0)
    · subst s; simp [bad_absorb,surv,absorb]
    · have he : badWords s 0={[]} := by
        ext w
        cases w <;> simp [mem_bad,trace,h]
      rw [he]
      simp [surv,absorb,h]
  | succ H ih =>
    by_cases h : s=(0,0)
    · subst s; simp [bad_absorb,surv,absorb]
    · have hn : ¬absorb s := h
      rw [bad_succ,Finset.card_union_of_disjoint (disj_heads _ _),card_cons,card_cons]
      push_cast
      rw [pow_succ,add_div]
      simp only [surv,hn,ite_false]
      rw [←ih (next s false),←ih (next s true)]
      field_simp [show (2:ℝ)^H≠0 by positivity] <;> ring

theorem bad_card_le (s : State) (H : ℕ) : (badWords s H).card≤2^H := by
  rw [←words_card H]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem upper_count (s : State) (H : ℕ) (hH : 0<H) :
    ((badWords s H).card:ℝ)/(2:ℝ)^H≤SymbolicMergerTailNow.C s/Real.sqrt (H:ℝ) := by
  rw [bad_mass]
  exact SymbolicMergerTailNow.upper s H hH

theorem sharp_count (s : State) (hs : s≠(0,0)) :
    ∃ c : ℝ, 0<c ∧ ∀ H : ℕ, 0<H →
      c/Real.sqrt (H:ℝ)≤((badWords s H).card:ℝ)/(2:ℝ)^H ∧
      ((badWords s H).card:ℝ)/(2:ℝ)^H≤SymbolicMergerTailNow.C s/Real.sqrt (H:ℝ) := by
  simpa only [bad_mass] using SymbolicMergerTailNow.sharp_tail s hs

#print axioms bad_mass
#print axioms sharp_count
end
end CollatzConjecture.SymbolicFiniteWordMassNow
