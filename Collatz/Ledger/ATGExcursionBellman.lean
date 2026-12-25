import Collatz.Ledger.ATGExcursionSolo

/-!
# A backward upper bound on a finite graph of paired states

The pointer of a listed edge is twice (one plus the successor index)
plus the increase of the larger grade. A zero transition field
discards the state, retaining the terminal charge. A zero word is
reserved for a merger. The data are checked separately.
-/

namespace CollatzConjecture.ATGExcursionBellman

open ATGExcursionState ATGExcursionSum ATGExcursionTail ATGExcursionPrice
open ATGExcursionDigits ATGExcursionSolo

def index (u : ℕ) := u/2 - 1
def fee (a : ℕ) := a%65536/64
def edgesOf (a : ℕ) := a/65536
def left (a : ℕ) := edgesOf a%65536
def right (a : ℕ) := edgesOf a/65536

def Link (N : ℕ) (s : ℕ → Shape) (i e u : ℕ) : Prop :=
  2 ≤ u ∧ index u < N ∧ Goes (s i) e (s (index u)) (u%2)

instance (N : ℕ) (s : ℕ → Shape) (i e u : ℕ) : Decidable (Link N s i e u) := by
  unfold Link
  infer_instance

def Checked (N : ℕ) (s : ℕ → Shape) (i a : ℕ) : Prop :=
  (a = 0 → s i = ⟨0,0,0⟩) ∧
  a%64 = (s i).q ∧ fee a = ladder (s i).q (s i).a (s i).b ∧
  (edgesOf a = 0 ∨ Link N s i 0 (left a) ∧ Link N s i 1 (right a))

instance (N : ℕ) (s : ℕ → Shape) (i a : ℕ) : Decidable (Checked N s i a) := by
  unfold Checked
  infer_instance

/-- Matching the positive address permits reuse of a common indexed value
during kernel reduction. -/
def pin (f : ℕ → ℕ) (u : ℕ) : ℕ := Nat.casesOn (motive := fun _ => ℕ) u 0 f

def lookup (f : ℕ → ℕ) (u : ℕ) : ℕ := (pin f (u/2)) >>> (u%2*32)

def terminal (k : ℕ → ℕ) (t a : ℕ) :=
  let raw := fee a * unit
  if raw ≤ cash k t then raw else cash k t

def mean (k : ℕ → ℕ) (t a : ℕ) (f : ℕ → ℕ) :=
  average (k t+1) (lookup f (left a)+lookup f (right a))

def body (k : ℕ → ℕ) (t a : ℕ) (f : ℕ → ℕ) (stop : Bool) :=
  if stop || edgesOf a == 0 then discard k t (a%64) else mean k t a f

def one (k : ℕ → ℕ) (t a : ℕ) (f : ℕ → ℕ) (stop : Bool) :=
  if a = 0 then 0 else (terminal k t a <<< size k t) + body k t a f stop

def run (k code : ℕ → ℕ) (T : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun i => one k T (code i) (fun _ => 0) true)
    (fun d f i => one k (T-(d+1)) (code i) f false)

def Pays (k : ℕ → ℕ) (s : Shape) (t x : ℕ) : Prop :=
  Clean x (k t+2) ∧ ∀ z P, P ≤ k t+1 → Fit s t z P →
    unit * cost (512-t) t z ≤ 2^(512-t)*digit x P

def LivePays (k : ℕ → ℕ) (s : Shape) (t x : ℕ) : Prop :=
  Clean x (k t+1) ∧ ∀ z P, P ≤ k t → Fit s t z P →
    unit * cost (512-t) t z ≤ 2^(512-t)*digit x P

variable {N i a t T u : ℕ} {k code f : ℕ → ℕ} {s : ℕ → Shape}

theorem lookup_eq (f : ℕ → ℕ) (hu : 2 ≤ u) (P : ℕ) :
    digit (lookup f u) P = digit (f (index u)) (P+u%2) := by
  rw [lookup, down, Nat.add_comm (u%2), pin, index]
  cases he : u/2 with
  | zero => omega
  | succ d => rfl

theorem terminal_eq (k : ℕ → ℕ) (t a : ℕ) :
    terminal k t a = min (fee a) (2*k t+5) * unit := by
  unfold terminal cash
  dsimp only
  split
  · rename_i h
    rw [min_eq_left (Nat.le_of_mul_le_mul_right h (by decide : 0 < unit))]
  · rename_i h
    have hp : 2*k t+5 ≤ fee a :=
      by unfold unit at h; omega
    rw [min_eq_right hp]

theorem terminal_lt (h : Cuts k) (ht : t ≤ 512) (a : ℕ) :
    terminal k t a < ATGExcursionDigits.guard := by
  rw [terminal_eq]
  exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans_lt
    ((cash_lt h ht).trans (by decide))

theorem lookup_clean (h : Cuts k) (ht : t < 512)
    (prev : ∀ i < N, Pays k (s i) (t+1) (f i))
    {e : ℕ} (hu : Link N s i e u) : Clean (lookup f u) (k t+1) := by
  intro P hP
  rw [lookup_eq f hu.1]
  exact (prev _ hu.2.1).1 _ (Nat.lt_succ_of_le (h.next ht (by omega) (by omega)))

theorem mean_pays (h : Cuts k) (ht : t < 512)
    (prev : ∀ i < N, Pays k (s i) (t+1) (f i))
    (l : Link N s i 0 (left a)) (r : Link N s i 1 (right a)) :
    LivePays k (s i) t (mean k t a f) := by
  have cl := lookup_clean h ht prev l
  have cr := lookup_clean h ht prev r
  refine ⟨average_clean _ _ _ cl cr,?_⟩
  intro z P hp fit
  have hs : ¬Large 23 t z :=
    not_lt.mpr ((h.below ht.le P).mpr hp) ∘ fit.large_iff.mp
  let dl := P+left a%2
  let dr := P+right a%2
  let x := digit (f (index (left a))) dl
  let y := digit (f (index (right a))) dr
  have hl (v : ℕ) (g : Fit (s (index (left a))) (t+1) v dl) :
      unit * cost (512-(t+1)) (t+1) v ≤ 2^(512-(t+1))*x :=
    (prev _ l.2.1).2 _ _ (h.next ht hp (by omega)) g
  have hr (v : ℕ) (g : Fit (s (index (right a))) (t+1) v dr) :
      unit * cost (512-(t+1)) (t+1) v ≤ 2^(512-(t+1))*y :=
    (prev _ r.2.1).2 _ _ (h.next ht hp (by omega)) g
  rw [mean, average_digit cl cr (Nat.lt_succ_of_le hp), lookup_eq f l.1, lookup_eq f r.1,
    show 512-t = (512-(t+1))+1 by omega, cost_step _ _ _ hs]
  rcases both fit l.2.2 r.2.2 with ⟨a₀,a₁⟩|⟨a₁,a₀⟩
  · exact ATGExcursionSolo.join (hl _ a₀) (hr _ a₁) (show x+y ≤ 2*((x+y+1)/2) by omega)
  · exact ATGExcursionSolo.join (hr _ a₁) (hl _ a₀) (show y+x ≤ 2*((x+y+1)/2) by omega)

theorem body_lt (k : ℕ → ℕ) (t a : ℕ) (f : ℕ → ℕ) (stop : Bool) :
    body k t a f stop < base^(k t+1) := by
  unfold body
  split
  · exact low_lt _ _
  · exact average_lt _ _

theorem body_pays (h : Cuts k) (ht : t ≤ 512) (ok : Checked N s i a)
    {stop : Bool}
    (hstop : stop = true ∨ t < 512 ∧ ∀ j < N, Pays k (s j) (t+1) (f j)) :
    LivePays k (s i) t (body k t a f stop) := by
  unfold body
  split
  · rw [ok.2.1]
    refine ⟨discard_clean h ht _,?_⟩
    intro z P hp fit
    exact pay_discard h (by omega) fit hp
  · rename_i he
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at he
    obtain ⟨ht',prev⟩ := hstop.resolve_left he.1
    obtain ⟨hl,hr⟩ := ok.2.2.2.resolve_left he.2
    exact mean_pays h ht' prev hl hr

theorem one_pays (h : Cuts k) (ht : t ≤ 512) (ok : Checked N s i a)
    {stop : Bool}
    (hstop : stop = true ∨ t < 512 ∧ ∀ j < N, Pays k (s j) (t+1) (f j)) :
    Pays k (s i) t (one k t a f stop) := by
  unfold one
  split
  · rename_i hz
    rw [ok.1 hz]
    constructor
    · intro j _
      rw [digit_div, Nat.zero_div, Nat.zero_mod]
      decide
    · intro z P _ fit
      rw [cost_met fit.met, mul_zero]
      omega
  · have ht' := terminal_lt h ht a
    have hi := insert_top _ _ _ (ht'.trans (by decide : ATGExcursionDigits.guard < base))
      (body_lt k t a f stop)
    have b := body_pays h ht ok hstop
    unfold size
    constructor
    · intro j hj
      rcases lt_or_eq_of_le (show j ≤ k t+1 by omega) with hlt|rfl
      · rw [insert_low _ _ _ hlt]
        exact b.1 _ hlt
      · rw [hi]
        exact ht'
    · intro z P hp fit
      rcases lt_or_eq_of_le hp with hlt|rfl
      · rw [insert_low _ _ _ hlt]
        exact b.2 _ _ (by omega) fit
      · have hl : Large 23 t z := fit.large_iff.mpr (h t ht).2.2
        rw [hi, terminal_eq, ok.2.2.1]
        refine (Nat.mul_le_mul_left _ (cost_large hl _)).trans ?_
        rw [fit.price_eq, show 2*(k t+1)+3 = 2*k t+5 by omega, Nat.mul_left_comm, Nat.mul_comm unit]

theorem run_pays (h : Cuts k) (hT : T ≤ 512) (valid : ∀ j < N, Checked N s j (code j))
    {d : ℕ} (hd : d ≤ T) (i : ℕ) (hi : i < N) :
    Pays k (s i) (T-d) (run k code T d i) := by
  induction d generalizing i with
  | zero =>
    exact one_pays (f := fun _ => 0) (stop := true) h hT (valid _ hi) (.inl rfl)
  | succ d ih =>
    have ht : T-(d+1) < 512 := by omega
    refine one_pays (f := run k code T d) (stop := false) h ht.le (valid _ hi) (.inr ⟨ht,?_⟩)
    rw [show T-(d+1)+1 = T-d by omega]
    exact ih (by omega)

end CollatzConjecture.ATGExcursionBellman

#print axioms CollatzConjecture.ATGExcursionBellman.lookup_eq
#print axioms CollatzConjecture.ATGExcursionBellman.terminal_eq
#print axioms CollatzConjecture.ATGExcursionBellman.terminal_lt
#print axioms CollatzConjecture.ATGExcursionBellman.lookup_clean
#print axioms CollatzConjecture.ATGExcursionBellman.mean_pays
#print axioms CollatzConjecture.ATGExcursionBellman.body_lt
#print axioms CollatzConjecture.ATGExcursionBellman.body_pays
#print axioms CollatzConjecture.ATGExcursionBellman.one_pays
#print axioms CollatzConjecture.ATGExcursionBellman.run_pays
