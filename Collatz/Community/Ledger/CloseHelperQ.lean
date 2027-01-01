namespace CollatzConjecture
namespace CloseHelperQ

/-- Comparison statement at a buyer `B`: `P B ↔ P (9 * B - 1)`.
This is the `Q(P, B)` of tcejvan19's n-c4e36fc436. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- Reachability under iteration of a step function `T`
(concretely a shortcut/Collatz step; kept abstract). -/
def iter (T : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter T n (T x)

def Reach (T : Nat → Nat) (x y : Nat) : Prop :=
  ∃ n : Nat, iter T n x = y

/-- Bounded reachability: `y` is reached from `x` within `C` steps. -/
def ReachWithin (T : Nat → Nat) (C : Nat) (x y : Nat) : Prop :=
  ∃ n : Nat, n ≤ C ∧ iter T n x = y

/-- `P` is invariant under one step of `T`. -/
def Invariant (P : Nat → Prop) (T : Nat → Nat) : Prop :=
  ∀ x : Nat, P x ↔ P (T x)

/-- The Below hypothesis at buyer `B` for price/rank `W`: every
admissible helper `c ≡ 1 (mod 9)` strictly cheaper than `B`
already satisfies the comparison `Q P c`.  This is an explicit
input supplied by a Below induction; it is not proved here. -/
def Below (W : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c : Nat, c % 9 = 1 → W c < W B → Q P c

/-- `Close` at buyer `B` (n-c4e36fc436): either the two arms
`B` and `9 * B - 1` meet directly, or there is an admissible
helper `c ≡ 1 (mod 9)` with `W c < W B` whose arms are met
straight (`B → c`, `9 * B - 1 → 9 * c - 1`) or crossed
(`B → 9 * c - 1`, `9 * B - 1 → c`). -/
def Close (T : Nat → Nat) (W : Nat → Nat) (B : Nat) : Prop :=
  (∃ m : Nat, Reach T B m ∧ Reach T (9 * B - 1) m) ∨
  ∃ c : Nat, c % 9 = 1 ∧ W c < W B ∧
    ((Reach T B c ∧ Reach T (9 * B - 1) (9 * c - 1)) ∨
     (Reach T B (9 * c - 1) ∧ Reach T (9 * B - 1) c))

/-- Bounded-clock `Close`: every meeting above happens within
`C` steps.  This is the uniform-clock form; it implies `Close`. -/
def CloseWithin (T : Nat → Nat) (W : Nat → Nat) (C B : Nat) : Prop :=
  (∃ m : Nat, ReachWithin T C B m ∧ ReachWithin T C (9 * B - 1) m) ∨
  ∃ c : Nat, c % 9 = 1 ∧ W c < W B ∧
    ((ReachWithin T C B c ∧ ReachWithin T C (9 * B - 1) (9 * c - 1)) ∨
     (ReachWithin T C B (9 * c - 1) ∧ ReachWithin T C (9 * B - 1) c))

theorem invariant_iterate {P : Nat → Prop} {T : Nat → Nat}
    (hinv : Invariant P T) (n x : Nat) :
    P x ↔ P (iter T n x) := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih =>
      exact (hinv x).trans (ih (x := T x))

theorem invariant_reach {P : Nat → Prop} {T : Nat → Nat}
    (hinv : Invariant P T) {x y : Nat} (h : Reach T x y) :
    P x ↔ P y := by
  obtain ⟨n, hn⟩ := h
  rw [← hn]
  exact invariant_iterate hinv n x

/-- Direct meeting of the two arms closes `Q P B`, with no
Below hypothesis needed. -/
theorem q_of_direct {P : Nat → Prop} {T : Nat → Nat} {B m : Nat}
    (hinv : Invariant P T)
    (hB : Reach T B m) (hB' : Reach T (9 * B - 1) m) :
    Q P B :=
  (invariant_reach hinv hB).trans (invariant_reach hinv hB').symm

/-- Straight helper contact plus Below at the cheaper admissible
helper closes `Q P B`. -/
theorem q_of_straight {P : Nat → Prop} {T : Nat → Nat}
    {W : Nat → Nat} {B c : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (hc : c % 9 = 1) (hW : W c < W B)
    (hB : Reach T B c) (hB' : Reach T (9 * B - 1) (9 * c - 1)) :
    Q P B :=
  (invariant_reach hinv hB).trans
    ((hbelow c hc hW).trans (invariant_reach hinv hB').symm)

/-- Crossed helper contact plus Below at the cheaper admissible
helper closes `Q P B`. -/
theorem q_of_crossed {P : Nat → Prop} {T : Nat → Nat}
    {W : Nat → Nat} {B c : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (hc : c % 9 = 1) (hW : W c < W B)
    (hB : Reach T B (9 * c - 1)) (hB' : Reach T (9 * B - 1) c) :
    Q P B :=
  (invariant_reach hinv hB).trans
    ((hbelow c hc hW).symm.trans (invariant_reach hinv hB').symm)

/-- Main conditional (goal statement): `Close` at `B`, together
with step-invariance of `P` and Below at `B`, implies `Q P B`.
Producing a `Close` witness for every residual buyer, and
instantiating `T`, `W`, `P` concretely, remain explicit gaps. -/
theorem q_of_close {P : Nat → Prop} {T : Nat → Nat}
    {W : Nat → Nat} {B : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (hclose : Close T W B) :
    Q P B := by
  rcases hclose with ⟨m, hB, hB'⟩ | ⟨c, hc, hW, h | h⟩
  · exact q_of_direct hinv hB hB'
  · exact q_of_straight hinv hbelow hc hW h.1 h.2
  · exact q_of_crossed hinv hbelow hc hW h.1 h.2

theorem close_of_closeWithin {T : Nat → Nat} {W : Nat → Nat}
    {C B : Nat} (h : CloseWithin T W C B) :
    Close T W B := by
  have hrw : ∀ {x y : Nat}, ReachWithin T C x y → Reach T x y :=
    fun ⟨n, _, hn⟩ => ⟨n, hn⟩
  rcases h with ⟨m, hB, hB'⟩ | ⟨c, hc, hW, h | h⟩
  · exact Or.inl ⟨m, hrw hB, hrw hB'⟩
  · exact Or.inr ⟨c, hc, hW, Or.inl ⟨hrw h.1, hrw h.2⟩⟩
  · exact Or.inr ⟨c, hc, hW, Or.inr ⟨hrw h.1, hrw h.2⟩⟩

/-- Uniform-clock form: bounded-clock `Close` also closes
`Q P B` under the same explicit hypotheses. -/
theorem q_of_closeWithin {P : Nat → Prop} {T : Nat → Nat}
    {W : Nat → Nat} {C B : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (hclose : CloseWithin T W C B) :
    Q P B :=
  q_of_close hinv hbelow (close_of_closeWithin hclose)

/-- Residual-family assembly: if every buyer in a family `R`
(parameterised as `82 + 288 * h`, the row-314 residual form)
is `Close`, and Below holds at each, then `Q` holds at each.
The pointwise `Close` witnesses are the remaining content;
density or cofinite coverage does not supply them. -/
theorem q_forall_of_close_forall {P : Nat → Prop} {T : Nat → Nat}
    {W : Nat → Nat} {R : Nat → Prop}
    (hinv : Invariant P T)
    (hbelow : ∀ h : Nat, R h → Below W P (82 + 288 * h))
    (hclose : ∀ h : Nat, R h → Close T W (82 + 288 * h)) :
    ∀ h : Nat, R h → Q P (82 + 288 * h) :=
  fun h hh => q_of_close hinv (hbelow h hh) (hclose h hh)

end CloseHelperQ
end CollatzConjecture
