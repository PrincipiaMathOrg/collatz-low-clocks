namespace CollatzConjecture
namespace PaidMeetsQ

/-- Comparison statement at a buyer `B`: `P B ↔ P (9 * B - 1)`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

def iter (T : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter T n (T x)

/-- `Meets T x y`: the orbit of `x` reaches `y` (some clock). -/
def Meets (T : Nat → Nat) (x y : Nat) : Prop :=
  ∃ n : Nat, iter T n x = y

def Invariant (P : Nat → Prop) (T : Nat → Nat) : Prop :=
  ∀ x : Nat, P x ↔ P (T x)

/-- Below at `B` for price/rank `W`: every admissible cheaper
helper already satisfies the comparison. Explicit input. -/
def Below (W : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c : Nat, c % 9 = 1 → W c < W B → Q P c

/-- The meets-`c` Paid alternative (tcejvan19 n-e21631ac52):
a positive admissible helper `c ≡ 1 (mod 9)`, strictly cheaper
than the parent `B`, met straight by both arms:
`B → c` and `9 * B - 1 → 9 * c - 1`. -/
def MeetsHelper (T : Nat → Nat) (W : Nat → Nat) (B : Nat) : Prop :=
  ∃ c : Nat, 0 < c ∧ c % 9 = 1 ∧ W c < W B ∧
    Meets T B c ∧ Meets T (9 * B - 1) (9 * c - 1)

/-- Direct (equal-or-unequal clock) merger of the two arms. -/
def Merged (T : Nat → Nat) (B : Nat) : Prop :=
  ∃ m : Nat, Meets T B m ∧ Meets T (9 * B - 1) m

/-- The four Paid alternatives of n-e21631ac52, with
`Contracted` and `SmallerPaths` kept as abstract predicates:
their definitions live in other modules and are not invented
here.  `PaidAlt` alone does not imply `Q`; see `q_of_paidAlt`
for the exact extra inputs each alternative needs. -/
def PaidAlt (T : Nat → Nat) (W : Nat → Nat)
    (Contracted SmallerPaths : Nat → Prop) (B : Nat) : Prop :=
  Merged T B ∨ Contracted B ∨ MeetsHelper T W B ∨ SmallerPaths B

theorem invariant_iterate {P : Nat → Prop} {T : Nat → Nat}
    (hinv : Invariant P T) (n x : Nat) :
    P x ↔ P (iter T n x) := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => exact (hinv x).trans (ih (x := T x))

theorem invariant_meets {P : Nat → Prop} {T : Nat → Nat}
    (hinv : Invariant P T) {x y : Nat} (h : Meets T x y) :
    P x ↔ P y := by
  obtain ⟨n, hn⟩ := h
  rw [← hn]
  exact invariant_iterate hinv n x

/-- Goal statement: a meets-`c` helper, with invariance and
Below at the parent, closes `Q P B`. -/
theorem q_of_meetsHelper {P : Nat → Prop} {T : Nat → Nat}
    {W : Nat → Nat} {B : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (h : MeetsHelper T W B) :
    Q P B := by
  obtain ⟨c, _hc0, hc, hW, hB, hB'⟩ := h
  exact (invariant_meets hinv hB).trans
    ((hbelow c hc hW).trans (invariant_meets hinv hB').symm)

/-- Parent form `B = 82 + 288 * h` (row-314 residual buyers). -/
theorem q_of_meetsHelper_parent {P : Nat → Prop} {T : Nat → Nat}
    {W : Nat → Nat} {h : Nat}
    (hinv : Invariant P T) (hbelow : Below W P (82 + 288 * h))
    (hpaid : MeetsHelper T W (82 + 288 * h)) :
    Q P (82 + 288 * h) :=
  q_of_meetsHelper hinv hbelow hpaid

/-- Merged alternative: direct meeting closes `Q` with no
Below hypothesis. -/
theorem q_of_merged {P : Nat → Prop} {T : Nat → Nat} {B : Nat}
    (hinv : Invariant P T) (h : Merged T B) :
    Q P B := by
  obtain ⟨m, hB, hB'⟩ := h
  exact (invariant_meets hinv hB).trans (invariant_meets hinv hB').symm

/-- Four-alternative assembly: `PaidAlt` closes `Q P B` given
invariance, Below, and the two explicit inputs that the
Contracted and SmallerPaths alternatives each imply `Q`
(those implications are other modules' content, not proved
or assumed silently here). -/
theorem q_of_paidAlt {P : Nat → Prop} {T : Nat → Nat}
    {W : Nat → Nat} {Contracted SmallerPaths : Nat → Prop} {B : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (hcontracted : Contracted B → Q P B)
    (hsmaller : SmallerPaths B → Q P B)
    (h : PaidAlt T W Contracted SmallerPaths B) :
    Q P B := by
  rcases h with h | h | h | h
  · exact q_of_merged hinv h
  · exact hcontracted h
  · exact q_of_meetsHelper hinv hbelow h
  · exact hsmaller h

/-- Gap countermodel (n-a4acd1f690): a direct merger of the
arms does **not** in general supply a meets-`c` helper.
With the constant step `T = fun _ => 0`, price `W = id` and
parent `B = 82`, both arms meet at `0`, but no admissible
cheaper `c` is met straight: the only points reached from
`82` are `82` itself (clock 0, not cheaper) and `0`
(not positive / not `≡ 1 (mod 9)`).  Hence an async merger
below the parent cannot be promoted to the meets-`c`
alternative without extra structure. -/
theorem merged_not_meetsHelper :
    Merged (fun _ => 0) 82 ∧ ¬ MeetsHelper (fun _ => 0) id 82 := by
  constructor
  · exact ⟨0, ⟨1, rfl⟩, ⟨1, rfl⟩⟩
  · rintro ⟨c, hc0, _hc, hW, ⟨n, hn⟩, -⟩
    simp only [id] at hW
    cases n with
    | zero =>
        simp only [iter] at hn
        omega
    | succ n =>
        have hconst : ∀ (k x : Nat), iter (fun _ => 0) (k + 1) x = 0 := by
          intro k
          induction k with
          | zero => intro x; rfl
          | succ k ih => intro x; exact ih 0
        rw [hconst n 82] at hn
        omega

end PaidMeetsQ
end CollatzConjecture
