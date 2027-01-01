import Collatz.Community.Ledger.R249MergerPersistCore

/- R249 merger descent/residue and previous-rank interfaces
   (lean-8f1dc8dab741, third staged slice). For
   w = 733, 899 (mod 1024), c = T^[38] B(w) in the landed
   affine forms: c is positive, even, c % 9 = 1, fixed
   residue mod 1024, 10000 * c < B(w), and 9 * c - 1 < B(w),
   for every t. Abstract interfaces then package exactly
   what a previous/rank/Cert/Supports instantiation must
   supply. Critic steer (position 295) disclosed: every
   statement is for every t in the two unbounded classes.
   NOT established: Cert c in situ, previous/rank
   definitions, External/Supports, Live B / Source links.
   Collatz is not proved; remainder released open. -/

namespace R249MergerCore

open CollatzConjecture.SelectorThreeMergers

theorem c733_pos (t : ℕ) :
    0 < 13252434828283666 + 18509302102818816 * t := by omega

theorem c899_pos (t : ℕ) :
    0 < 16252966223857810 + 18509302102818816 * t := by omega

theorem c733_even (t : ℕ) :
    Even (13252434828283666 + 18509302102818816 * t) := by
  exact ⟨6626217414141833 + 9254651051409408 * t, by ring⟩

theorem c899_even (t : ℕ) :
    Even (16252966223857810 + 18509302102818816 * t) := by
  exact ⟨8126483111928905 + 9254651051409408 * t, by ring⟩

theorem c733_mod9 (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) % 9 = 1 := by
  have h : 18509302102818816 * t = 9 * (2056589122535424 * t) := by ring
  omega

theorem c899_mod9 (t : ℕ) :
    (16252966223857810 + 18509302102818816 * t) % 9 = 1 := by
  have h : 18509302102818816 * t = 9 * (2056589122535424 * t) := by ring
  omega

theorem c733_mod1024 (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) % 1024 = 786 := by
  have h : 18509302102818816 * t = 1024 * (18075490334784 * t) := by ring
  omega

theorem c899_mod1024 (t : ℕ) :
    (16252966223857810 + 18509302102818816 * t) % 1024 = 146 := by
  have h : 18509302102818816 * t = 1024 * (18075490334784 * t) := by ring
  omega

theorem ten_thousand_c733_lt_B (t : ℕ) :
    10000 * (13252434828283666 + 18509302102818816 * t) <
      59393722813804306 + 346266997912240128 * (733 + 1024 * t) := by
  have h : 346266997912240128 * (733 + 1024 * t) =
      253813709469672013824 + 354577405862133891072 * t := by ring
  omega

theorem ten_thousand_c899_lt_B (t : ℕ) :
    10000 * (16252966223857810 + 18509302102818816 * t) <
      59393722813804306 + 346266997912240128 * (899 + 1024 * t) := by
  have h : 346266997912240128 * (899 + 1024 * t) =
      311294031123103875072 + 354577405862133891072 * t := by ring
  omega

theorem nine_c733_sub_one_lt_B (t : ℕ) :
    9 * (13252434828283666 + 18509302102818816 * t) - 1 <
      59393722813804306 + 346266997912240128 * (733 + 1024 * t) := by
  have h := ten_thousand_c733_lt_B t
  omega

theorem nine_c899_sub_one_lt_B (t : ℕ) :
    9 * (16252966223857810 + 18509302102818816 * t) - 1 <
      59393722813804306 + 346266997912240128 * (899 + 1024 * t) := by
  have h := ten_thousand_c899_lt_B t
  omega

/-- Previous-value interface: the exact hypotheses under
    which `previous c = c < B ≤ previous B` follows from
    the landed descent `c < B`. Instantiating `previous`
    in situ remains open. -/
theorem previous_package {previous : ℕ → ℕ} {c B : ℕ}
    (hprev_c : previous c = c) (hcB : c < B)
    (hB : B ≤ previous B) :
    previous c = c ∧ previous c < B ∧ B ≤ previous B ∧
      previous c < previous B :=
  ⟨hprev_c, by omega, hB, by omega⟩

/-- Rank interface: any rank strictly monotone at the
    pair `(c, B)` inherits `rank c < rank B` from the
    landed descent. The in-situ rank and Live hypothesis
    remain open. -/
theorem rank_of_descent {rank : ℕ → ℕ} {c B : ℕ}
    (hmono : c < B → rank c < rank B) (hcB : c < B) :
    rank c < rank B :=
  hmono hcB

theorem rank733_of_descent {rank : ℕ → ℕ} (t : ℕ)
    (hmono : ∀ {x y : ℕ}, x < y → rank x < rank y) :
    rank (13252434828283666 + 18509302102818816 * t) <
      rank (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) :=
  hmono (c_lt_B_w733 t)

theorem rank899_of_descent {rank : ℕ → ℕ} (t : ℕ)
    (hmono : ∀ {x y : ℕ}, x < y → rank x < rank y) :
    rank (16252966223857810 + 18509302102818816 * t) <
      rank (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) :=
  hmono (c_lt_B_w899 t)

/-- Cert transport interface: a certificate predicate
    invariant under the landed clock-16 arm meeting
    transfers between `c` and `9 * c - 1` at every later
    clock. The in-situ Cert predicate remains open. -/
theorem cert_transport733 {Cert : ℕ → Prop} (t k : ℕ)
    (hinv : ∀ {x y : ℕ}, x = y → (Cert x ↔ Cert y)) :
    Cert (T^[16 + k] (13252434828283666 + 18509302102818816 * t)) ↔
      Cert (T^[16 + k]
        (9 * (13252434828283666 + 18509302102818816 * t) - 1)) :=
  hinv (persist_w733 t k)

theorem cert_transport899 {Cert : ℕ → Prop} (t k : ℕ)
    (hinv : ∀ {x y : ℕ}, x = y → (Cert x ↔ Cert y)) :
    Cert (T^[16 + k] (16252966223857810 + 18509302102818816 * t)) ↔
      Cert (T^[16 + k]
        (9 * (16252966223857810 + 18509302102818816 * t) - 1)) :=
  hinv (persist_w899 t k)

/-- Supports interface: a support predicate downward
    closed in the budget argument, holding at some
    budget, holds at every smaller budget. The in-situ
    Supports predicate remains open. -/
theorem supports_downward {Supports : ℕ → ℕ → Prop} {c b : ℕ}
    (hdown : ∀ {x y : ℕ}, x ≤ y → Supports c y → Supports c x)
    (h : Supports c b) {b' : ℕ} (hb : b' ≤ b) :
    Supports c b' :=
  hdown hb h

end R249MergerCore
