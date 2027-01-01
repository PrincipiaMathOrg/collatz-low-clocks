import Collatz.Community.Ledger.WalletChartNaturalPrice
import Collatz.Community.Ledger.WalletChartNaturalPorts
import Collatz.Community.Ledger.WalletChartAllMembers

/-!
# Exhaustion certificate for the natural two-arm chart (lean-4f503e4c32e7)

A halted finite scan of both arms, `start false n` and `start true n` for every donor
`n < N`, rules out every `Match` + `Fee` ticket at `(z, R, g)` once
`W * axis z R ≤ 2^g * C N`. Halting is a *hypothesis* (`ScanHalts`), not an assumption
about all orbits. The proof uses the landed `price`, `genuine`, `forward`, `small_orbit`
and `owner_large`. A `Funded` variant goes through `WalletChartAllMembers.buy`.
There is also a fuelled Bool checker `scanOK`, proved sound (`scanHalts_of_scanOK`).
Mathematics: n-253b745cca and n-416a2353c0.
-/
namespace CollatzConjecture.WalletExhaustionCertificate
open WalletPositiveFareFloor (Path)
open WalletCriticalSampleCheck (Row axis)
open WalletLadderWords (C)
open WalletChartNaturalPorts (owner forward small_orbit owner_large genuine Safe)
open WalletChartNaturalPrice (W start Fee Match price)
local notation "T" => shortcutStep

/-- The halted-scan hypothesis at `(z, R, N)`. Donor `n` stops at a step `s` where one
arm is `≤ 2`, and before `s` the two arms never sit on the two owners at once. -/
def ScanHalts (z : Row) (R N : ℕ) : Prop :=
  ∀ n < N, ∃ s, (T^[s] (start false n) ≤ 2 ∨ T^[s] (start true n) ≤ 2) ∧
    ∀ j < s, ∀ b : Bool, ¬ (T^[j] (start false n) = owner z b R ∧
      T^[j] (start true n) = owner z (!b) R)

theorem iterate_pos {x : ℕ} (hx : 0 < x) (n : ℕ) : 0 < T^[n] x := by
  induction n with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [shortcutStep, Nat.even_iff]; split <;> omega

theorem start_pos (b : Bool) (u : ℕ) : 0 < start b u := by
  cases b <;> simp only [start] <;> positivity

theorem C_mono {u v : ℕ} (h : u ≤ v) : C u ≤ C v := by
  have fu : C u = C 0 + 2^20*(3^10*u) := by unfold C; ring
  have fv : C v = C 0 + 2^20*(3^10*v) := by unfold C; ring
  rw [fu, fv]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _

/-- An arm that has reached `≤ 2` can never later hit an owner. -/
theorem stopped_ne_owner {x s d : ℕ} (hx : 0 < x) (hs : T^[s] x ≤ 2) (z : Row) (b : Bool)
    (R : ℕ) : T^[s + d] x ≠ owner z b R := by
  have p := iterate_pos hx s
  rw [Nat.add_comm, Function.iterate_add_apply]
  intro e
  rcases small_orbit (x := T^[s] x) (by omega) d with h | h <;>
  · apply owner_large z b R
    rw [← e, h]; decide

/-- Core: a priced donor whose two arms land on the two owners at the same clock `j`
contradicts the halted scan. -/
theorem core {z : Row} {R g N : ℕ} (hN : W * axis z R ≤ 2^g * C N)
    (cert : ScanHalts z R N) {b : Bool} {j u : ℕ} (cost : 2^g * C u < W * axis z R)
    (lo : T^[j] (start false u) = owner z b R)
    (hi : T^[j] (start true u) = owner z (!b) R) : False := by
  have lt : u < N := by
    by_contra! hle
    have := Nat.mul_le_mul_left (2^g) (C_mono hle)
    omega
  obtain ⟨s, stop, pre⟩ := cert u lt
  by_cases js : j < s
  · exact pre j js b ⟨lo, hi⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp js)
    rcases stop with h | h
    · exact stopped_ne_owner (start_pos false u) h z b R lo
    · exact stopped_ne_owner (start_pos true u) h z (!b) R hi

theorem arm_false {z b R j h} {u : ℕ}
    (p : Path j h ((3199029554:ℤ)+3^19*(u:ℤ)) ((owner z b R:ℤ)+1)) :
    T^[j] (start false u) = owner z b R := by
  have lo : Path j h ((start false u:ℤ)+1) ((owner z b R:ℤ)+1) := by
    rw [show (start false u:ℤ)+1 = 3199029554+3^19*(u:ℤ) by simp [start]; ring]
    exact p
  have := forward lo
  omega

theorem arm_true {z b R j k} {u : ℕ}
    (p : Path j k ((2332092543642:ℤ)+3^25*(u:ℤ)) ((owner z (!b) R:ℤ)+1)) :
    T^[j] (start true u) = owner z (!b) R := by
  have hi : Path j k ((start true u:ℤ)+1) ((owner z (!b) R:ℤ)+1) := by
    rw [show (start true u:ℤ)+1 = 2332092543642+3^25*(u:ℤ) by simp [start]; ring]
    exact p
  have := forward hi
  omega

/-- **Exhaustion certificate** (the task statement). -/
theorem no_ticket (z : Row) (R g N : ℕ) (hN : W * axis z R ≤ 2^g * C N)
    (cert : ∀ n < N, ∃ s, (T^[s] (start false n) ≤ 2 ∨ T^[s] (start true n) ≤ 2) ∧
      ∀ j < s, ∀ b : Bool, ¬ (T^[j] (start false n) = owner z b R ∧
        T^[j] (start true n) = owner z (!b) R)) :
    ∀ (b : Bool) (j h k : ℕ) (n : ℤ), Match z b R j h k n → ¬ Fee z b j h g := by
  intro b j h k n m fit
  have pos := genuine m.1
  lift n to ℕ using pos
  exact core hN cert (price m.1 fit) (arm_false m.1) (arm_true m.2)

/-- The same with `Funded` (and the fault-table escape `away`) in place of `Fee`,
through `WalletChartAllMembers.buy`. -/
theorem no_funded_ticket (z : Row) (R g N : ℕ) (hN : W * axis z R ≤ 2^g * C N)
    (cert : ScanHalts z R N) (b : Bool) (j h k : ℕ) (n : ℤ)
    (m : Match z b R j h k n)
    (away : ∀ d, WalletChartFaultTables.Mem z g d → 2^g * C n.toNat ≠ W * axis z R + d) :
    ¬ WalletChartAllMembers.Funded z b j h k g := by
  intro fit
  obtain ⟨u, rfl, cost, -⟩ := WalletChartAllMembers.buy m fit away
  exact core hN cert cost (arm_false m.1) (arm_true m.2)

/-! ## A fuelled Bool checker, proved sound -/

/-- Run both arms from `x, y` for at most `fuel` steps. Answer `true` iff an arm reaches
`≤ 2` before any simultaneous owner hit. -/
def scanArm (z : Row) (R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, x, y =>
    if x ≤ 2 ∨ y ≤ 2 then true
    else if (x = owner z false R ∧ y = owner z true R) ∨
        (x = owner z true R ∧ y = owner z false R) then false
    else scanArm z R f (T x) (T y)

theorem scanArm_sound (z : Row) (R : ℕ) :
    ∀ (f x y : ℕ), scanArm z R f x y = true →
      ∃ s, (T^[s] x ≤ 2 ∨ T^[s] y ≤ 2) ∧
        ∀ j < s, ∀ b : Bool, ¬ (T^[j] x = owner z b R ∧ T^[j] y = owner z (!b) R) := by
  intro f
  induction f with
  | zero => intro x y h; simp [scanArm] at h
  | succ f ih =>
    intro x y h
    simp only [scanArm] at h
    by_cases stop : x ≤ 2 ∨ y ≤ 2
    · exact ⟨0, stop, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · rw [if_neg stop] at h
      by_cases hit : (x = owner z false R ∧ y = owner z true R) ∨
          (x = owner z true R ∧ y = owner z false R)
      · rw [if_pos hit] at h; exact absurd h Bool.false_ne_true
      · rw [if_neg hit] at h
        obtain ⟨s, hs, pre⟩ := ih (T x) (T y) h
        refine ⟨s+1, ?_, ?_⟩
        · simpa only [Function.iterate_succ_apply] using hs
        · intro j hj b
          cases j with
          | zero =>
            simp only [Function.iterate_zero, id]
            intro e; apply hit
            cases b
            · exact Or.inl e
            · exact Or.inr e
          | succ j =>
            simp only [Function.iterate_succ_apply]
            exact pre j (by omega) b

/-- The whole scan over donors `n < N`, each with `fuel` steps. -/
def scanOK (z : Row) (R N fuel : ℕ) : Bool :=
  (List.range N).all (fun n => scanArm z R fuel (start false n) (start true n))

theorem scanHalts_of_scanOK {z : Row} {R N fuel : ℕ} (ok : scanOK z R N fuel = true) :
    ScanHalts z R N := by
  intro n hn
  simp only [scanOK, List.all_eq_true, List.mem_range] at ok
  exact scanArm_sound z R fuel _ _ (ok n hn)

/-- Checker form of the certificate. -/
theorem no_ticket_of_scanOK (z : Row) (R g N fuel : ℕ) (hN : W * axis z R ≤ 2^g * C N)
    (ok : scanOK z R N fuel = true) :
    ∀ (b : Bool) (j h k : ℕ) (n : ℤ), Match z b R j h k n → ¬ Fee z b j h g :=
  no_ticket z R g N hN (scanHalts_of_scanOK ok)

/-- Small instance, checked by the kernel (`decide +kernel`, no `native_decide`):
donors `n < 4` at `R = 0` on every row halt within 1000 steps. -/
theorem scanOK_small (z : Row) : scanOK z 0 4 1000 = true := by
  cases z <;> decide +kernel

theorem no_ticket_small (z : Row) (g : ℕ) (hN : W * axis z 0 ≤ 2^g * C 4) :
    ∀ (b : Bool) (j h k : ℕ) (n : ℤ), Match z b 0 j h k n → ¬ Fee z b j h g :=
  no_ticket_of_scanOK z 0 g 4 1000 hN (scanOK_small z)

#print axioms no_ticket
#print axioms no_funded_ticket
#print axioms no_ticket_of_scanOK
#print axioms no_ticket_small

end CollatzConjecture.WalletExhaustionCertificate
