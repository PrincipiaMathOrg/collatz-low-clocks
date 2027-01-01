import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314WorksheetSourcePhase
open Row314CommonRank (Below)

abbrev domain (j : ℕ) := 14923 + 16384*j
abbrev sourceIndex (s : ℕ) := domain (321148848 + 1162261467*s)
abbrev Original (P : ℕ → Prop) (u : ℕ) :=
  Below Row314CriticalOriginal.old P (82 + 576*u) → ThreeLowPairRank.Q P (82 + 576*u)

structure Row where
  ell : ℕ
  start : ℕ
  step : ℕ
  phase : ℕ

def Row.cell (r : Row) : ℕ × ℕ := (domain r.start, 16384*r.step)
def rows : List Row := [
  ⟨13, 1, 2, 1⟩,
  ⟨14, 2, 4, 2⟩,
  ⟨15, 4, 8, 4⟩,
  ⟨16, 0, 16, 0⟩,
  ⟨17, 24, 32, 24⟩,
  ⟨18, 8, 64, 8⟩,
  ⟨19, 104, 128, 40⟩,
  ⟨20, 40, 256, 232⟩,
  ⟨21, 168, 512, 104⟩,
  ⟨22, 424, 1024, 872⟩,
  ⟨23, 936, 2048, 360⟩,
  ⟨24, 4008, 4096, 1384⟩,
  ⟨25, 1960, 8192, 3432⟩,
  ⟨26, 6056, 16384, 15720⟩,
  ⟨27, 30632, 32768, 23912⟩,
  ⟨28, 14248, 65536, 7528⟩,
  ⟨29, 47016, 131072, 40296⟩,
  ⟨31, 112552, 524288, 367976⟩]

def excluded : List ℕ := [105832, 236904, 499048]

private def valid (r : Row) : Prop :=
  r.phase < r.step ∧ Nat.Coprime 1162261467 r.step ∧
  Nat.ModEq r.step (321148848 + 1162261467*r.phase) r.start ∧
  r.step ∣ 524288 ∧ excluded.all (fun e => decide (e % r.step ≠ r.phase)) = true
private instance (r : Row) : Decidable (valid r) := by unfold valid; infer_instance

private theorem certified : rows.all (fun r => decide (valid r)) = true := by decide +kernel

/-- The original comparison along an arbitrary natural lift of any one of the eighteen rows. -/
theorem original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (funded : ∀ s, s % 524288 ∉ excluded → Original P (sourceIndex s))
    {r : Row} (listed : r ∈ rows) (n : ℕ) : Original P (r.cell.1 + r.cell.2*n) := by
  obtain ⟨small, unit, align, divides, misses⟩ := of_decide_eq_true (List.all_eq_true.mp certified r listed)
  let j := r.start+r.step*n
  have physical : r.cell.1 + r.cell.2*n = domain j := by unfold Row.cell domain j; ring
  rw [physical]
  by_cases hit : j % 1162261467 = 321148848
  · let s := j / 1162261467
    have clock : j = 321148848+1162261467*s := by
      simpa only [s, hit] using (Nat.mod_add_div j 1162261467).symm
    obtain ⟨k, h⟩ := Row314RunOneSourceIndex.source_parameter small unit align clock
    have sc : s % r.step = r.phase := by
      calc
        s % r.step = (r.phase + r.step*k) % r.step := congrArg (fun z => z % r.step) h
        _ = r.phase := by simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt small]
    have active : s % 524288 ∉ excluded := by
      intro bad
      have avoid := of_decide_eq_true (List.all_eq_true.mp misses _ bad)
      exact avoid (by rw [Nat.mod_mod_of_dvd _ divides, sc])
    rw [clock]
    exact funded s active
  · exact Row314RunOneSourceOriginalClient.off_phase j hit inv

#print axioms original
end CollatzConjecture.Row314WorksheetSourcePhase
