import Mathlib
import Collatz.Community.Ledger.F319PRecurrence

/-!
[lean-h] Stage3 draft (DO NOT SUBMIT until F319PRecurrence
lands): finite certification of the paper gmin(d) table
in the correct termC model.  Generator for nondecreasing
sequences with entries <= 4, completeness, and a Nat
Bool checker bridged to FeasibleSeqC.  Per-d decide
checks (no native_decide) are added once the bridge
lands; hardest case d=8, g=9: 1287 sequences length < 9.
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319GminCert

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence

/-- Cell residue `68 * 2^-d` mod 243. -/
def zcellC (d : ℕ) : ZMod (3 ^ 5) :=
  68 * ((2 : ZMod (3 ^ 5))⁻¹) ^ d

/-- Partial target at level `c`: `68 * 2^-d` mod `3^(c+1)`. -/
def targetC (d c : ℕ) : ZMod (3 ^ (c + 1)) :=
  68 * ((2 : ZMod (3 ^ (c + 1)))⁻¹) ^ d

/-- Nondecreasing sequences of length `k` with entries
in `[lo, 4]`. -/
def genFrom : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, lo =>
      (List.range' lo (5 - lo)).flatMap fun a =>
        (genFrom k a).map fun L => a :: L

theorem genFrom_complete (k : ℕ) :
    ∀ (lo : ℕ) (L : List ℕ), L.length = k →
      L.Pairwise (· ≤ ·) →
      (∀ x ∈ L, lo ≤ x ∧ x ≤ 4) →
      L ∈ genFrom k lo := by
  induction k with
  | zero =>
    intro lo L hlen _ _
    have : L = [] := List.eq_nil_of_length_eq_zero hlen
    simp [this, genFrom]
  | succ k ih =>
    intro lo L hlen hpair hbound
    cases L with
    | nil => simp at hlen
    | cons a L =>
      have hlen' : L.length = k := by
        simpa using hlen
      rw [List.pairwise_cons] at hpair
      have ha := hbound a (by simp)
      have htail : ∀ x ∈ L, a ≤ x ∧ x ≤ 4 := by
        intro x hx
        exact ⟨hpair.1 x hx,
          (hbound x (List.mem_cons_of_mem a hx)).2⟩
      have hmem : L ∈ genFrom k a := ih a L hlen' hpair.2 htail
      have harange : a ∈ List.range' lo (5 - lo) := by
        rw [List.mem_range']
        exact ⟨a - lo, by omega, by omega⟩
      simp only [genFrom]
      exact List.mem_flatMap.mpr ⟨a, harange,
        List.mem_map.mpr ⟨L, hmem, rfl⟩⟩

/-- Nat mirror of the correct residue sum: `122 = 2^-1`
mod 243. -/
def seqSumNat : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, b :: L => 3 ^ b * 122 ^ (b + i + 1) + seqSumNat (i + 1) L

/-- Nat mirror of the partial sum at level `c`, with
`inv2Nat c = 2^-1` mod `3^(c+1)` for `c <= 3`. -/
def inv2Nat : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 14
  | _ => 41

def partialSumNat (c : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, b :: L =>
      (if b ≤ c then 3 ^ b * inv2Nat c ^ (b + i + 1) else 0)
        + partialSumNat c (i + 1) L

theorem natCast_eq_inv_two {n k : ℕ}
    (hk : (2 : ZMod n) * ((k : ℕ) : ZMod n) = 1)
    (hk' : ((k : ℕ) : ZMod n) * (2 : ZMod n) = 1) :
    ((k : ℕ) : ZMod n) = (2 : ZMod n)⁻¹ := by
  have hunit : IsUnit (2 : ZMod n) :=
    ⟨⟨2, ((k : ℕ) : ZMod n), hk, hk'⟩, rfl⟩
  have h1 : (2 : ZMod n) * (2 : ZMod n)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hunit
  calc ((k : ℕ) : ZMod n)
      = ((k : ℕ) : ZMod n)
          * ((2 : ZMod n) * (2 : ZMod n)⁻¹) := by
        rw [h1, mul_one]
    _ = (2 : ZMod n)⁻¹ := by
        rw [← mul_assoc, hk', one_mul]

theorem termC_five_eq_cast (b i : ℕ) :
    termC 5 b i
      = ((3 ^ b * 122 ^ (b + i + 1) : ℕ) : ZMod (3 ^ 5)) := by
  unfold termC
  have h122 : ((122 : ℕ) : ZMod (3 ^ 5))
      = (2 : ZMod (3 ^ 5))⁻¹ :=
    natCast_eq_inv_two (by decide) (by decide)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, h122]
  norm_num

theorem residueSeqFrom_eq_cast (L : List ℕ) :
    ∀ i : ℕ, residueSeqFrom i L
      = ((seqSumNat i L : ℕ) : ZMod (3 ^ 5)) := by
  induction L with
  | nil => intro i; simp [residueSeqFrom, seqSumNat]
  | cons b L ih =>
    intro i
    simp only [residueSeqFrom, seqSumNat]
    rw [termC_five_eq_cast, ih, Nat.cast_add]

theorem zcellC_eq_cast (d : ℕ) :
    zcellC d = ((68 * 122 ^ d : ℕ) : ZMod (3 ^ 5)) := by
  unfold zcellC
  have h122 : ((122 : ℕ) : ZMod (3 ^ 5))
      = (2 : ZMod (3 ^ 5))⁻¹ :=
    natCast_eq_inv_two (by decide) (by decide)
  rw [Nat.cast_mul, Nat.cast_pow, h122]
  norm_num

/-- Bool checker for correct-model feasibility at `d`:
residue and all four partials, in Nat arithmetic. -/
def checkSeq (d : ℕ) (L : List ℕ) : Bool :=
  (seqSumNat 0 L % 243 == (68 * 122 ^ d) % 243)
    && (partialSumNat 0 0 L % 3 == (68 * 2 ^ d) % 3)
    && (partialSumNat 1 0 L % 9 == (68 * 5 ^ d) % 9)
    && (partialSumNat 2 0 L % 27 == (68 * 14 ^ d) % 27)
    && (partialSumNat 3 0 L % 81 == (68 * 41 ^ d) % 81)

theorem inv2Nat_cast_eq_inv (c : ℕ) (hc : c < 4) :
    ((inv2Nat c : ℕ) : ZMod (3 ^ (c + 1)))
      = (2 : ZMod (3 ^ (c + 1)))⁻¹ := by
  interval_cases c <;>
    exact natCast_eq_inv_two (by decide) (by decide)

theorem termC_partial_eq_cast (c : ℕ) (hc : c < 4)
    (b i : ℕ) :
    termC (c + 1) b i
      = ((3 ^ b * inv2Nat c ^ (b + i + 1) : ℕ)
          : ZMod (3 ^ (c + 1))) := by
  unfold termC
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    inv2Nat_cast_eq_inv c hc]
  norm_num

theorem partialSeqFrom_eq_cast (c : ℕ) (hc : c < 4)
    (L : List ℕ) :
    ∀ i : ℕ, partialSeqFrom c i L
      = ((partialSumNat c i L : ℕ) : ZMod (3 ^ (c + 1))) := by
  induction L with
  | nil => intro i; simp [partialSeqFrom, partialSumNat]
  | cons b L ih =>
    intro i
    simp only [partialSeqFrom, partialSumNat]
    by_cases hb : b ≤ c
    · rw [if_pos hb, if_pos hb]
      rw [termC_partial_eq_cast c hc, ih, Nat.cast_add]
    · rw [if_neg hb, if_neg hb]
      rw [ih, Nat.cast_add, Nat.cast_zero, zero_add]

theorem targetC_eq_cast (d c : ℕ) (hc : c < 4) :
    targetC d c
      = ((68 * inv2Nat c ^ d : ℕ) : ZMod (3 ^ (c + 1))) := by
  unfold targetC
  rw [Nat.cast_mul, Nat.cast_pow, inv2Nat_cast_eq_inv c hc]
  norm_num

theorem natCast_eq_iff_mod {n a b : ℕ} :
    ((a : ℕ) : ZMod n) = ((b : ℕ) : ZMod n)
      ↔ a % n = b % n := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast] using hv
  · intro h
    rw [← ZMod.natCast_mod a n, ← ZMod.natCast_mod b n, h]

theorem feasibleSeqC_checkSeq {d : ℕ} {L : List ℕ}
    (h : FeasibleSeqC (zcellC d) (targetC d) L) :
    checkSeq d L = true := by
  obtain ⟨hres, hpart⟩ := h
  rw [residueSeqFrom_eq_cast, zcellC_eq_cast] at hres
  have hres' : seqSumNat 0 L % 243
      = (68 * 122 ^ d) % 243 :=
    natCast_eq_iff_mod.mp hres
  have key : ∀ c < 4, partialSumNat c 0 L % 3 ^ (c + 1)
      = (68 * inv2Nat c ^ d) % 3 ^ (c + 1) := by
    intro c hc
    have hp := hpart c hc
    rw [partialSeqFrom_eq_cast c hc, targetC_eq_cast d c hc]
      at hp
    exact natCast_eq_iff_mod.mp hp
  simp only [checkSeq, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨hres', key 0 (by norm_num)⟩,
    key 1 (by norm_num)⟩, key 2 (by norm_num)⟩,
    key 3 (by norm_num)⟩

theorem feasibleSeqC_of_checkSeq {d : ℕ} {L : List ℕ}
    (h : checkSeq d L = true) :
    FeasibleSeqC (zcellC d) (targetC d) L := by
  simp only [checkSeq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hres', hp0⟩, hp1⟩, hp2⟩, hp3⟩ := h
  have key : ∀ c < 4, partialSumNat c 0 L % 3 ^ (c + 1)
      = (68 * inv2Nat c ^ d) % 3 ^ (c + 1) := by
    intro c hc
    interval_cases c
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
  refine ⟨?_, ?_⟩
  · rw [residueSeqFrom_eq_cast, zcellC_eq_cast]
    exact natCast_eq_iff_mod.mpr hres'
  · intro c hc
    rw [partialSeqFrom_eq_cast c hc, targetC_eq_cast d c hc]
    exact natCast_eq_iff_mod.mpr (key c hc)

/-- `gmin` lower bound from a finite Bool check over
generated nondecreasing sequences: if every generated
sequence of length `< g` fails the checker, no word
with fewer than `g` evens is feasible at `d`.  The
per-`d` hypothesis is discharged by `decide`. -/
theorem gmin_lower_bound_of_check {d g : ℕ}
    (hcheck : ∀ k < g, ∀ L ∈ genFrom k 0,
      checkSeq d L = false)
    {W : List Bool} (hW : evens W < g) :
    ¬ FeasibleWordC (zcellC d) (targetC d) W := by
  apply gmin_lower_bound_C _ hW
  intro L hpair hle hlen hfeas
  have hmem : L ∈ genFrom L.length 0 :=
    genFrom_complete L.length 0 L rfl hpair
      (fun x hx => ⟨Nat.zero_le x, hle x hx⟩)
  have hfalse := hcheck L.length hlen L hmem
  rw [feasibleSeqC_checkSeq hfeas] at hfalse
  exact Bool.noConfusion hfalse

end CollatzConjecture.F319GminCert
