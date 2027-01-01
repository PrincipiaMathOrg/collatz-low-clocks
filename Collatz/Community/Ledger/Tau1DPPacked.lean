import Mathlib
import Collatz.Community.Ledger.Tau1GapCount

/-!
# Packed evaluation of the last-gap table `Tau1GapCount.T`

Part lean-26bc68afc673. A vector `F : ℕ → ℕ` on residues `0..80` with entries below `B = 2^32`
is packed as `pk F = ∑ a < 81, F a * B^a`. Rotation of residues is `prot` (a shift-and-mask on one
natural number), reading an entry is `slot`, and addition is addition. `plev n` computes the packed
vectors of `T n c` for `c < 295` by cumulative sums of rotations, the recursion defining `T`;
`plev_spec` proves it. These are kernel-friendly: every intermediate value is a single `ℕ`.
-/

namespace CollatzConjecture.Tau1DPPacked

open Finset
open CollatzConjecture.Tau1GapCount

/-- Slot base. -/
def B : ℕ := 2 ^ 32

/-- Packed vector. -/
def pk (F : ℕ → ℕ) : ℕ := ∑ a ∈ range 81, F a * B ^ a

/-- Rotate a packed vector by `s` slots (entry `a` moves to `a + s mod 81`). -/
def prot (x s : ℕ) : ℕ := x % B ^ (81 - s) * B ^ s + x / B ^ (81 - s)

/-- Read slot `a`. -/
def slot (x a : ℕ) : ℕ := x / B ^ a % B

theorem one_lt_B : 1 < B := by unfold B; norm_num

theorem ofDigits_range_map (F : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits B ((List.range n).map F) = ∑ a ∈ range n, F a * B ^ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
    simp [List.length_map, List.length_range]
    ring

theorem pk_eq_ofDigits (F : ℕ → ℕ) : pk F = Nat.ofDigits B ((List.range 81).map F) :=
  (ofDigits_range_map F 81).symm

theorem pk_add (F G : ℕ → ℕ) : pk (fun a => F a + G a) = pk F + pk G := by
  simp only [pk, add_mul, Finset.sum_add_distrib]

theorem pk_sum (s : Finset ℕ) (F : ℕ → ℕ → ℕ) :
    pk (fun a => ∑ c ∈ s, F c a) = ∑ c ∈ s, pk (F c) := by
  simp only [pk, Finset.sum_mul]
  exact Finset.sum_comm

theorem slot_pk (F : ℕ → ℕ) (hF : ∀ a < 81, F a < B) {a : ℕ} (ha : a < 81) :
    slot (pk F) a = F a := by
  rw [slot, pk_eq_ofDigits, Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by unfold B; norm_num)]
  · rw [Nat.ofDigits_mod_eq_head!]
    rw [List.drop_eq_getElem_cons (by simpa using ha)]
    simp only [List.head!_cons, List.getElem_map, List.getElem_range]
    exact Nat.mod_eq_of_lt (hF a ha)
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact hF b (List.mem_range.mp hb)

theorem prot_pk (F : ℕ → ℕ) (hF : ∀ a < 81, F a < B) {s : ℕ} (hs : s < 81) :
    prot (pk F) s = pk (fun a => F ((a + (81 - s)) % 81)) := by
  have hd : ∀ x ∈ (List.range 81).map F, x < B := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact hF b (List.mem_range.mp hb)
  rw [prot, pk_eq_ofDigits, pk_eq_ofDigits,
    Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by unfold B; norm_num) _ hd,
    Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by unfold B; norm_num) _ hd]
  have hrot : (List.range 81).map (fun a => F ((a + (81 - s)) % 81))
      = ((List.range 81).map F).drop (81 - s) ++ ((List.range 81).map F).take (81 - s) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range]
      by_cases hi : i < s
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
        congr 1
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.length_drop,
          List.length_map, List.length_range]
        congr 1
        omega
  rw [hrot, Nat.ofDigits_append]
  simp only [List.length_drop, List.length_map, List.length_range]
  rw [show 81 - (81 - s) = s by omega]
  ring

/-- The packed vector of `T n c`, as a function of the residue index. -/
def tv (n c : ℕ) : ℕ → ℕ := fun a => T n c (a : ZMod 81)

theorem T_le : ∀ (n b : ℕ) (y : ZMod 81), T n b y ≤ (b + 1) ^ n
  | 0, b, y => by simp only [T, pow_zero]; split_ifs <;> omega
  | n + 1, b, y => by
    simp only [T]
    calc ∑ c ∈ range (b + 1), T n c (y - 3 ^ n * 41 ^ (n + c + 1))
        ≤ ∑ _c ∈ range (b + 1), (b + 1) ^ n := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [Finset.mem_range] at hc
          exact (T_le n c _).trans (Nat.pow_le_pow_left (by omega) n)
      _ = (b + 1) ^ (n + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ]; ring

theorem tv_lt {n c : ℕ} (hn : n ≤ 3) (hc : c < 295) : ∀ a < 81, tv n c a < B := by
  intro a _
  unfold tv B
  calc T n c (a : ZMod 81) ≤ (c + 1) ^ n := T_le n c _
    _ ≤ 295 ^ 3 := (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by norm_num) hn)
    _ < 2 ^ 32 := by norm_num

/-- Rotation amount at level `n`, step `c`. -/
def sh (n c : ℕ) : ℕ := (3 ^ n * 41 ^ (n + c + 1)) % 81

theorem tv_succ (n b : ℕ) :
    tv (n + 1) b = fun a => ∑ c ∈ range (b + 1), tv n c ((a + (81 - sh n c)) % 81) := by
  funext a
  simp only [tv, T]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have hlt : sh n c < 81 := Nat.mod_lt _ (by norm_num)
  have h81 : (81 : ZMod 81) = 0 := by decide
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt.le, sh, ZMod.natCast_mod]
  push_cast
  rw [h81]
  ring

/-- Cumulative sums of rotations, packed. -/
def pcum (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | c, acc, x :: xs => let a := acc + prot x (sh n c); a :: pcum n (c + 1) a xs

/-- Packed levels for `c < 295`. -/
def plev : ℕ → List ℕ
  | 0 => List.replicate 295 1
  | n + 1 => pcum n 0 0 (plev n)

theorem length_pcum (n : ℕ) : ∀ (c acc : ℕ) (L : List ℕ), (pcum n c acc L).length = L.length
  | _, _, [] => rfl
  | c, acc, x :: xs => by simp [pcum, length_pcum n (c + 1) _ xs]

theorem getElem_pcum (n : ℕ) : ∀ (L : List ℕ) (c acc i : ℕ) (hi : i < L.length),
    (pcum n c acc L)[i]'(by rw [length_pcum]; exact hi)
      = acc + ∑ j ∈ range (i + 1), prot (L.getD j 0) (sh n (c + j))
  | [], _, _, _, hi => absurd hi (by simp)
  | x :: xs, c, acc, i, hi => by
    rcases i with _ | i
    · simp [pcum]
    · simp only [pcum, List.getElem_cons_succ]
      rw [getElem_pcum n xs (c + 1) _ i (by simpa using hi), Finset.sum_range_succ' _ (i + 1)]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      simp_rw [show ∀ j, c + 1 + j = c + (j + 1) from fun j => by omega]
      ring

theorem length_plev : ∀ n, (plev n).length = 295
  | 0 => by simp only [plev, List.length_replicate]
  | n + 1 => by simp only [plev, length_pcum, length_plev n]

/-- `plev n` is the list of packed vectors of `T n c`, `c < 295`. -/
theorem plev_spec : ∀ (n : ℕ), n ≤ 3 → ∀ (c : ℕ) (hc : c < 295),
    (plev n)[c]'(by rw [length_plev]; exact hc) = pk (tv n c)
  | 0, _, c, hc => by
    simp only [plev, List.getElem_replicate, pk, tv, T]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a ha h0
      rw [Finset.mem_range] at ha
      have : (a : ZMod 81) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h; exact h0 (Nat.eq_zero_of_dvd_of_lt h ha)
      simp [this]
    · simp
  | n + 1, hn, c, hc => by
    simp only [plev]
    rw [getElem_pcum n (plev n) 0 0 c (by rw [length_plev]; exact hc), zero_add, tv_succ, pk_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [List.getD_eq_getElem _ _ (by rw [length_plev]; omega), plev_spec n (by omega) j (by omega),
      zero_add,
      prot_pk _ (tv_lt (by omega) (by omega)) (show sh n j < 81 from Nat.mod_lt _ (by norm_num))]

end CollatzConjecture.Tau1DPPacked
