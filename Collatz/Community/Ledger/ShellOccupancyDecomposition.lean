import Mathlib
import Collatz.Community.Ledger.ShellRunStructure

/-!
# Shell occupancy as a weighted tail over entries

Source: n-c6f5f149d2 §3 (@bradley), with n-cdc16ee1ea; part lean-7fdccbe68131.

Setting. `f : ℕ → ℕ` is any map (the Syracuse odd map in the application), `y t = f^[t] x₀`, and
the shell is `[2^k, 2^(k+1))`. Over the horizon `t < T`:

* `ShellRunStructure.occ y k T` counts visits;
* `IsEntry t`: `y t` is in the shell and `t = 0` or `y (t-1)` is not;
* `RunGe k x m`: `f^[j] x` is in the shell for every `j < m` (a run of at least `m` visits);
* `entM m`: entries `t < T` with `t + m ≤ T` and `RunGe k (y t) m`; `E_m = (entM m).card`.

Results.

* `occ_eq_sum`: `occ = ∑_{m=1}^{T} E_m` exactly (layer cake: a visit `s` is the `m`-th visit of
  the run entered at `t`, `s = t + m - 1`); `occ_eq_sum_of_cap`: the same sum stops at `R` when no
  run from a visited point has `R + 1` visits.
* `entM_card_le_entries`, `entM_card_le_starts`: `E_m ≤ E(k)`, and `E_m ≤ #{odd x in the shell
  with RunGe k x m}` when the orbit prefix is odd and has no repeated value.
* `occ_le_sum_min`: with `E(k) ≤ E`, run cap `R`, and the counting hypothesis
  `#{odd x in the shell with RunGe k x m} ≤ m (1 + 2^k / 3^(m-1))` for `1 ≤ m ≤ R` (kept as a
  hypothesis, as in the source), `occ ≤ ∑_{m=1}^{R} min(E, m (1 + 2^k / 3^(m-1)))` in `ℚ`.

Nothing here bounds `occ` by `k²`.
-/

namespace ShellOccupancyDecomposition

open Finset

/-- Membership in the shell `[2^k, 2^(k+1))`. -/
abbrev InShell (k x : ℕ) : Prop := 2 ^ k ≤ x ∧ x < 2 ^ (k + 1)

section Orbit

variable (f : ℕ → ℕ) (x0 k T : ℕ)

/-- A run of at least `m` visits from `x`. -/
abbrev RunGe (x m : ℕ) : Prop := ∀ j < m, InShell k (f^[j] x)

/-- An entry into the shell at time `t`. -/
abbrev IsEntry (t : ℕ) : Prop :=
  InShell k (f^[t] x0) ∧ (t = 0 ∨ ¬ InShell k (f^[t - 1] x0))

/-- Entry times `t < T`. -/
def entries : Finset ℕ := (range T).filter (IsEntry f x0 k)

/-- Entry times whose run has at least `m` visits inside the horizon. -/
def entM (m : ℕ) : Finset ℕ :=
  (range T).filter (fun t => IsEntry f x0 k t ∧ t + m ≤ T ∧ RunGe f k (f^[t] x0) m)

/-- Odd points of the shell with a run of at least `m` visits. -/
def starts (m : ℕ) : Finset ℕ :=
  (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun x => x % 2 = 1 ∧ RunGe f k x m)

/-- Number of consecutive shell visits ending at time `s`. -/
def depth : ℕ → ℕ
  | 0 => if InShell k (f^[0] x0) then 1 else 0
  | s + 1 => if InShell k (f^[s + 1] x0) then depth s + 1 else 0

theorem occ_eq : ShellRunStructure.occ (fun t => f^[t] x0) k T =
    ((range T).filter (fun s => InShell k (f^[s] x0))).card := rfl

variable {f x0 k T}

theorem depth_zero : depth f x0 k 0 = if InShell k (f^[0] x0) then 1 else 0 := rfl

theorem depth_succ (s : ℕ) :
    depth f x0 k (s + 1) = if InShell k (f^[s + 1] x0) then depth f x0 k s + 1 else 0 := rfl

theorem depth_succ_of {s : ℕ} (h : InShell k (f^[s + 1] x0)) :
    depth f x0 k (s + 1) = depth f x0 k s + 1 := by
  rw [depth_succ]
  split_ifs
  rfl

theorem depth_succ_of_not {s : ℕ} (h : ¬ InShell k (f^[s + 1] x0)) :
    depth f x0 k (s + 1) = 0 := by
  rw [depth_succ]
  split_ifs
  rfl

theorem depth_pos_iff (s : ℕ) : 0 < depth f x0 k s ↔ InShell k (f^[s] x0) := by
  cases s with
  | zero =>
    rw [depth_zero]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => Nat.one_pos⟩
    · exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩
  | succ s =>
    rw [depth_succ]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => Nat.succ_pos _⟩
    · exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

theorem depth_le (s : ℕ) : depth f x0 k s ≤ s + 1 := by
  induction s with
  | zero => rw [depth_zero]; split_ifs <;> omega
  | succ s ih => rw [depth_succ]; split_ifs <;> omega

theorem depth_run (s : ℕ) : ∀ i < depth f x0 k s, InShell k (f^[s - i] x0) := by
  induction s with
  | zero =>
    intro i hi
    have h0 : 0 < depth f x0 k 0 := by omega
    have hi0 : i = 0 := by have := depth_le (f := f) (x0 := x0) (k := k) 0; omega
    subst hi0
    exact (depth_pos_iff 0).mp h0
  | succ s ih =>
    intro i hi
    have hpos : 0 < depth f x0 k (s + 1) := by omega
    have hin := (depth_pos_iff (s + 1)).mp hpos
    have hd : depth f x0 k (s + 1) = depth f x0 k s + 1 := depth_succ_of hin
    rcases i with _ | i
    · simpa using hin
    · have := ih i (by omega)
      rwa [show s + 1 - (i + 1) = s - i by omega]

theorem depth_entry (s : ℕ) (h : depth f x0 k s ≤ s) :
    ¬ InShell k (f^[s - depth f x0 k s] x0) := by
  induction s with
  | zero =>
    have h0 : depth f x0 k 0 = 0 := by omega
    rw [h0, Nat.sub_zero]
    intro hin
    have := (depth_pos_iff 0).mpr hin
    omega
  | succ s ih =>
    by_cases hin : InShell k (f^[s + 1] x0)
    · have hd : depth f x0 k (s + 1) = depth f x0 k s + 1 := depth_succ_of hin
      rw [hd] at h ⊢
      rw [show s + 1 - (depth f x0 k s + 1) = s - depth f x0 k s by omega]
      exact ih (by omega)
    · rw [depth_succ_of_not hin, Nat.sub_zero]
      exact hin

theorem depth_of_run {t m : ℕ} (he : IsEntry f x0 k t)
    (hrun : ∀ j < m, InShell k (f^[t + j] x0)) : ∀ j < m, depth f x0 k (t + j) = j + 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    rcases t with _ | t
    · show depth f x0 k 0 = 1
      rw [depth_zero]
      split_ifs with h'
      · rfl
      · exact absurd he.1 h'
    · have hprev : ¬ InShell k (f^[t] x0) := by
        rcases he.2 with h | h
        · omega
        · rwa [Nat.add_sub_cancel] at h
      have h0 : depth f x0 k t = 0 := by
        by_contra hne
        exact hprev ((depth_pos_iff t).mp (by omega))
      show depth f x0 k (t + 1) = 1
      rw [depth_succ_of he.1, h0]
  | succ j ih =>
    intro hj
    have hin := hrun (j + 1) hj
    rw [show t + (j + 1) = t + j + 1 by omega] at hin ⊢
    rw [depth_succ_of hin, ih (by omega)]

theorem runGe_iff (t m : ℕ) :
    RunGe f k (f^[t] x0) m ↔ ∀ j < m, InShell k (f^[t + j] x0) := by
  constructor
  · intro h j hj
    have := h j hj
    rwa [← Function.iterate_add_apply, add_comm] at this
  · intro h j hj
    have := h j hj
    rwa [← Function.iterate_add_apply, add_comm]

theorem card_filter_product (A B : Finset ℕ) (Q : ℕ → ℕ → Prop) [∀ a b, Decidable (Q a b)] :
    ((A ×ˢ B).filter (fun p => Q p.1 p.2)).card = ∑ a ∈ A, (B.filter (Q a)).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl (fun a _ => ?_)
  rw [card_eq_sum_ones, sum_filter]

/-- **Layer cake.** If every visit has depth at most `N`, `occ = ∑_{m=1}^{N} E_m`. -/
theorem occ_eq_sum_of_depth (N : ℕ)
    (hN : ∀ s < T, InShell k (f^[s] x0) → depth f x0 k s ≤ N) :
    ShellRunStructure.occ (fun t => f^[t] x0) k T = ∑ m ∈ Icc 1 N, (entM f x0 k T m).card := by
  rw [occ_eq]
  simp only [entM]
  rw [← card_filter_product (Icc 1 N) (range T)
    (fun m t => IsEntry f x0 k t ∧ t + m ≤ T ∧ RunGe f k (f^[t] x0) m)]
  apply card_nbij' (fun s => (depth f x0 k s, s + 1 - depth f x0 k s)) (fun p => p.2 + p.1 - 1)
  · intro s hs
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hs
    obtain ⟨hsT, hin⟩ := hs
    have hpos := (depth_pos_iff s).mpr hin
    have hle := depth_le (f := f) (x0 := x0) (k := k) s
    have hrun := depth_run (f := f) (x0 := x0) (k := k) s
    simp only [coe_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq]
    refine ⟨⟨⟨hpos, hN s hsT hin⟩, by omega⟩, ⟨?_, ?_⟩, by omega, ?_⟩
    · have := hrun (depth f x0 k s - 1) (by omega)
      rwa [show s - (depth f x0 k s - 1) = s + 1 - depth f x0 k s by omega] at this
    · by_cases h0 : s + 1 - depth f x0 k s = 0
      · left; exact h0
      · right
        have := depth_entry (f := f) (x0 := x0) (k := k) s (by omega)
        rwa [show s + 1 - depth f x0 k s - 1 = s - depth f x0 k s by omega]
    · rw [runGe_iff]
      intro j hj
      have := hrun (depth f x0 k s - 1 - j) (by omega)
      rwa [show s - (depth f x0 k s - 1 - j) = s + 1 - depth f x0 k s + j by omega] at this
  · intro p hp
    simp only [coe_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hm1, _⟩, _⟩, _, hTm, hrun⟩ := hp
    rw [runGe_iff] at hrun
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, ?_⟩
    have := hrun (p.1 - 1) (by omega)
    rwa [show p.2 + (p.1 - 1) = p.2 + p.1 - 1 by omega] at this
  · intro s hs
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hs
    have hpos := (depth_pos_iff s).mpr hs.2
    have hle := depth_le (f := f) (x0 := x0) (k := k) s
    show s + 1 - depth f x0 k s + depth f x0 k s - 1 = s
    omega
  · intro p hp
    simp only [coe_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hm1, _⟩, _⟩, he, _, hrun⟩ := hp
    rw [runGe_iff] at hrun
    have hd := depth_of_run he hrun (p.1 - 1) (by omega)
    rw [show p.2 + (p.1 - 1) = p.2 + p.1 - 1 by omega] at hd
    ext
    · show depth f x0 k (p.2 + p.1 - 1) = p.1
      omega
    · show p.2 + p.1 - 1 + 1 - depth f x0 k (p.2 + p.1 - 1) = p.2
      omega

/-- **Exact decomposition.** `occ = ∑_{m=1}^{T} E_m`. -/
theorem occ_eq_sum :
    ShellRunStructure.occ (fun t => f^[t] x0) k T = ∑ m ∈ Icc 1 T, (entM f x0 k T m).card :=
  occ_eq_sum_of_depth (T := T) T (fun s hs _ => by have := depth_le (f := f) (x0 := x0) (k := k) s; omega)

/-- With a run cap `R` (no visited point starts a run of `R + 1` visits), the sum stops at `R`. -/
theorem occ_eq_sum_of_cap (R : ℕ) (hR : ∀ t < T, ¬ RunGe f k (f^[t] x0) (R + 1)) :
    ShellRunStructure.occ (fun t => f^[t] x0) k T = ∑ m ∈ Icc 1 R, (entM f x0 k T m).card := by
  apply occ_eq_sum_of_depth
  intro s hs hin
  by_contra hlt
  rw [not_le] at hlt
  have hle := depth_le (f := f) (x0 := x0) (k := k) s
  have hrun := depth_run (f := f) (x0 := x0) (k := k) s
  apply hR (s + 1 - depth f x0 k s) (by omega)
  rw [runGe_iff]
  intro j hj
  have := hrun (depth f x0 k s - 1 - j) (by omega)
  rwa [show s - (depth f x0 k s - 1 - j) = s + 1 - depth f x0 k s + j by omega] at this

theorem entM_card_le_entries (m : ℕ) : (entM f x0 k T m).card ≤ (entries f x0 k T).card := by
  apply card_le_card
  intro t ht
  simp only [entM, entries, mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.1⟩

/-- Distinct entry times carry distinct starts. -/
theorem entM_card_le_starts (hodd : ∀ t < T, f^[t] x0 % 2 = 1)
    (hinj : ∀ s < T, ∀ t < T, f^[s] x0 = f^[t] x0 → s = t) (m : ℕ)
    (hm : 1 ≤ m) : (entM f x0 k T m).card ≤ (starts f k m).card := by
  apply card_le_card_of_injOn (fun t => f^[t] x0)
  · intro t ht
    simp only [entM, coe_filter, mem_range, Set.mem_ofPred_eq] at ht
    simp only [starts, coe_filter, mem_Ico, Set.mem_ofPred_eq]
    have h0 := ht.2.2.2 0 hm
    simp only [Function.iterate_zero, id_eq] at h0
    exact ⟨h0, hodd t ht.1, ht.2.2.2⟩
  · intro s hs t ht hst
    simp only [entM, coe_filter, mem_range, Set.mem_ofPred_eq] at hs ht
    exact hinj s hs.1 t ht.1 hst

/-- **Weighted tail bound.** -/
theorem occ_le_sum_min (E R : ℕ) (hodd : ∀ t < T, f^[t] x0 % 2 = 1)
    (hinj : ∀ s < T, ∀ t < T, f^[s] x0 = f^[t] x0 → s = t)
    (hE : (entries f x0 k T).card ≤ E) (hR : ∀ t < T, ¬ RunGe f k (f^[t] x0) (R + 1))
    (hcount : ∀ m ∈ Icc 1 R,
      ((starts f k m).card : ℚ) ≤ m * (1 + 2 ^ k / 3 ^ (m - 1))) :
    (ShellRunStructure.occ (fun t => f^[t] x0) k T : ℚ) ≤
      ∑ m ∈ Icc 1 R, min (E : ℚ) (m * (1 + 2 ^ k / 3 ^ (m - 1))) := by
  rw [occ_eq_sum_of_cap R hR]
  push_cast
  apply sum_le_sum
  intro m hm
  apply le_min
  · exact_mod_cast (entM_card_le_entries (f := f) (x0 := x0) (k := k) (T := T) m).trans hE
  · have h1 : ((entM f x0 k T m).card : ℚ) ≤ (starts f k m).card := by
      exact_mod_cast entM_card_le_starts hodd hinj m (mem_Icc.mp hm).1
    exact h1.trans (hcount m hm)

end Orbit

#print axioms occ_eq_sum_of_depth
#print axioms occ_eq_sum
#print axioms occ_eq_sum_of_cap
#print axioms entM_card_le_entries
#print axioms entM_card_le_starts
#print axioms occ_le_sum_min

end ShellOccupancyDecomposition
