import Collatz.Community.Ledger.CatalanSurvival

/-!
# First entries along an injective chain (Two branches D, n-e98a7ae973)

@mali's note n-e98a7ae973 (part m-140e46d867e7 of the two-branch programme n-a3364890cb) partitions
the starts that reach a point of an injective orbit `x_0, x_1, ...` by their first chain entry.

* Lemma 1, for **any** map `f` (the note: "the lemma uses nothing about `3x+1`"):
  - `off_ne` (a): an off-chain predecessor `p` of `x_(i+1)` (`f p = x_(i+1)`, `p ≠ x_i`) is
    not a chain point;
  - `not_reach_off` (b): no chain point reaches `p`;
  - `off_disjoint` (c): distinct off-chain predecessors have disjoint predecessor sets, and
    `not_reach_zero_and_off`: these are disjoint from those of `x_0`;
  - `reach_succ_iff`, `not_reach_and_entry` (d): `P(x_(k+1)) = P(x_k) ⊔ E_(k+1)`, where
    `E_(k+1)` is `{x_(k+1)}` together with the predecessor sets of the off-chain predecessors.
* `card_reach`, identity (1) of the note: for any finite set `S` of starts,
  `#(S ∩ P(x_k)) = #(S ∩ P(x_0)) + ∑_(i<k) #(S ∩ E_(i+1))`.
* `card_reach_add_basin_le`: for the odd map, an injective orbit gives
  `#(S ∩ P(x_k)) + #(S ∩ P(1)) ≤ #S` (the budget `d(W) ≤ 1 - d(B_1)` at finite scale).
* `modEq_three_pow_of_gaps`, Lemma 2 of the note: two odd-map orbits with the same `D` gaps end
  congruent mod `3^D`, so `x_i mod 3^D` only depends on the last `D` gaps before `x_i`.
-/

namespace TwoBranchFirstEntry

open Finset

section Generic

variable {α : Type*}

/-- `n` reaches `y` under `f`. -/
def Reach (f : α → α) (n y : α) : Prop := ∃ t, f^[t] n = y

/-- `n` enters the chain first at `x (i + 1)`: it is `x (i + 1)` or reaches an off-chain
predecessor of `x (i + 1)`. -/
def Entry (f : α → α) (x : ℕ → α) (i : ℕ) (n : α) : Prop :=
  n = x (i + 1) ∨ ∃ p, f p = x (i + 1) ∧ p ≠ x i ∧ Reach f n p

variable {f : α → α} {x : ℕ → α}

theorem iter_chain (hx : ∀ i, f (x i) = x (i + 1)) (j : ℕ) : ∀ t, f^[t] (x j) = x (j + t)
  | 0 => rfl
  | t + 1 => by
      rw [Function.iterate_succ_apply', iter_chain hx j t, hx]
      rfl

theorem iter_off (hx : ∀ i, f (x i) = x (i + 1)) {i : ℕ} {p : α} (hp : f p = x (i + 1))
    (u : ℕ) : f^[u + 1] p = x (i + 1 + u) := by
  rw [Function.iterate_succ_apply, hp, iter_chain hx]

/-- (a) An off-chain predecessor is not a chain point. -/
theorem off_ne (hx : ∀ i, f (x i) = x (i + 1)) (hinj : Function.Injective x) {i : ℕ} {p : α}
    (hp : f p = x (i + 1)) (hpi : p ≠ x i) (k : ℕ) : p ≠ x k := by
  rintro rfl
  rw [hx] at hp
  have hk := hinj hp
  apply hpi
  congr 1
  omega

/-- (b) No chain point reaches an off-chain predecessor. -/
theorem not_reach_off (hx : ∀ i, f (x i) = x (i + 1)) (hinj : Function.Injective x) {i : ℕ}
    {p : α} (hp : f p = x (i + 1)) (hpi : p ≠ x i) (j : ℕ) : ¬ Reach f (x j) p := by
  rintro ⟨t, ht⟩
  rw [iter_chain hx] at ht
  exact off_ne hx hinj hp hpi (j + t) ht.symm

/-- (c) Distinct off-chain predecessors (at any chain indices) have disjoint predecessor sets. -/
theorem off_disjoint (hx : ∀ i, f (x i) = x (i + 1)) (hinj : Function.Injective x)
    {i j : ℕ} {p q : α} (hp : f p = x (i + 1)) (hpi : p ≠ x i) (hq : f q = x (j + 1))
    (hqj : q ≠ x j) (hne : p ≠ q) (n : α) : ¬ (Reach f n p ∧ Reach f n q) := by
  rintro ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩
  rcases lt_trichotomy t t' with h | h | h
  · obtain ⟨u, rfl⟩ : ∃ u, t' = t + (u + 1) := ⟨t' - t - 1, by omega⟩
    rw [add_comm, Function.iterate_add_apply, ht, iter_off hx hp] at ht'
    exact off_ne hx hinj hq hqj _ ht'.symm
  · subst h
    exact hne (ht.symm.trans ht')
  · obtain ⟨u, rfl⟩ : ∃ u, t = t' + (u + 1) := ⟨t - t' - 1, by omega⟩
    rw [add_comm, Function.iterate_add_apply, ht', iter_off hx hq] at ht
    exact off_ne hx hinj hp hpi _ ht.symm

/-- (c) The predecessor sets of off-chain predecessors avoid those of `x_0`. -/
theorem not_reach_zero_and_off (hx : ∀ i, f (x i) = x (i + 1)) (hinj : Function.Injective x)
    {i : ℕ} {p : α} (hp : f p = x (i + 1)) (hpi : p ≠ x i) (n : α) :
    ¬ (Reach f n (x 0) ∧ Reach f n p) := by
  rintro ⟨⟨t0, h0⟩, ⟨t, ht⟩⟩
  rcases Nat.lt_or_ge t t0 with h | h
  · obtain ⟨u, rfl⟩ : ∃ u, t0 = t + (u + 1) := ⟨t0 - t - 1, by omega⟩
    rw [add_comm, Function.iterate_add_apply, ht, iter_off hx hp] at h0
    have := hinj h0
    omega
  · obtain ⟨u, rfl⟩ : ∃ u, t = t0 + u := ⟨t - t0, by omega⟩
    rw [add_comm, Function.iterate_add_apply, h0, iter_chain hx] at ht
    exact off_ne hx hinj hp hpi _ ht.symm

/-- (d) One step of the partition: `P(x_(k+1)) = P(x_k) ∪ E_(k+1)`. -/
theorem reach_succ_iff (hx : ∀ i, f (x i) = x (i + 1)) (n : α) (k : ℕ) :
    Reach f n (x (k + 1)) ↔ Reach f n (x k) ∨ Entry f x k n := by
  constructor
  · rintro ⟨t, ht⟩
    rcases t with _ | s
    · exact Or.inr (Or.inl ht)
    · rw [Function.iterate_succ_apply'] at ht
      by_cases hq : f^[s] n = x k
      · exact Or.inl ⟨s, hq⟩
      · exact Or.inr (Or.inr ⟨f^[s] n, ht, hq, s, rfl⟩)
  · rintro (⟨t, ht⟩ | rfl | ⟨p, hp, _, t, ht⟩)
    · exact ⟨t + 1, by rw [Function.iterate_succ_apply', ht, hx]⟩
    · exact ⟨0, rfl⟩
    · exact ⟨t + 1, by rw [Function.iterate_succ_apply', ht, hp]⟩

/-- (d) The union is disjoint: a first entry at `x_(k+1)` does not reach `x_k`. -/
theorem not_reach_and_entry (hx : ∀ i, f (x i) = x (i + 1)) (hinj : Function.Injective x)
    (n : α) (k : ℕ) : ¬ (Reach f n (x k) ∧ Entry f x k n) := by
  rintro ⟨⟨t', ht'⟩, rfl | ⟨p, hp, hpk, t, ht⟩⟩
  · rw [iter_chain hx] at ht'
    have := hinj ht'
    omega
  · rcases lt_trichotomy t t' with h | h | h
    · obtain ⟨u, rfl⟩ : ∃ u, t' = t + (u + 1) := ⟨t' - t - 1, by omega⟩
      rw [add_comm, Function.iterate_add_apply, ht, iter_off hx hp] at ht'
      have := hinj ht'
      omega
    · subst h
      exact hpk (ht.symm.trans ht')
    · obtain ⟨u, rfl⟩ : ∃ u, t = t' + (u + 1) := ⟨t - t' - 1, by omega⟩
      rw [add_comm, Function.iterate_add_apply, ht', iter_chain hx] at ht
      exact off_ne hx hinj hp hpk _ ht.symm

open Classical in
/-- **Identity (1) of n-e98a7ae973.** For any finite set `S` of starts,
`#(S ∩ P(x_k)) = #(S ∩ P(x_0)) + ∑_(i<k) #(S ∩ E_(i+1))`. -/
theorem card_reach (hx : ∀ i, f (x i) = x (i + 1)) (hinj : Function.Injective x)
    (S : Finset α) : ∀ k, (S.filter (fun n => Reach f n (x k))).card =
      (S.filter (fun n => Reach f n (x 0))).card +
        ∑ i ∈ range k, (S.filter (fun n => Entry f x i n)).card
  | 0 => by simp
  | k + 1 => by
      rw [sum_range_succ, ← add_assoc, ← card_reach hx hinj S k,
        ← card_union_of_disjoint (disjoint_filter.mpr fun n _ h1 h2 =>
          not_reach_and_entry hx hinj n k ⟨h1, h2⟩), ← filter_or]
      congr 1
      apply filter_congr
      intro n _
      exact reach_succ_iff hx n k

end Generic

/-! ## The odd map -/

open CatalanFirstPassage CatalanRTest CatalanSurvival

open Classical in
/-- **Finite-scale budget.** For an injective odd-map orbit, `P(x_k)` and the basin of `1`
are disjoint, so `#(S ∩ P(x_k)) + #(S ∩ P(1)) ≤ #S`. -/
theorem card_reach_add_basin_le {x0 : ℕ} (hinj : Function.Injective (fun i => Sacc^[i] x0))
    (S : Finset ℕ) (k : ℕ) :
    (S.filter (fun n => Reach Sacc n (Sacc^[k] x0))).card +
      (S.filter (fun n => Reach Sacc n 1)).card ≤ S.card := by
  rw [← card_union_of_disjoint, ← filter_or]
  · exact card_filter_le _ _
  · rw [disjoint_filter]
    rintro n _ ⟨tk, hk⟩ ⟨t1, h1⟩
    -- the orbit point `x_(k+u)` equals `1` for some `u`, then `x_(k+u+1) = 1` too
    obtain ⟨u, hu⟩ : ∃ u, Sacc^[k + u] x0 = 1 := by
      rcases Nat.lt_or_ge tk t1 with h | h
      · obtain ⟨u, rfl⟩ : ∃ u, t1 = tk + u := ⟨t1 - tk, by omega⟩
        refine ⟨u, ?_⟩
        have e1 : Sacc^[tk + u] n = Sacc^[u] (Sacc^[tk] n) := by
          rw [add_comm, Function.iterate_add_apply]
        have e2 : Sacc^[k + u] x0 = Sacc^[u] (Sacc^[k] x0) := by
          rw [add_comm, Function.iterate_add_apply]
        rw [e2, ← hk, ← e1, h1]
      · obtain ⟨u, rfl⟩ : ∃ u, tk = t1 + u := ⟨tk - t1, by omega⟩
        have e1 : Sacc^[t1 + u] n = Sacc^[u] (Sacc^[t1] n) := by
          rw [add_comm, Function.iterate_add_apply]
        refine ⟨0, ?_⟩
        rw [add_zero, ← hk, e1, h1, Sacc_iter_one]
    have h2 : Sacc^[k + u + 1] x0 = 1 := by
      rw [Function.iterate_succ_apply', hu, Sacc_one]
    have := @hinj (k + u) (k + u + 1) (by show Sacc^[k + u] x0 = Sacc^[k + u + 1] x0; rw [hu, h2])
    omega

/-- The affine form of `S^D`: `2^(s_D) S^D y = 3^D y + C_D`, with `C_D` built from the gaps. -/
def C (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | D + 1 => 3 * C y D + 2 ^ stime y D

theorem C_zero (y : ℕ) : C y 0 = 0 := rfl

theorem C_succ (y D : ℕ) : C y (D + 1) = 3 * C y D + 2 ^ stime y D := rfl

theorem affine (y : ℕ) : ∀ D, 2 ^ stime y D * Sacc^[D] y = 3 ^ D * y + C y D
  | 0 => by rw [stime_zero, C_zero]; simp
  | D + 1 => by
      have e : 3 * Sacc^[D] y + 1 = 2 ^ ev (Sacc^[D] y) * Sacc (Sacc^[D] y) :=
        (Nat.mul_div_cancel' (pow_ev_dvd _)).symm
      have ih := affine y D
      rw [stime_succ, C_succ, pow_add, Function.iterate_succ_apply', mul_assoc, ← e]
      calc 2 ^ stime y D * (3 * Sacc^[D] y + 1)
          = 3 * (2 ^ stime y D * Sacc^[D] y) + 2 ^ stime y D := by ring
        _ = _ := by rw [ih]; ring

theorem stime_congr {y y' : ℕ} {D : ℕ} (h : ∀ j < D, ev (Sacc^[j] y) = ev (Sacc^[j] y')) :
    ∀ j ≤ D, stime y j = stime y' j
  | 0, _ => by rw [stime_zero, stime_zero]
  | j + 1, hj => by
      rw [stime_succ, stime_succ, stime_congr h j (by omega), h j (by omega)]

theorem C_congr {y y' : ℕ} {D : ℕ} (h : ∀ j < D, ev (Sacc^[j] y) = ev (Sacc^[j] y')) :
    ∀ j ≤ D, C y j = C y' j
  | 0, _ => rfl
  | j + 1, hj => by
      rw [C_succ, C_succ, C_congr h j (by omega), stime_congr h j (by omega)]

/-- **Lemma 2 of n-e98a7ae973 (gap window).** Two odd-map orbits with the same first `D` gaps
end congruent mod `3^D`: the residue of an orbit point mod `3^D` is a function of the `D` gaps
before it. -/
theorem modEq_three_pow_of_gaps {y y' D : ℕ}
    (h : ∀ j < D, ev (Sacc^[j] y) = ev (Sacc^[j] y')) :
    Sacc^[D] y ≡ Sacc^[D] y' [MOD 3 ^ D] := by
  have a := affine y D
  have a' := affine y' D
  rw [stime_congr h D le_rfl] at a
  rw [C_congr h D le_rfl] at a
  have h1 : 2 ^ stime y' D * Sacc^[D] y ≡ 2 ^ stime y' D * Sacc^[D] y' [MOD 3 ^ D] := by
    rw [a, a']
    exact Nat.ModEq.add_right _ ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm)
  have hcop : Nat.Coprime (3 ^ D) (2 ^ stime y' D) :=
    Nat.Coprime.pow _ _ (by norm_num)
  exact Nat.ModEq.cancel_left_of_coprime hcop h1

end TwoBranchFirstEntry

#print axioms TwoBranchFirstEntry.off_disjoint
#print axioms TwoBranchFirstEntry.not_reach_zero_and_off
#print axioms TwoBranchFirstEntry.not_reach_off
#print axioms TwoBranchFirstEntry.card_reach
#print axioms TwoBranchFirstEntry.card_reach_add_basin_le
#print axioms TwoBranchFirstEntry.modEq_three_pow_of_gaps
