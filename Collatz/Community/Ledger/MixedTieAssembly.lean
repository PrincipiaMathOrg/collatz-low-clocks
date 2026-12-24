import Mathlib
import Collatz.Community.Ledger.MixedTieEPosFirstGroup

/-!
# The bound 92 on the actual mixed-tie chain, assembled (m-8dc6e033f34e)

`high_interval_le_92`: for the minimum-price row `r`, the actual unit chain `X`
(`hXu : ∀ k, At a b n (i₀+k) (X k) 0`), `Summable w`, the letter table on the chain (`Letters`,
proved for capped tails by `MixedTieBackwardChain.backward_chain`), the mixed-tie cap and the
two state exclusions `h11`, `h7` of `MixedTieEPosFirstGroup`, every high interval `[s₀, e₀)` (all
heights of the visitor launched at `X 0` are `≥ 6` there) has `∑ (d_k − 1)/F_k ≤ 92`.

All hypotheses `hc`, `hb`, `hmass`, `hexc`, `hpre`, `hpost`, `hE0` of
`MixedTieVisitorBridge.high_interval_le_92_unit_chain` are discharged here:
* `block_closes`: on an honest trace, the block opened by an adverse letter 7, 9, 11 always
  closes (the checker's tree terminates within fuel on every live branch, `menu_isSome`);
* the partition: each group is a positive word (a menu word from an adverse letter, or a
  singleton 2, 3, 5, 6, 8, 10) followed by its run of zero letters 0, 1, 4; `word_group` gives the
  certificate bounds (4) for it, including singletons;
* the first group starts at a boundary of the dynamic partition `Bdry` (`anchor`), where
  `E_pos_first_group` gives `E > 0`; the pieces before the first and after the last complete
  group lie inside one group, so their excess is `≤ 7`.
-/

namespace CollatzConjecture.MixedTieAssembly

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge CollatzConjecture.MixedTieVisitorTest
  CollatzConjecture.MixedTieMenuActual MixedTieNegativeSoundness MixedTieMenuSoundness

/-! ## Every adverse block closes -/

section Closure
open MixedTieMenuCertificate

variable {j : ℕ} {ks : ℕ → ℕ} {P : ℕ → ℕ → ℕ × ℤ} {F A : ℕ → ℝ}

theorem tree_close (tr : Trace j ks P F A) :
    ∀ (f t : ℕ) (s : State) (res : List (List ℕ × State)), Inv j ks P F (j+t) s →
      tree f (word ks j t) s (BD ks j t).1 (BD ks j t).2 = some res →
      ∃ m, t ≤ m ∧ 0 < (BD ks j m).1 ∧ ∀ u, t ≤ u → u < m → (BD ks j u).1 ≤ 0 := by
  intro f
  induction f with
  | zero =>
    intro t s res _ h
    by_cases hp : 0 < (BD ks j t).1
    · exact ⟨t, le_rfl, hp, fun u h1 h2 => by omega⟩
    · rw [tree, if_neg hp] at h; exact absurd h (by simp)
  | succ f ih =>
    intro t s res hs h
    by_cases hp : 0 < (BD ks j t).1
    · exact ⟨t, le_rfl, hp, fun u h1 h2 => by omega⟩
    rw [tree, if_neg hp] at h
    obtain ⟨v, hv, hsv⟩ := extend_sound tr (k := j+t) (by omega) hs
    have key := foldr_collect _
      (fun k _ => ∀ v, extend s k = some v → ∃ tt,
        tree f (word ks j t ++ [k]) v (3 * (BD ks j t).1 + 2 ^ (BD ks j t).2 * bOf (L k))
          ((BD ks j t).2 + (L k).d) = some tt)
      (by
        intro k acc res' hh
        try dsimp only at hh
        rcases acc with _ | r
        · simp at hh
        · refine ⟨r, rfl, ?_⟩
          rcases hv' : extend s k with _ | v' <;> rw [hv'] at hh <;> try dsimp only at hh
          · cases hh; exact fun x hx => hx
          · split at hh
            · cases hh
            · cases hh; intro x hx; simp [hx])
      (by
        intro k r res' hh v' hv'
        try dsimp only at hh
        rw [hv'] at hh
        try dsimp only at hh
        split at hh
        · cases hh
        · rename_i tt htt
          exact ⟨tt, htt⟩)
      (fun k r1 r2 _ hq => hq)
      (List.range 12) res h (ks (j+t)) (List.mem_range.2 (tr.hlt12 _)) v hv
    obtain ⟨tt, htt⟩ := key
    rw [← word_succ] at htt
    obtain ⟨m, hm1, hm2, hm3⟩ := ih (t+1) v tt hsv htt
    refine ⟨m, by omega, hm2, fun u h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1
    · subst h1; omega
    · exact hm3 u h1 h2

/-- **Every adverse block closes**: on an honest trace, from an adverse letter the partial sums
`B_t` become positive (the checker's tree has no infinite live branch). -/
theorem block_closes (tr : Trace j ks P F A) (hadv : ks j ∈ [7, 9, 11]) :
    ∃ m, 1 ≤ m ∧ 0 < (BD ks j m).1 ∧ ∀ u, 1 ≤ u → u < m → (BD ks j u).1 ≤ 0 := by
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp menu_isSome
  have h6 : 6 ≤ ks j := by simp at hadv; omega
  have hs0 : Inv j ks P F j ⟨(L (ks j)).x, 1, [(0, 1)], 7⟩ :=
    ⟨rfl, fun h => absurd h (lt_irrefl _), fun _ => rfl, by simp,
      fun p hp => ⟨j, le_rfl, le_rfl, by simp at hp; rw [hp, tr.hlaunch]⟩,
      by have := tr.hcap j le_rfl h6; push_cast; exact this⟩
  obtain ⟨s1, he1, hs1⟩ := extend_sound tr le_rfl hs0
  have key := foldr_collect _
    (fun k res => ∀ s, extend ⟨(L k).x, 1, [(0, 1)], 7⟩ k = some s → ∃ tt,
      tree 9 [k] s (bOf (L k)) (L k).d = some tt ∧ ∀ x ∈ tt, x ∈ res)
    (by
      intro k acc res' hh
      try dsimp only at hh
      rcases acc with _ | r
      · simp at hh
      · refine ⟨r, rfl, ?_⟩
        rcases hv' : extend ⟨(L k).x, 1, [(0, 1)], 7⟩ k with _ | v'
        · rw [hv'] at hh; simp at hh
        · rw [hv'] at hh
          try dsimp only at hh
          rcases ht : tree 9 [k] v' (bOf (L k)) (L k).d with _ | tt
          · rw [ht] at hh; simp at hh
          · rw [ht] at hh
            simp only [Option.map_some, Option.some.injEq] at hh
            subst hh; intro x hx; simp [hx])
    (by
      intro k r res' hh v' hv'
      try dsimp only at hh
      rw [hv'] at hh
      try dsimp only at hh
      rcases ht : tree 9 [k] v' (bOf (L k)) (L k).d with _ | tt
      · rw [ht] at hh; simp at hh
      · rw [ht] at hh
        simp only [Option.map_some, Option.some.injEq] at hh
        subst hh
        exact ⟨tt, rfl, fun x hx => by simp [hx]⟩)
    (by
      intro k r1 r2 hsub hq v' hv'
      obtain ⟨tt, h1', h2'⟩ := hq v' hv'
      exact ⟨tt, h1', fun x hx => hsub x (h2' x hx)⟩)
    [7, 9, 11] M hM (ks j) hadv s1 he1
  obtain ⟨tt, htt, -⟩ := key
  have hw1 : word ks j 1 = [ks j] := by simp [word]
  have hb1 : BD ks j 1 = (bOf (L (ks j)), (L (ks j)).d) := by simp [BD]
  have htt' : tree 9 (word ks j 1) s1 (BD ks j 1).1 (BD ks j 1).2 = some tt := by
    rw [hw1, hb1]; exact htt
  exact tree_close tr 9 1 s1 tt hs1 htt'

end Closure

local notation "Lt" => MixedTieMenuCertificate.L

/-! ## Letter classes -/

theorem letter_class : ∀ k < 12, k ∈ [0, 1, 4] ∨ k ∈ [2, 3, 5, 6, 8, 10] ∨ k ∈ [7, 9, 11] := by
  decide

theorem single_paid : ∀ k ∈ [2, 3, 5, 6, 8, 10], [k] ∈ MixedTieGroupCertificate.paid := by
  decide +kernel

theorem single_pos : ∀ k ∈ [2, 3, 5, 6, 8, 10], 0 < MixedTieMenuCertificate.bOf (Lt k) := by
  decide +kernel

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-! ## Certificate bounds for a group: a paid word and its zero run (singletons included) -/

/-- **Group bounds (4)** for any group whose letters are a paid word (a menu word or one of the
singletons 2, 3, 5, 6, 8, 10) followed by `t` zero letters. -/
theorem word_group (r : Row a b n d) {i₀ : ℕ} {X : Seq} {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    {j m t : ℕ} (hwd : word ks j m ∈ MixedTieGroupCertificate.paid)
    (hzero : ∀ u < t, ks (j+m+u) ∈ [0, 1, 4]) :
    (4/9 : ℝ) ≤ (MixedTieGroupCertificate.cOf (word ks j m) : ℝ) ∧
    ∑ k ∈ Ico j (j + m + t), vb d i₀ (fun k => (X k : ℤ)) k * vw n i₀ k =
      (MixedTieGroupCertificate.cOf (word ks j m) : ℝ) * vw n i₀ j ∧
    ∑ k ∈ Ico j (j + m + t), vw n i₀ k ≤
      32 * (MixedTieGroupCertificate.cOf (word ks j m) : ℝ) * vw n i₀ j ∧
    ∑ k ∈ Ico j (j + m + t), vx d i₀ k * vw n i₀ k ≤
      13 * (MixedTieGroupCertificate.cOf (word ks j m) : ℝ) * vw n i₀ j ∧
    ∀ p q, j ≤ p → q ≤ j + m + t → ∑ k ∈ Ico p q, vx d i₀ k ≤ 7 := by
  have hlen := word_length ks j m
  have key := MixedTieGroupCertificate.group_certificate r i₀ (fun k => (X k : ℤ)) hwd
    (g := j) (t := t)
    (fun i hi => by
      rw [hlen] at hi
      rw [MixedTieGroupCertificate.dl, word_getD hi, ← (letter_tables _ (hL.lt12 _)).1, hL.dd])
    (fun i hi => by
      rw [hlen] at hi
      rw [vb_letter hL, word_getD hi, (letter_tables _ (hL.lt12 _)).2])
    (fun ht => by
      rw [hlen, ← hL.dd]
      exact (zero_letter_d_b _ (by simpa using hzero 0 ht)).1)
    (fun u hu hut => by
      rw [hlen]
      have h1 := hzero u hut
      have h0 := hzero (u-1) (by omega)
      have hk := zero_letters _ h0 _ h1
        (by rw [hL.y, hL.x, show j + m + (u-1) + 1 = j + m + u by omega])
      rw [← hL.dd, hk]; decide)
    (fun u hu => by
      rw [hlen, vb_letter hL, (zero_letter_d_b _ (by simpa using hzero u hu)).2]
      simp)
  rw [hlen] at key
  exact key

/-! ## Block length: the first positive partial sum -/

/-- `m` closes the block at `j`: `B_m > 0` is the first positive partial sum. -/
def Closes (ks : ℕ → ℕ) (j m : ℕ) : Prop :=
  1 ≤ m ∧ 0 < (BD ks j m).1 ∧ ∀ u, 1 ≤ u → u < m → (BD ks j u).1 ≤ 0

open Classical in
/-- The length of the block opened at `j` (`1` if none closes; never used then). -/
noncomputable def blen (ks : ℕ → ℕ) (j : ℕ) : ℕ :=
  if h : ∃ m, Closes ks j m then Classical.choose h else 1

theorem blen_spec {ks : ℕ → ℕ} {j : ℕ} (h : ∃ m, Closes ks j m) : Closes ks j (blen ks j) := by
  unfold blen; rw [dif_pos h]; exact Classical.choose_spec h

theorem one_le_blen (ks : ℕ → ℕ) (j : ℕ) : 1 ≤ blen ks j := by
  unfold blen
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

/-- At a non-zero letter the block is a paid word: a menu word from an adverse letter
(`block_closes`, `actual_block_mem_menu`), or the singleton of a positive letter. -/
theorem nonzero_paid (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7) {j : ℕ} (hnz : ks j ∉ [0, 1, 4]) :
    word ks j (blen ks j) ∈ MixedTieGroupCertificate.paid := by
  rcases letter_class (ks j) (hL.lt12 j) with hz | hp | ha
  · exact absurd hz hnz
  · have hb1 : (BD ks j 1).1 = MixedTieMenuCertificate.bOf (Lt (ks j)) := by simp [BD]
    have hc1 : Closes ks j 1 :=
      ⟨le_rfl, by rw [hb1]; exact single_pos _ hp, fun u h1 h2 => by omega⟩
    have hsp := blen_spec ⟨1, hc1⟩
    have he : blen ks j = 1 := by
      by_contra hne
      have := hsp.2.2 1 le_rfl (lt_of_le_of_ne hsp.1 (Ne.symm hne))
      have := hc1.2.1
      omega
    rw [he, show word ks j 1 = [ks j] by simp [word]]
    exact single_paid _ hp
  · obtain ⟨m, hm⟩ := block_closes (actual_trace r hs hXu hL hcap j) ha
    have hsp := blen_spec ⟨m, hm⟩
    exact menu_sub_paid _ (actual_block_mem_menu r hs hXu hL hcap ha hsp.1 hsp.2.1 hsp.2.2)

/-! ## Zero runs -/

theorem zr_ex (ks : ℕ → ℕ) (e₀ p : ℕ) : ∃ u, e₀ ≤ p + u ∨ ks (p+u) ∉ [0, 1, 4] :=
  ⟨e₀, Or.inl (by omega)⟩

/-- The run of zero letters from `p`, cut at `e₀`. -/
def zr (ks : ℕ → ℕ) (e₀ p : ℕ) : ℕ := Nat.find (zr_ex ks e₀ p)

theorem zr_zero (ks : ℕ → ℕ) (e₀ p : ℕ) : ∀ u < zr ks e₀ p, ks (p+u) ∈ [0, 1, 4] := by
  intro u hu
  have := Nat.find_min (zr_ex ks e₀ p) hu
  simp only [not_or, not_not] at this
  exact this.2

theorem zr_stop (ks : ℕ → ℕ) (e₀ p : ℕ) :
    e₀ ≤ p + zr ks e₀ p ∨ ks (p + zr ks e₀ p) ∉ [0, 1, 4] :=
  Nat.find_spec (zr_ex ks e₀ p)

theorem zero_vx {i₀ : ℕ} {X : Seq} {ks : ℕ → ℕ} (hL : Letters X d i₀ ks) {k : ℕ}
    (hk : ks k ∈ [0, 1, 4]) : vx d i₀ k ≤ 1 := by
  have h := (zero_letter_d_b _ hk).1
  rw [hL.dd] at h
  have h' : (d (i₀+k) : ℝ) ≤ 2 := by exact_mod_cast h
  unfold vx
  linarith

theorem zero_vx0 {i₀ : ℕ} {X : Seq} {ks : ℕ → ℕ} (hL : Letters X d i₀ ks) {k : ℕ}
    (h0 : ks k ∈ [0, 1, 4]) (h1 : ks (k+1) ∈ [0, 1, 4]) : vx d i₀ (k+1) = 0 := by
  have hk := zero_letters _ h0 _ h1 (by rw [hL.y, hL.x])
  have hd := hL.dd (k+1)
  rw [hk] at hd
  have h1d : (Lt 1).d = 1 := rfl
  unfold vx
  rw [← hd, h1d]
  simp

/-- A zero run has excess at most one. -/
theorem run_vx {i₀ : ℕ} {X : Seq} {ks : ℕ → ℕ} (hL : Letters X d i₀ ks) {p t : ℕ}
    (hz : ∀ u < t, ks (p+u) ∈ [0, 1, 4]) : ∑ k ∈ Ico p (p+t), vx d i₀ k ≤ 1 := by
  rcases t with _ | t
  · simp
  · rw [Finset.sum_Ico_eq_sum_range, show p + (t+1) - p = t+1 by omega, Finset.sum_range_succ']
    have h0 : ∑ u ∈ range t, vx d i₀ (p + (u+1)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_range] at hu
      rw [show p + (u+1) = (p+u) + 1 by omega]
      exact zero_vx0 hL (hz u (by omega)) (by rw [show p+u+1 = p+(u+1) by omega]; exact hz (u+1) (by omega))
    rw [h0, zero_add]
    exact zero_vx hL (hz 0 (by omega))

/-! ## The first group starts at a boundary of the dynamic partition -/

theorem bdry_zeros {ks : ℕ → ℕ} {P : ℕ → ℕ → ℕ × ℤ} {p : ℕ} (hb : Bdry 0 ks P p) :
    ∀ t, (∀ u < t, ks (p+u) ∈ [0, 1, 4]) → Bdry 0 ks P (p+t) := by
  intro t
  induction t with
  | zero => intro _; simpa using hb
  | succ t ih =>
    intro hz
    rw [← add_assoc]
    refine Bdry.single (ih (fun u hu => hz u (by omega))) (fun h => ?_)
    have h1 := hz t (by omega)
    have h2 := h.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    omega

theorem anchor (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7) :
    ∀ s, ∃ p ≤ s, Bdry 0 ks (pair d i₀ X) p ∧ (p = s ∨ ∃ m, s < p + m ∧
      Bdry 0 ks (pair d i₀ X) (p+m) ∧ word ks p m ∈ MixedTieGroupCertificate.paid) := by
  intro s
  induction s with
  | zero => exact ⟨0, le_rfl, Bdry.start, Or.inl rfl⟩
  | succ s ih =>
    obtain ⟨p, hps, hb, h⟩ := ih
    rcases h with h | ⟨m, hm, hbm, hw⟩
    · rw [← h]
      by_cases hc : ks p ∈ [7, 9, 11] ∧ 0 < (pair d i₀ X 0 p).2
      · obtain ⟨m, hm1, hpos, hneg⟩ := block_closes (actual_trace r hs hXu hL hcap p) hc.1
        have hw := actual_block_mem_menu r hs hXu hL hcap hc.1 hm1 hpos hneg
        have hbm := Bdry.block hb hc.1 hc.2 hw
        rcases Nat.eq_or_lt_of_le hm1 with h1 | h1
        · subst h1
          exact ⟨p+1, le_rfl, hbm, Or.inl rfl⟩
        · exact ⟨p, by omega, hb, Or.inr ⟨m, by omega, hbm, menu_sub_paid _ hw⟩⟩
      · exact ⟨p+1, le_rfl, Bdry.single hb hc, Or.inl rfl⟩
    · rcases Nat.lt_or_ge (s+1) (p+m) with h1 | h1
      · exact ⟨p, by omega, hb, Or.inr ⟨m, h1, hbm, hw⟩⟩
      · have he : p + m = s + 1 := by omega
        exact ⟨s+1, le_rfl, he ▸ hbm, Or.inl rfl⟩

/-! ## The partition -/

/-- From a group start `p`: the block, then its zero run. -/
noncomputable def nx (ks : ℕ → ℕ) (e₀ p : ℕ) : ℕ := p + blen ks p + zr ks e₀ (p + blen ks p)

/-- The group starts, from the first group start `a₀ + zr a₀`. -/
noncomputable def G (ks : ℕ → ℕ) (e₀ a₀ : ℕ) (q : ℕ) : ℕ := (nx ks e₀)^[q] (a₀ + zr ks e₀ a₀)

theorem G_zero (ks : ℕ → ℕ) (e₀ a₀ : ℕ) : G ks e₀ a₀ 0 = a₀ + zr ks e₀ a₀ := rfl

theorem G_succ (ks : ℕ → ℕ) (e₀ a₀ q : ℕ) :
    G ks e₀ a₀ (q+1) = G ks e₀ a₀ q + blen ks (G ks e₀ a₀ q) +
      zr ks e₀ (G ks e₀ a₀ q + blen ks (G ks e₀ a₀ q)) := by
  unfold G
  rw [iterate_succ_apply']
  rfl

theorem G_strictMono (ks : ℕ → ℕ) (e₀ a₀ : ℕ) : StrictMono (G ks e₀ a₀) :=
  strictMono_nat_of_lt_succ fun q => by
    rw [G_succ]
    have := one_le_blen ks (G ks e₀ a₀ q)
    omega

theorem G_start (ks : ℕ → ℕ) (e₀ a₀ q : ℕ) (h : G ks e₀ a₀ q < e₀) :
    ks (G ks e₀ a₀ q) ∉ [0, 1, 4] := by
  rcases q with _ | q
  · rw [G_zero] at h ⊢
    rcases zr_stop ks e₀ a₀ with h1 | h1
    · omega
    · exact h1
  · rw [G_succ] at h ⊢
    rcases zr_stop ks e₀ (G ks e₀ a₀ q + blen ks (G ks e₀ a₀ q)) with h1 | h1
    · omega
    · exact h1

/-! ## The bound 92 (assembled) -/

/-- **Mixed-tie bound 92 on the actual chain, assembled.** For the minimum-price row `r`, the
actual unit chain `X` with `∑ w < ∞`, the letter table `Letters` on it, the mixed-tie cap, and the
two exclusions `h11`, `h7` for the visitor launched at `X 0`: on every interval `[s₀, e₀)` where
that visitor's heights are all `≥ 6`, `∑ (d_k − 1)/F_k ≤ 92`. Every hypothesis `hc`, `hb`,
`hmass`, `hexc`, `hpre`, `hpost`, `hE0` of `high_interval_le_92_unit_chain` is discharged. -/
theorem high_interval_le_92 (r : Row a b n d) {i₀ : ℕ} {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) (hs : Summable (vw n i₀))
    {ks : ℕ → ℕ} (hL : Letters X d i₀ ks) (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7)
    (h11 : ∀ k, pair d i₀ X 0 k = (0, -1) → ks k ≠ 11)
    (h7 : ∀ k, pair d i₀ X 0 k = (1, -1) → ks k ≠ 7)
    {s₀ e₀ : ℕ} (hh : ∀ k, s₀ ≤ k → k < e₀ → 6 ≤ height d i₀ (X 0) 0 k) :
    ∑ k ∈ Ico s₀ e₀, vx d i₀ k / vF n i₀ k ≤ 92 := by
  have hz : At a b n i₀ (X 0) 0 := by simpa using hXu 0
  have hsub : ∀ {p q p' q' : ℕ}, p ≤ p' → q' ≤ q →
      ∑ k ∈ Ico p' q', vx d i₀ k ≤ ∑ k ∈ Ico p q, vx d i₀ k := by
    intro p q p' q' h1 h2
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro k _ _; exact vx_nonneg r k
  -- the first group start `a₀ + zr a₀`: a boundary, with excess `≤ 7` before it
  have hA : ∃ a₀, s₀ ≤ a₀ + zr ks e₀ a₀ ∧ Bdry 0 ks (pair d i₀ X) (a₀ + zr ks e₀ a₀) ∧
      ∀ q', q' ≤ a₀ + zr ks e₀ a₀ → ∑ k ∈ Ico s₀ q', vx d i₀ k ≤ 7 := by
    obtain ⟨p, hps, hb, h⟩ := anchor r hs hXu hL hcap s₀
    rcases h with h | ⟨m, hm, hbm, hw⟩
    · refine ⟨p, by omega, bdry_zeros hb _ (zr_zero ks e₀ p), fun q' hq' => ?_⟩
      rw [← h]
      calc ∑ k ∈ Ico p q', vx d i₀ k ≤ ∑ k ∈ Ico p (p + zr ks e₀ p), vx d i₀ k := hsub le_rfl hq'
        _ ≤ 1 := run_vx hL (zr_zero ks e₀ p)
        _ ≤ 7 := by norm_num
    · refine ⟨p + m, by omega, bdry_zeros hbm _ (zr_zero ks e₀ (p+m)), fun q' hq' => ?_⟩
      exact (word_group (n := n) r hL hw (zr_zero ks e₀ (p+m))).2.2.2.2 s₀ q' hps hq'
  obtain ⟨a₀, hsa, hba, hpre⟩ := hA
  have hF : ∀ k, vx d i₀ k / vF n i₀ k ≤ vx d i₀ k := fun k =>
    div_le_self (vx_nonneg r k) (vF_ge_one r hs k)
  by_cases hcase : e₀ ≤ G ks e₀ a₀ 0
  · calc ∑ k ∈ Ico s₀ e₀, vx d i₀ k / vF n i₀ k ≤ ∑ k ∈ Ico s₀ e₀, vx d i₀ k :=
          Finset.sum_le_sum fun k _ => hF k
      _ ≤ 7 := hpre e₀ hcase
      _ ≤ 92 := by norm_num
  rw [not_le] at hcase
  have hmono := G_strictMono ks e₀ a₀
  have hex : ∃ q, e₀ < G ks e₀ a₀ (q+1) := ⟨e₀, lt_of_lt_of_le (Nat.lt_succ_self e₀) (hmono.id_le (e₀+1))⟩
  set m := Nat.find hex with hmdef
  have hmle : ∀ q < m, G ks e₀ a₀ (q+1) ≤ e₀ := fun q hq => not_lt.mp (Nat.find_min hex hq)
  have hGm : G ks e₀ a₀ m ≤ e₀ := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; exact hcase.le
    · have := hmle (m-1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this
  -- the group facts at every start below `e₀`
  have W := fun q (hq : G ks e₀ a₀ q < e₀) =>
    word_group (n := n) r hL (nonzero_paid r hs hXu hL hcap (G_start ks e₀ a₀ q hq))
      (zr_zero ks e₀ (G ks e₀ a₀ q + blen ks (G ks e₀ a₀ q)))
  have hlt : ∀ q < m, G ks e₀ a₀ q < e₀ := fun q hq =>
    lt_of_lt_of_le (hmono (Nat.lt_succ_self q)) (hmle q hq)
  refine high_interval_le_92_unit_chain r hz hXu hs
    (c := fun q => (MixedTieGroupCertificate.cOf
      (word ks (G ks e₀ a₀ q) (blen ks (G ks e₀ a₀ q))) : ℝ))
    (g := G ks e₀ a₀) (m := m) hmono.monotone hsa hGm
    (fun k h1 h2 => hh k (le_trans hsa h1) (lt_of_lt_of_le h2 hGm))
    (MixedTieEPosFirstGroup.E_pos_first_group r hs hXu hL hcap h11 h7 (g := G ks e₀ a₀) hba
      (hh _ hsa hcase))
    (fun q hq => lt_of_lt_of_le (by norm_num) (W q (hlt q hq)).1)
    (fun q hq => by rw [G_succ]; exact (W q (hlt q hq)).2.1)
    (fun q hq => by rw [G_succ]; exact (W q (hlt q hq)).2.2.1)
    (fun q hq => by rw [G_succ]; exact (W q (hlt q hq)).2.2.2.1)
    (hpre _ le_rfl) ?_
  by_cases hpm : G ks e₀ a₀ m < e₀
  · have hsp := Nat.find_spec hex
    rw [← hmdef, G_succ] at hsp
    exact (W m hpm).2.2.2.2 _ _ le_rfl hsp.le
  · rw [Finset.Ico_eq_empty_of_le (not_lt.mp hpm)]
    simp

end CollatzConjecture.MixedTieAssembly
