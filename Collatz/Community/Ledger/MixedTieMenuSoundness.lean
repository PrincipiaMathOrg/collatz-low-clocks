import Mathlib
import Collatz.Community.Ledger.MixedTieMenuCertificate

/-!
# Soundness of the mixed-tie menu tree (bridge (ii) of n-25e7723694, combinatorial core)

`MixedTieMenuCertificate.menu_words` lists the 25 root-to-leaf words of the checker's tree.
Here we prove that the tree is *sound*: any letter trace that carries an honest family of
launched visitors `(h,N)` (they evolve by the checker's `step`, i.e. the integer gap identity
(D)), and whose F-values obey the exact recursion (A) and the mixed-tie cap, and which passes
the joint visitor test (C) at every date, has its first positive block in the menu.

All the actual-chain inputs are explicit fields of `Trace`; `block_mem_menu` is then a theorem
about the landed computable `menu`.
-/

namespace MixedTieMenuSoundness
open MixedTieMenuCertificate

/-- The data of an actual letter trace starting at date `j`:
`ks k` the letter index at date `k`, `P t k` the pair `(h,N)` at date `k` of the visitor
launched at date `t`, `F k` the actual `F`, `A k` the common quantity `U_k - X_k - 1`. -/
structure Trace (j : ℕ) (ks : ℕ → ℕ) (P : ℕ → ℕ → ℕ × ℤ) (F A : ℕ → ℝ) : Prop where
  hlt12 : ∀ k, ks k < 12
  hlink : ∀ k, (L (ks k)).y = (L (ks (k+1))).x
  hflag : ∀ k, j < k → (L (ks k)).t = true → (L (ks (k-1))).d = 1
  hcap : ∀ k, j ≤ k → 6 ≤ ks k → F k ≤ 7
  hFsucc : ∀ k, F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d
  hlaunch : ∀ t, P t t = (0, 1)
  hstep : ∀ t k, j ≤ t → t ≤ k → step (ks k) (P t k).1 (P t k).2 = some (P t (k+1))
  htest : ∀ t k, j ≤ t → t ≤ k →
    ((f1 (P t k) : ℚ) : ℝ) < A k ∧ A k + ((f2 (P t k) : ℚ) : ℝ) + 1 ≤ F k

/-- The invariant relating a checker state at date `k` to the trace. -/
structure Inv (j : ℕ) (ks : ℕ → ℕ) (P : ℕ → ℕ → ℕ × ℤ) (F : ℕ → ℝ) (k : ℕ) (s : State) :
    Prop where
  hx : s.x = (L (ks k)).x
  hprev : j < k → s.prev = (L (ks (k-1))).d
  hprev0 : k = j → s.prev = 1
  hne : s.cs ≠ []
  hcs : ∀ p ∈ s.cs, ∃ t, j ≤ t ∧ t ≤ k ∧ p = P t k
  hF : F k ≤ (s.F : ℝ)

variable {j : ℕ} {ks : ℕ → ℕ} {P : ℕ → ℕ → ℕ × ℤ} {F A : ℕ → ℝ}

theorem foldl_qmax (g : ℕ × ℤ → ℚ) : ∀ (ps : List (ℕ × ℤ)) (a : ℚ),
    ps.foldl (fun a r => qmax a (g r)) a = a ∨
    ∃ q ∈ ps, ps.foldl (fun a r => qmax a (g r)) a = g q
  | [], a => Or.inl rfl
  | p :: ps, a => by
    simp only [List.foldl_cons]
    rcases foldl_qmax g ps (qmax a (g p)) with h | ⟨q, hq, h⟩
    · rw [h]; unfold qmax; split_ifs
      · exact Or.inr ⟨p, by simp, rfl⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨q, by simp [hq], h⟩

theorem fold_pick (g : ℕ × ℤ → ℚ) (p : ℕ × ℤ) (ps : List (ℕ × ℤ)) :
    ∃ q ∈ p :: ps, ps.foldl (fun a r => qmax a (g r)) (g p) = g q := by
  rcases foldl_qmax g ps (g p) with h | ⟨q, hq, h⟩
  · exact ⟨p, by simp, h⟩
  · exact ⟨q, by simp [hq], h⟩

/-- The joint test (3) passes when every carried pair is an honest visitor. -/
theorem budget_true {cs : List (ℕ × ℤ)} (hne : cs ≠ []) {A0 F0 : ℝ} {Fb : ℚ}
    (h : ∀ p ∈ cs, ((f1 p : ℚ) : ℝ) < A0 ∧ A0 + ((f2 p : ℚ) : ℝ) + 1 ≤ F0)
    (hF : F0 ≤ (Fb : ℝ)) : budget cs Fb = true := by
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨q1, hq1, e1⟩ := fold_pick f1 p ps
  obtain ⟨q2, hq2, e2⟩ := fold_pick f2 p ps
  simp only [budget, decide_eq_true_eq]
  rw [e1, e2]
  have a1 := (h q1 hq1).1
  have a2 := (h q2 hq2).2
  have : ((1 + f1 q1 + f2 q2 : ℚ) : ℝ) < (Fb : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem stepAll_sound (tr : Trace j ks P F A) {k : ℕ} (hk : j ≤ k) :
    ∀ cs : List (ℕ × ℤ), (∀ p ∈ cs, ∃ t, j ≤ t ∧ t ≤ k ∧ p = P t k) →
    ∃ ns, stepAll (ks k) cs = some ns ∧ ns ≠ [] ∧
      ∀ p ∈ ns, ∃ t, j ≤ t ∧ t ≤ k+1 ∧ p = P t (k+1)
  | [], _ => ⟨[(0,1)], rfl, by simp, by
      intro p hp
      simp only [List.mem_singleton] at hp
      exact ⟨k+1, by omega, le_rfl, by rw [hp, tr.hlaunch]⟩⟩
  | p :: ps, h => by
    obtain ⟨t, ht1, ht2, hp⟩ := h p (by simp)
    obtain ⟨r, hr, -, hr2⟩ := stepAll_sound tr hk ps (fun q hq => h q (by simp [hq]))
    refine ⟨r.insert (P t (k+1)), ?_, ?_, ?_⟩
    · simp only [stepAll, hp, tr.hstep t k ht1 ht2, hr]
    · exact List.ne_nil_of_mem (a := P t (k+1)) (by simp)
    · intro q hq
      rcases List.mem_insert_iff.mp hq with hq | hq
      · exact ⟨t, ht1, by omega, hq⟩
      · exact hr2 q hq

theorem extend_sound (tr : Trace j ks P F A) {k : ℕ} (hk : j ≤ k) {s : State}
    (hs : Inv j ks P F k s) : ∃ s', extend s (ks k) = some s' ∧ Inv j ks P F (k+1) s' := by
  have hFb : F k ≤ ((if 6 ≤ ks k then qmin s.F 7 else s.F : ℚ) : ℝ) := by
    split_ifs with h6
    · have := tr.hcap k hk h6
      unfold qmin
      split_ifs
      · exact hs.hF
      · push_cast; exact this
    · exact hs.hF
  have b1 : budget s.cs (if 6 ≤ ks k then qmin s.F 7 else s.F) = true :=
    budget_true hs.hne (fun p hp => by
      obtain ⟨t, h1, h2, rfl⟩ := hs.hcs p hp
      exact tr.htest t k h1 h2) hFb
  obtain ⟨ns, hns, hne', hns2⟩ := stepAll_sound tr hk s.cs hs.hcs
  have hF' : F (k+1) ≤ (((3 * (if 6 ≤ ks k then qmin s.F 7 else s.F) - 1) /
      ((2 ^ (L (ks k)).d : ℕ) : ℚ) : ℚ) : ℝ) := by
    rw [tr.hFsucc]
    push_cast
    gcongr
  have b2 : budget ns ((3 * (if 6 ≤ ks k then qmin s.F 7 else s.F) - 1) /
      ((2 ^ (L (ks k)).d : ℕ) : ℚ)) = true :=
    budget_true hne' (fun p hp => by
      obtain ⟨t, h1, h2, rfl⟩ := hns2 p hp
      exact tr.htest t (k+1) h1 h2) hF'
  have hc : ¬ (s.x ≠ (L (ks k)).x ∨ ((L (ks k)).t = true ∧ s.prev ≠ 1)) := by
    push Not
    refine ⟨hs.hx, fun ht => ?_⟩
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [hs.hprev hjk]; exact tr.hflag k hjk ht
    · exact hs.hprev0 (by omega)
  refine ⟨⟨(L (ks k)).y, (L (ks k)).d, ns, (3 * (if 6 ≤ ks k then qmin s.F 7 else s.F) - 1) /
      ((2 ^ (L (ks k)).d : ℕ) : ℚ)⟩, ?_, ?_⟩
  · simp only [extend, hc, b1, hns, b2, if_false, Bool.true_eq_false, ite_false]
  · exact ⟨tr.hlink k, fun _ => by simp, fun h => by omega, hne', hns2, hF'⟩

theorem live_sound (tr : Trace j ks P F A) :
    ∀ (n k : ℕ) (s : State), j ≤ k → Inv j ks P F k s → live n s = true
  | 0, _, _, _, _ => by simp [live]
  | n+1, k, s, hk, hs => by
    obtain ⟨s', he, hs'⟩ := extend_sound tr hk hs
    simp only [live, List.any_eq_true, List.mem_range]
    exact ⟨ks k, tr.hlt12 k, by rw [he]; exact live_sound tr n (k+1) s' (by omega) hs'⟩

/-- A generic `foldr` collection lemma for the checker's accumulating folds. -/
theorem foldr_collect {α : Type} (g : ℕ → Option (List α) → Option (List α))
    (Q : ℕ → List α → Prop)
    (hkeep : ∀ k acc res, g k acc = some res → ∃ r, acc = some r ∧ ∀ x ∈ r, x ∈ res)
    (hown : ∀ k r res, g k (some r) = some res → Q k res)
    (hmono : ∀ k res res', (∀ x ∈ res, x ∈ res') → Q k res → Q k res') :
    ∀ (l : List ℕ) (res : List α), l.foldr g (some []) = some res → ∀ k ∈ l, Q k res
  | [], _, _, k, hk => by simp at hk
  | a :: l, res, h, k, hk => by
    rw [List.foldr_cons] at h
    obtain ⟨r, hr, hsub⟩ := hkeep a _ res h
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [hr] at h; exact hown _ r res h
    · exact hmono k r res hsub (foldr_collect g Q hkeep hown hmono l r hr k hk)

/-- The checker's partial sums `(B, D)`: `B_{t+1} = 3 B_t + 2^{D_t} b_t`, `D_{t+1} = D_t + d_t`. -/
def BD (ks : ℕ → ℕ) (j : ℕ) : ℕ → ℤ × ℕ
  | 0 => (0, 0)
  | t+1 => (3 * (BD ks j t).1 + 2 ^ (BD ks j t).2 * bOf (L (ks (j+t))),
            (BD ks j t).2 + (L (ks (j+t))).d)

/-- The word of letters `j, …, j+m-1`. -/
def word (ks : ℕ → ℕ) (j m : ℕ) : List ℕ := (List.range m).map fun t => ks (j+t)

theorem word_succ (t : ℕ) : word ks j (t+1) = word ks j t ++ [ks (j+t)] := by
  simp [word, List.range_succ]

theorem tree_sound (tr : Trace j ks P F A) {m : ℕ} (hpos : 0 < (BD ks j m).1)
    (hneg : ∀ t, 1 ≤ t → t < m → (BD ks j t).1 ≤ 0) :
    ∀ (f t : ℕ) (s : State) (res : List (List ℕ × State)), t ≤ m → Inv j ks P F (j+t) s →
      tree f (word ks j t) s (BD ks j t).1 (BD ks j t).2 = some res → 1 ≤ t →
      word ks j m ∈ res.map Prod.fst := by
  intro f
  induction f with
  | zero =>
    intro t s res htm hs h h1
    rcases Nat.lt_or_ge t m with hlt | hge
    · have := hneg t h1 hlt
      rw [tree, if_neg (by omega)] at h
      exact absurd h (by simp)
    · obtain rfl : t = m := by omega
      rw [tree, if_pos hpos, live_sound tr 2 _ s (by omega) hs, if_pos rfl] at h
      cases h; simp
  | succ f ih =>
    intro t s res htm hs h h1
    rcases Nat.lt_or_ge t m with hlt | hge
    · have hn := hneg t h1 hlt
      rw [tree, if_neg (by omega)] at h
      obtain ⟨v, hv, hsv⟩ := extend_sound tr (k := j+t) (by omega) hs
      have key := foldr_collect _
        (fun k res => ∀ v, extend s k = some v → ∃ tt,
          tree f (word ks j t ++ [k]) v (3 * (BD ks j t).1 + 2 ^ (BD ks j t).2 * bOf (L k))
            ((BD ks j t).2 + (L k).d) = some tt ∧ ∀ x ∈ tt, x ∈ res)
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
            cases hh
            exact ⟨tt, htt, fun x hx => by simp [hx]⟩)
        (by
          intro k r1 r2 hsub hq v' hv'
          obtain ⟨tt, h1', h2'⟩ := hq v' hv'
          exact ⟨tt, h1', fun x hx => hsub x (h2' x hx)⟩)
        (List.range 12) res h (ks (j+t)) (List.mem_range.2 (tr.hlt12 _)) v hv
      obtain ⟨tt, htt, hsub⟩ := key
      rw [← word_succ] at htt
      have hm := ih (t+1) v tt (by omega) hsv htt (by omega)
      obtain ⟨x, hx, hx'⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨x, hsub x hx, hx'⟩
    · obtain rfl : t = m := by omega
      rw [tree, if_pos hpos, live_sound tr 2 _ s (by omega) hs, if_pos rfl] at h
      cases h; simp

/-- **Bridge (ii), combinatorial core.** On an honest trace, the first positive block starting
at an adverse letter `7`, `9` or `11` is one of the 25 words of the menu. -/
theorem block_mem_menu (tr : Trace j ks P F A) (hadv : ks j ∈ [7, 9, 11]) {m : ℕ}
    (hm : 1 ≤ m) (hpos : 0 < (BD ks j m).1) (hneg : ∀ t, 1 ≤ t → t < m → (BD ks j t).1 ≤ 0) :
    word ks j m ∈ menu.map Prod.fst := by
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp menu_isSome
  have hmenu : menu = M := by simp [menu, hM]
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
  obtain ⟨tt, htt, hsub⟩ := key
  have hw1 : word ks j 1 = [ks j] := by simp [word]
  have hb1 : BD ks j 1 = (bOf (L (ks j)), (L (ks j)).d) := by simp [BD]
  have htt' : tree 9 (word ks j 1) s1 (BD ks j 1).1 (BD ks j 1).2 = some tt := by
    rw [hw1, hb1]; exact htt
  have hmem := tree_sound tr hpos hneg 9 1 s1 tt hm hs1 htt' le_rfl
  rw [hmenu]
  obtain ⟨x, hx, hx'⟩ := List.mem_map.mp hmem
  exact List.mem_map.mpr ⟨x, hsub x hx, hx'⟩

end MixedTieMenuSoundness
