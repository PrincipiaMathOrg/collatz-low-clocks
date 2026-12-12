import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! # Retained-source induction on the one-family sparse set (findings n-c8615e1591)

Formalizes @adriendeliege's note n-c8615e1591 ("A smaller actual sparse residual by restricting
source induction to necessary nonunits"), part lean-29f4bd9180db.

**The actual rows.** `rows` is the list of the 12,188 leaves `(off, r, h)` of the accepted one-family
residue tree (`OneFamilyReduction.treeStream`), in depth-first order over the six top subtrees of
`OneFamilyReduction.root_row`. Leaf `(off, r, h)` is the paper row `r h word` of `descent.tsv`
(SHA-256 304a3d4d9c8ab75c73e3d92a1a1764403e394c6c3578714318bd5e09e43f82b7). In shifted coordinates its
start is `x = start e + stride e * t = 4(r+h)+3 + 4h t` and its terminal is `y = b + d t`, where
`term e = some (b, d)` replays the packed word at `off` (`plainWord`, the landed source-aware replay with
the request checks removed). A Python mirror of `walk`/`word` confirms that these 12,188 pairs `(x, y)`
and their gate lists equal the rows of `descent.tsv` exactly.

**Definitions.**
* `live n`: `drops n (Nat.size n) n = false`, the exact survival test of `TriplingMersenneSupport.S`
  (`T^j n ≥ n` for `1 ≤ j ≤ bit_length n`).
* `Keep y := y even ∨ 3 ∤ y ∨ ∃ row e, ∃ t, term e = (b,d), b + d t = y, live x, 2x ≤ 3y+1`, with `x` the
  row's start at the same `t`.
* `SStar c`: some ORIGINAL paper request occurrence (`TriplingMersenneSupport.paperRequests`) has parent
  `c` at a source `n` that is both live and `Keep`. So `SStar ⊆ S` (`sStar_sub_S`).
* `ForwardPaid c`: both arms `c` and `9c-1` have forward shortcut iterates `u, v > 0` with
  `196609 u ≤ c` and `196609 v ≤ c` (the original price).

**Theorems.**
* `constant_of_sStar_unpaid`: for every shortcut-invariant `P`, the comparisons `P c ↔ P (9c-1)` at the
  parents in `SStar` that are not `ForwardPaid` make `P` constant on the positive integers.
  `constant_of_sStar` is the version without the payment deletion.
* `collatz_iff_meet_sStar`, `collatz_iff_meet_sStar_unpaid`: `(∀ n > 0, ReachesOne n)` iff the forward
  shortcut orbits of `c` and `9c-1` meet (different clocks allowed) at every `c ∈ SStar`
  (resp. every `c ∈ SStar` that is not `ForwardPaid`).

**Proof (the note's induction).** Strong induction on positive `x` RESTRICTED to `Keep x`. Even `x` halve,
and an excluded half `y` (odd, `3 ∣ y`) goes on to the unit `T y < x`. `x ≡ 1 (mod 4)` drops to
`(3x+1)/4`, a unit. A hard `x` that is not live has a smaller forward iterate, a unit. A base point
`4r+3` of a leaf uses its landed ordinary drop (`baseOK`). A live hard `x` on a shifted row has all its
request parents in `SStar` (its source `x` is live and `Keep`), so the landed source-aware word gives
`P x ↔ P y` for the row's terminal `y < x`. If `y` is not `Keep`, then `2x > 3y+1` because this very row
would otherwise certify `Keep y`, so `T y = (3y+1)/2 < x` is a unit and the induction applies there. A
`ForwardPaid` gate is discharged by the induction at its two forward terminals, units below `x` since
`c < 196609 x`. After the restricted induction, an excluded `x` has `P x ↔ P (T x)` with `T x` a unit.
This last transport may go up and is used only after the restricted induction is complete.

**Source induction versus pointwise Below.** The deletion of a parent `c ∈ S \ SStar` is NOT a proof of the
comparison at `c` (no `TriplingAgreementBelowWith` statement is made at any deleted `c`). It only shows
that the induction never calls `c`: every call of `c` comes from a source that is either not live or not
`Keep`, and such sources are settled without their requests.

**Row soundness reuses the landed kernel checks.** No request table is re-decoded here. Each of the 52
landed source-aware piece facts `OneFamilySparseTreeWalk.walk (OneFamilySparseIndexedTree.leaf grammar R
wordStream) treeStream 64 st r h s = some _` (with a paper-closed table `R`) is read through `walk_collect`:
every leaf it visits passes the landed `leaf` check, whose word gives the row's label identity under the
comparisons at its own canonical requests, with terminal `term e` (`word_agree`). The pieces' leaves, in
the landed assembly order, are exactly `rows` (`pieceRows_eq`, one kernel list comparison). -/

namespace CollatzConjecture.OneFamilyRetainedSource

open OneFamilyReduction

set_option maxRecDepth 100000

/-! ## Plain replay of a packed word (no request table) -/

/-- A primitive letter applied to `a + s t`, forgetting the comparison parent. -/
def plainPrim (i a s : ℕ) : Option (ℕ × ℕ) :=
  if 1 ≤ i ∧ i ≤ 8 then
    match (letter i).app a s with
    | none => none
    | some y => some (y.1, y.2.1)
  else none

/-- Grammar symbol expansion, as `OneFamilySparseIndexedChecker.symbol` without the request cursor. -/
def plainSymbol (g : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | f+1, i, a, s =>
    if i < 9 then plainPrim i a s
    else
      match plainSymbol g f (ruleL g i) a s with
      | none => none
      | some mid => plainSymbol g f (ruleR g i) mid.1 mid.2

/-- A packed word, as `OneFamilySparseIndexedChecker.word` without the request cursor. -/
def plainWord (g sf : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | f+1, w, a, s =>
    if w%1024 = 0 then some (a, s)
    else
      match plainSymbol g sf (w%1024) a s with
      | none => none
      | some mid => plainWord g sf f (w/1024) mid.1 mid.2

theorem prim_agree {R : OneFamilySparseIndexedChecker.RequestTable} {srcA srcS i a s cursor : ℕ}
    {out : OneFamilySparseIndexedChecker.State}
    (h : OneFamilySparseIndexedChecker.primitive R srcA srcS i a s cursor = some out) :
    plainPrim i a s = some (out.1, out.2.1) := by
  unfold OneFamilySparseIndexedChecker.primitive at h
  unfold plainPrim
  split at h
  · rename_i valid
    rw [if_pos valid]
    split at h
    · exact absurd h (by simp)
    · rename_i y hy
      rw [hy]
      split at h
      · split at h
        · have e := Option.some.inj h
          subst e
          rfl
        · exact absurd h (by simp)
      · have e := Option.some.inj h
        subst e
        rfl
  · exact absurd h (by simp)

theorem symbol_agree {g : ℕ} {R : OneFamilySparseIndexedChecker.RequestTable} {srcA srcS : ℕ} :
    ∀ (f i a s cursor : ℕ) (out : OneFamilySparseIndexedChecker.State),
      OneFamilySparseIndexedChecker.symbol g R srcA srcS f i a s cursor = some out →
      plainSymbol g f i a s = some (out.1, out.2.1)
  | 0, _, _, _, _, _, h => by simp [OneFamilySparseIndexedChecker.symbol] at h
  | f+1, i, a, s, cursor, out, h => by
    simp only [OneFamilySparseIndexedChecker.symbol] at h
    simp only [plainSymbol]
    split at h
    · rename_i lt
      rw [if_pos lt]
      exact prim_agree h
    · rename_i ge
      rw [if_neg ge]
      split at h
      · exact absurd h (by simp)
      · rename_i mid hm
        rw [symbol_agree f _ a s cursor mid hm]
        exact symbol_agree f _ mid.1 mid.2.1 mid.2.2 out h

theorem word_agree {g : ℕ} {R : OneFamilySparseIndexedChecker.RequestTable} {srcA srcS sf : ℕ} :
    ∀ (f w a s cursor : ℕ) (out : OneFamilySparseIndexedChecker.State),
      OneFamilySparseIndexedChecker.word g R srcA srcS sf f w a s cursor = some out →
      plainWord g sf f w a s = some (out.1, out.2.1)
  | 0, _, _, _, _, _, h => by simp [OneFamilySparseIndexedChecker.word] at h
  | f+1, w, a, s, cursor, out, h => by
    simp only [OneFamilySparseIndexedChecker.word] at h
    simp only [plainWord]
    split at h
    · rename_i z
      rw [if_pos z]
      have e := Option.some.inj h
      subst e
      rfl
    · rename_i nz
      rw [if_neg nz]
      split at h
      · exact absurd h (by simp)
      · rename_i mid hm
        rw [symbol_agree sf _ a s cursor mid hm]
        exact word_agree f _ mid.1 mid.2.1 mid.2.2 out h

/-! ## Leaves of a tree walk -/

/-- A leaf `(off, r, h)`: word address `off`, row `n = 4(r + h j) + 3`. -/
abbrev Leaf := ℕ × ℕ × ℕ

/-- The leaf that records the leaves it visits. -/
def collectLeaf (off r h : ℕ) (acc : List Leaf) : Option (List Leaf) := some ((off, r, h) :: acc)

/-- The leaves of the subtree at stream position `st` with row `(r,h)`, in depth-first order. -/
def leavesOf (st r h : ℕ) : List Leaf :=
  match OneFamilySparseTreeWalk.walk collectLeaf treeStream 64 st r h [] with
  | some res => res.2.reverse
  | none => []

/-- Every walk that succeeds visits the leaves recorded by the collecting walk, each leaf passes the
leaf check, and those leaves cover the row `(r,h)`. Nothing is evaluated: the traversal is the same. -/
theorem walk_collect {S : Type} (leaf : ℕ → ℕ → ℕ → S → Option S) (ts : List ℕ) :
    ∀ (f st r h : ℕ) (s : S) (res : ℕ × S),
      OneFamilySparseTreeWalk.walk leaf ts f st r h s = some res →
      ∀ acc : List Leaf, ∃ L : List Leaf,
        OneFamilySparseTreeWalk.walk collectLeaf ts f st r h acc = some (res.1, L ++ acc) ∧
        (∀ e ∈ L, ∃ s₁ s₂, leaf e.1 e.2.1 e.2.2 s₁ = some s₂) ∧
        (∀ j, ∃ e ∈ L, ∃ j', 4*(r+h*j)+3 = 4*(e.2.1+e.2.2*j')+3)
  | 0, _, _, _, _, _, checked => by simp [OneFamilySparseTreeWalk.walk] at checked
  | f+1, st, r, h, s, res, checked => by
    intro acc
    simp only [OneFamilySparseTreeWalk.walk] at checked ⊢
    split_ifs at checked ⊢ with c2 c3 c1
    · split at checked
      · contradiction
      · rename_i first first_ok
        obtain ⟨L1, e1, l1, v1⟩ := walk_collect leaf ts f _ r _ s first first_ok acc
        obtain ⟨L2, e2, l2, v2⟩ := walk_collect leaf ts f first.1 _ _ first.2 res checked (L1 ++ acc)
        refine ⟨L2 ++ L1, ?_, ?_, ?_⟩
        · rw [e1]
          simp only []
          rw [e2]
          simp [List.append_assoc]
        · intro e he
          rcases List.mem_append.mp he with m | m
          · exact l2 e m
          · exact l1 e m
        · intro j
          obtain ⟨i, hi | hi⟩ : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
          · obtain ⟨e, he, j', hj⟩ := v1 i
            exact ⟨e, List.mem_append_right _ he, j', by rw [← hj, hi]; ring⟩
          · obtain ⟨e, he, j', hj⟩ := v2 i
            exact ⟨e, List.mem_append_left _ he, j', by rw [← hj, hi]; ring⟩
    · split at checked
      · contradiction
      · rename_i first first_ok
        split at checked
        · contradiction
        · rename_i second second_ok
          obtain ⟨L1, e1, l1, v1⟩ := walk_collect leaf ts f _ r _ s first first_ok acc
          obtain ⟨L2, e2, l2, v2⟩ :=
            walk_collect leaf ts f first.1 _ _ first.2 second second_ok (L1 ++ acc)
          obtain ⟨L3, e3, l3, v3⟩ :=
            walk_collect leaf ts f second.1 _ _ second.2 res checked (L2 ++ (L1 ++ acc))
          refine ⟨L3 ++ (L2 ++ L1), ?_, ?_, ?_⟩
          · rw [e1]
            simp only []
            rw [e2]
            simp only []
            rw [e3]
            simp [List.append_assoc]
          · intro e he
            rcases List.mem_append.mp he with m | m
            · exact l3 e m
            · rcases List.mem_append.mp m with m | m
              · exact l2 e m
              · exact l1 e m
          · intro j
            obtain ⟨i, hi | hi | hi⟩ : ∃ i, j = 3*i ∨ j = 3*i+1 ∨ j = 3*i+2 := ⟨j/3, by omega⟩
            · obtain ⟨e, he, j', hj⟩ := v1 i
              exact ⟨e, List.mem_append_right _ (List.mem_append_right _ he), j',
                by rw [← hj, hi]; ring⟩
            · obtain ⟨e, he, j', hj⟩ := v2 i
              exact ⟨e, List.mem_append_right _ (List.mem_append_left _ he), j',
                by rw [← hj, hi]; ring⟩
            · obtain ⟨e, he, j', hj⟩ := v3 i
              exact ⟨e, List.mem_append_left _ he, j', by rw [← hj, hi]; ring⟩
    · split at checked
      · contradiction
      · rename_i target target_ok
        have eq := Option.some.inj checked
        subst eq
        obtain ⟨L, e, l, v⟩ := walk_collect leaf ts f _ r h s target target_ok acc
        refine ⟨L, ?_, l, v⟩
        rw [e]
    · split at checked
      · contradiction
      · rename_i final final_ok
        have eq := Option.some.inj checked
        subst eq
        refine ⟨[(st/4%32768, r, h)], rfl, ?_, ?_⟩
        · intro e he
          rw [List.mem_singleton] at he
          subst he
          exact ⟨s, final, final_ok⟩
        · intro j
          exact ⟨_, List.mem_singleton_self _, j, rfl⟩

theorem mem_leavesOf {S : Type} {leaf : ℕ → ℕ → ℕ → S → Option S} {st r h : ℕ} {s : S}
    {res : ℕ × S} (W : OneFamilySparseTreeWalk.walk leaf treeStream 64 st r h s = some res) :
    (∀ e ∈ leavesOf st r h, ∃ s₁ s₂, leaf e.1 e.2.1 e.2.2 s₁ = some s₂) ∧
    (∀ j, ∃ e ∈ leavesOf st r h, ∃ j', 4*(r+h*j)+3 = 4*(e.2.1+e.2.2*j')+3) := by
  obtain ⟨L, e, l, v⟩ := walk_collect leaf treeStream 64 st r h s res W []
  have hL : leavesOf st r h = L.reverse := by
    unfold leavesOf
    rw [e]
    simp
  rw [hL]
  refine ⟨fun x hx => l x (List.mem_reverse.mp hx), fun j => ?_⟩
  obtain ⟨x, hx, j', hj⟩ := v j
  exact ⟨x, List.mem_reverse.mpr hx, j', hj⟩

/-! ## The actual rows and their terminals -/

/-- The packed word at address `off` (as read by `OneFamilySparseIndexedTree.leaf`). -/
def wbits (off : ℕ) : ℕ := (nth wordStream (off/2048) >>> (10*(off%2048)))%2^280

/-- Shifted start of row `e`: `x = start e + stride e * t`, `t ≥ 0`. -/
def start (e : Leaf) : ℕ := 4*(e.2.1+e.2.2)+3
def stride (e : Leaf) : ℕ := 4*e.2.2

/-- Terminal of row `e` in shifted coordinates: `y = b + d t` when `term e = some (b, d)`. -/
def term (e : Leaf) : Option (ℕ × ℕ) :=
  plainWord grammar 64 64 (wbits e.1) (start e) (stride e)

/-- The six top subtrees of `OneFamilyReduction.root_row`, as `(stream position, r, h)`. -/
def topList : List (ℕ × ℕ × ℕ) :=
  [(1+4*49062, 0, 2), (1+4*81758, 1, 4), (1+4*89992, 3, 24), (1+4*138258, 15, 24),
    (1+4*178724, 7, 12), (1+4*16365, 11, 12)]

/-- **The 12,188 actual paper rows**: the leaves of the accepted residue tree, depth first. -/
def rows : List Leaf := topList.flatMap (fun p => leavesOf p.1 p.2.1 p.2.2)

open TriplingOneFamilySparseRequests in
/-- Comparisons at the canonical paper requests whose source is exactly `n`. -/
def CallsPaper (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t, source q t = n → Q P (parent q t)

/-- What the landed leaf check gives at one row: the base point drops, and the word takes the shifted
start to the terminal `b + d t` with `0 < b < start`, `d ≤ stride`, under the comparisons at the row's
own canonical requests. -/
def LeafSound (e : Leaf) : Prop :=
  OneFamilySparseBaseStandalone.baseOK e.2.1 = true ∧
  ∃ b d, term e = some (b, d) ∧ 0 < b ∧ b < start e ∧ d ≤ stride e ∧
    ∀ P : ℕ → Prop, Laws P → ∀ t, CallsPaper P (start e + stride e * t) →
      (P (start e + stride e * t) ↔ P (b + d * t))

/-- A request table all of whose entries are canonical paper requests. -/
def PaperClosed (R : OneFamilySparseIndexedChecker.RequestTable) : Prop :=
  ∀ i q, R i = some q → ∃ r ∈ TriplingMersenneSupport.paperRequests,
    (⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩ :
      OneFamilySparseIndexedChecker.Request) = q

theorem leafSound_of_leaf {R : OneFamilySparseIndexedChecker.RequestTable} (hR : PaperClosed R)
    {off r h offsets result : ℕ}
    (checked : OneFamilySparseIndexedTree.leaf grammar R wordStream off r h offsets = some result) :
    LeafSound (off, r, h) := by
  unfold OneFamilySparseIndexedTree.leaf at checked
  split at checked
  · rename_i base
    split at checked
    · contradiction
    · rename_i y word_checked
      split at checked
      · rename_i bounds
        refine ⟨base, y.1, y.2.1, word_agree _ _ _ _ _ y word_checked, bounds.1, bounds.2.1,
          bounds.2.2, ?_⟩
        intro P L t calls
        apply OneFamilySparseIndexedChecker.word_sound L 64 _ _ _ _ y word_checked t
        intro i q hq t' hs
        obtain ⟨rr, mem, rfl⟩ := hR i q hq
        exact calls rr mem t' hs
      · contradiction
  · contradiction

/-- Row `(r,h)`: every `n = 4(r+hj)+3` lies on an actual row that passes the leaf check. -/
def Good (r h : ℕ) : Prop :=
  ∀ j, ∃ e ∈ rows, ∃ j', 4*(r+h*j)+3 = 4*(e.2.1+e.2.2*j')+3 ∧ LeafSound e

theorem good_two {r h : ℕ} (a : Good r (2*h)) (b : Good (r+h) (2*h)) : Good r h := by
  intro j
  obtain ⟨i, hi | hi⟩ : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
  · obtain ⟨e, he, j', hj, hs⟩ := a i
    exact ⟨e, he, j', by rw [← hj, hi]; ring, hs⟩
  · obtain ⟨e, he, j', hj, hs⟩ := b i
    exact ⟨e, he, j', by rw [← hj, hi]; ring, hs⟩

theorem good_three {r h : ℕ} (a : Good r (3*h)) (b : Good (r+h) (3*h))
    (c : Good (r+2*h) (3*h)) : Good r h := by
  intro j
  obtain ⟨i, hi | hi | hi⟩ : ∃ i, j = 3*i ∨ j = 3*i+1 ∨ j = 3*i+2 := ⟨j/3, by omega⟩
  · obtain ⟨e, he, j', hj, hs⟩ := a i
    exact ⟨e, he, j', by rw [← hj, hi]; ring, hs⟩
  · obtain ⟨e, he, j', hj, hs⟩ := b i
    exact ⟨e, he, j', by rw [← hj, hi]; ring, hs⟩
  · obtain ⟨e, he, j', hj, hs⟩ := c i
    exact ⟨e, he, j', by rw [← hj, hi]; ring, hs⟩

/-- A landed source-aware piece walk on a paper-closed table, whose leaves are actual rows, gives `Good`. -/
theorem good_of_piece {R : OneFamilySparseIndexedChecker.RequestTable} (hR : PaperClosed R)
    {st r h offsets : ℕ} {res : ℕ × ℕ}
    (W : OneFamilySparseTreeWalk.walk (OneFamilySparseIndexedTree.leaf grammar R wordStream)
      treeStream 64 st r h offsets = some res)
    (sub : ∀ e ∈ leavesOf st r h, e ∈ rows) : Good r h := by
  obtain ⟨l, v⟩ := mem_leavesOf W
  intro j
  obtain ⟨e, he, j', hj⟩ := v j
  obtain ⟨s₁, s₂, ok⟩ := l e he
  exact ⟨e, sub e he, j', hj, leafSound_of_leaf hR ok⟩

/-! ## The 52 landed source-aware pieces -/

/-- The landed pieces as `(stream position, r, h)`, in the order of the landed assembly
(`OneFamilyPaperRowsA`, `OneFamilyPaperRow15_24`, `OneFamilyPaperRow7_12`, `walk_11_12`). -/
def pieceList : List (ℕ × ℕ × ℕ) :=
  [(1+4*49064, 0, 4), (1+4*49005, 2, 12), (1+4*8142, 6, 384), (1+4*8162, 198, 384),
    (1+4*16345, 102, 192), (1+4*24415, 54, 96), (1+4*32501, 30, 192), (1+4*32596, 126, 192),
    (1+4*32638, 78, 96), (1+4*33903, 18, 24), (1+4*48966, 10, 24), (1+4*48907, 22, 72),
    (1+4*48865, 46, 144), (1+4*48885, 118, 144), (1+4*48947, 70, 72), (1+4*59868, 1, 144),
    (1+4*59888, 73, 144), (1+4*65350, 25, 72), (1+4*65288, 49, 144), (1+4*65308, 121, 144),
    (1+4*65409, 13, 24), (1+4*81780, 5, 12), (1+4*73509, 9, 144), (1+4*73526, 57, 144),
    (1+4*73546, 105, 144), (1+4*73692, 33, 48), (1+4*81741, 21, 24), (1+4*89994, 3, 48),
    (1+4*89848, 27, 192), (1+4*89806, 123, 384), (1+4*89826, 315, 384), (1+4*89972, 75, 96),
    (1+4*110621, 15, 192), (1+4*90069, 111, 384), (1+4*90089, 303, 384), (1+4*114614, 63, 192),
    (1+4*114634, 159, 192), (1+4*136795, 39, 384), (1+4*136815, 231, 384), (1+4*138163, 135, 192),
    (1+4*138205, 87, 96), (1+4*163487, 7, 72), (1+4*139050, 31, 288), (1+4*139070, 175, 288),
    (1+4*139238, 103, 144), (1+4*163445, 55, 144), (1+4*163403, 127, 288), (1+4*163423, 271, 288),
    (1+4*178667, 19, 72), (1+4*178687, 43, 72), (1+4*178704, 67, 72), (1+4*16365, 11, 12)]

def pieceRows : List Leaf := pieceList.flatMap (fun p => leavesOf p.1 p.2.1 p.2.2)

/-- The pieces' leaves, in the landed assembly order, are exactly the 12,188 rows (kernel check of the
tree traversal only; no word or request is evaluated). -/
theorem pieceRows_eq : pieceRows = rows := by decide +kernel

theorem rows_length : rows.length = 12188 := by decide +kernel

theorem sub_of_mem {p : ℕ × ℕ × ℕ} (hp : p ∈ pieceList) :
    ∀ e ∈ leavesOf p.1 p.2.1 p.2.2, e ∈ rows := by
  intro e he
  rw [← pieceRows_eq]
  exact List.mem_flatMap.mpr ⟨p, hp, he⟩

theorem good_49064 : Good 0 4 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece49064.tab_paper i q h) OneFamilyPaperPiece49064.walk_piece
    (sub_of_mem (p := (1+4*49064, 0, 4)) (by decide))

theorem good_49005 : Good 2 12 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece49005.tab_paper i q h) OneFamilyPaperPiece49005.walk_piece
    (sub_of_mem (p := (1+4*49005, 2, 12)) (by decide))

theorem good_8142 : Good 6 384 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows8142.walk_8142
    (sub_of_mem (p := (1+4*8142, 6, 384)) (by decide))

theorem good_8162 : Good 198 384 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows8162.walk_8162
    (sub_of_mem (p := (1+4*8162, 198, 384)) (by decide))

theorem good_16345 : Good 102 192 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows16345.walk_16345
    (sub_of_mem (p := (1+4*16345, 102, 192)) (by decide))

theorem good_24415 : Good 54 96 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows24415.walk_24415
    (sub_of_mem (p := (1+4*24415, 54, 96)) (by decide))

theorem good_32501 : Good 30 192 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece32501.tab_paper i q h) OneFamilyPaperPiece32501.walk_piece
    (sub_of_mem (p := (1+4*32501, 30, 192)) (by decide))

theorem good_32596 : Good 126 192 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows32596.walk_32596
    (sub_of_mem (p := (1+4*32596, 126, 192)) (by decide))

theorem good_32638 : Good 78 96 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece32638.tab_paper i q h) OneFamilyPaperPiece32638.walk_piece
    (sub_of_mem (p := (1+4*32638, 78, 96)) (by decide))

theorem good_33903 : Good 18 24 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece33903.tab_paper i q h) OneFamilyPaperPiece33903.walk_piece
    (sub_of_mem (p := (1+4*33903, 18, 24)) (by decide))

theorem good_48966 : Good 10 24 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece48966.tab_paper i q h) OneFamilyPaperPiece48966.walk_piece
    (sub_of_mem (p := (1+4*48966, 10, 24)) (by decide))

theorem good_48907 : Good 22 72 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows48907.walk_48907
    (sub_of_mem (p := (1+4*48907, 22, 72)) (by decide))

theorem good_48865 : Good 46 144 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows48865.walk_48865
    (sub_of_mem (p := (1+4*48865, 46, 144)) (by decide))

theorem good_48885 : Good 118 144 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows48885.walk_48885
    (sub_of_mem (p := (1+4*48885, 118, 144)) (by decide))

theorem good_48947 : Good 70 72 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece48947.tab_paper i q h) OneFamilyPaperPiece48947.walk_piece
    (sub_of_mem (p := (1+4*48947, 70, 72)) (by decide))

theorem good_59868 : Good 1 144 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece59868.tab_paper i q h) OneFamilyPaperPiece59868.walk_piece
    (sub_of_mem (p := (1+4*59868, 1, 144)) (by decide))

theorem good_59888 : Good 73 144 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows59888.walk_59888
    (sub_of_mem (p := (1+4*59888, 73, 144)) (by decide))

theorem good_65350 : Good 25 72 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece65350.tab_paper i q h) OneFamilyPaperPiece65350.walk_piece
    (sub_of_mem (p := (1+4*65350, 25, 72)) (by decide))

theorem good_65288 : Good 49 144 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows65288.walk_65288
    (sub_of_mem (p := (1+4*65288, 49, 144)) (by decide))

theorem good_65308 : Good 121 144 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows65308.walk_65308
    (sub_of_mem (p := (1+4*65308, 121, 144)) (by decide))

theorem good_65409 : Good 13 24 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece65409.tab_paper i q h) OneFamilyPaperPiece65409.walk_piece
    (sub_of_mem (p := (1+4*65409, 13, 24)) (by decide))

theorem good_81780 : Good 5 12 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece81780.tab_paper i q h) OneFamilyPaperPiece81780.walk_piece
    (sub_of_mem (p := (1+4*81780, 5, 12)) (by decide))

theorem good_73509 : Good 9 144 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece73509.tab_paper i q h) OneFamilyPaperPiece73509.walk_piece
    (sub_of_mem (p := (1+4*73509, 9, 144)) (by decide))

theorem good_73526 : Good 57 144 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows73526.walk_73526
    (sub_of_mem (p := (1+4*73526, 57, 144)) (by decide))

theorem good_73546 : Good 105 144 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows73546.walk_73546
    (sub_of_mem (p := (1+4*73546, 105, 144)) (by decide))

theorem good_73692 : Good 33 48 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows73692.walk_73692
    (sub_of_mem (p := (1+4*73692, 33, 48)) (by decide))

theorem good_81741 : Good 21 24 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece81741.tab_paper i q h) OneFamilyPaperPiece81741.walk_piece
    (sub_of_mem (p := (1+4*81741, 21, 24)) (by decide))

theorem good_89994 : Good 3 48 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece89994.tab_paper i q h) OneFamilyPaperPiece89994.walk_piece
    (sub_of_mem (p := (1+4*89994, 3, 48)) (by decide))

theorem good_89848 : Good 27 192 :=
  good_of_piece (fun i q h => OneFamilyPaperPiece89848.tab_paper i q h) OneFamilyPaperPiece89848.walk_piece
    (sub_of_mem (p := (1+4*89848, 27, 192)) (by decide))

theorem good_89806 : Good 123 384 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows89806.walk_89806
    (sub_of_mem (p := (1+4*89806, 123, 384)) (by decide))

theorem good_89826 : Good 315 384 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows89826.walk_89826
    (sub_of_mem (p := (1+4*89826, 315, 384)) (by decide))

theorem good_89972 : Good 75 96 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperRows89972.walk_89972
    (sub_of_mem (p := (1+4*89972, 75, 96)) (by decide))

theorem good_110621 : Good 15 192 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece110621.idx i q h) OneFamilyPaperPiece110621.walk_piece
    (sub_of_mem (p := (1+4*110621, 15, 192)) (by decide))

theorem good_90069 : Good 111 384 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece90069.idx i q h) OneFamilyPaperPiece90069.walk_piece
    (sub_of_mem (p := (1+4*90069, 111, 384)) (by decide))

theorem good_90089 : Good 303 384 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece90089.idx i q h) OneFamilyPaperPiece90089.walk_piece
    (sub_of_mem (p := (1+4*90089, 303, 384)) (by decide))

theorem good_114614 : Good 63 192 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece114614.idx i q h) OneFamilyPaperPiece114614.walk_piece
    (sub_of_mem (p := (1+4*114614, 63, 192)) (by decide))

theorem good_114634 : Good 159 192 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece114634.idx i q h) OneFamilyPaperPiece114634.walk_piece
    (sub_of_mem (p := (1+4*114634, 159, 192)) (by decide))

theorem good_136795 : Good 39 384 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece136795.idx i q h) OneFamilyPaperPiece136795.walk_piece
    (sub_of_mem (p := (1+4*136795, 39, 384)) (by decide))

theorem good_136815 : Good 231 384 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece136815.idx i q h) OneFamilyPaperPiece136815.walk_piece
    (sub_of_mem (p := (1+4*136815, 231, 384)) (by decide))

theorem good_138163 : Good 135 192 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece138163.idx i q h) OneFamilyPaperPiece138163.walk_piece
    (sub_of_mem (p := (1+4*138163, 135, 192)) (by decide))

theorem good_138205 : Good 87 96 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece138205.idx i q h) OneFamilyPaperPiece138205.walk_piece
    (sub_of_mem (p := (1+4*138205, 87, 96)) (by decide))

theorem good_163487 : Good 7 72 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece163487.idx i q h) OneFamilyPaperPiece163487.walk_piece
    (sub_of_mem (p := (1+4*163487, 7, 72)) (by decide))

theorem good_139050 : Good 31 288 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece139050.idx i q h) OneFamilyPaperPiece139050.walk_piece
    (sub_of_mem (p := (1+4*139050, 31, 288)) (by decide))

theorem good_139070 : Good 175 288 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece139070.idx i q h) OneFamilyPaperPiece139070.walk_piece
    (sub_of_mem (p := (1+4*139070, 175, 288)) (by decide))

theorem good_139238 : Good 103 144 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece139238.idx i q h) OneFamilyPaperPiece139238.walk_piece
    (sub_of_mem (p := (1+4*139238, 103, 144)) (by decide))

theorem good_163445 : Good 55 144 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece163445.idx i q h) OneFamilyPaperPiece163445.walk_piece
    (sub_of_mem (p := (1+4*163445, 55, 144)) (by decide))

theorem good_163403 : Good 127 288 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece163403.idx i q h) OneFamilyPaperPiece163403.walk_piece
    (sub_of_mem (p := (1+4*163403, 127, 288)) (by decide))

theorem good_163423 : Good 271 288 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece163423.idx i q h) OneFamilyPaperPiece163423.walk_piece
    (sub_of_mem (p := (1+4*163423, 271, 288)) (by decide))

theorem good_178667 : Good 19 72 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece178667.idx i q h) OneFamilyPaperPiece178667.walk_piece
    (sub_of_mem (p := (1+4*178667, 19, 72)) (by decide))

theorem good_178687 : Good 43 72 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece178687.idx i q h) OneFamilyPaperPiece178687.walk_piece
    (sub_of_mem (p := (1+4*178687, 43, 72)) (by decide))

theorem good_178704 : Good 67 72 :=
  good_of_piece (fun i q h => OneFamilyPaperCanon.tabOf_paper OneFamilyPaperPiece178704.idx i q h) OneFamilyPaperPiece178704.walk_piece
    (sub_of_mem (p := (1+4*178704, 67, 72)) (by decide))

theorem good_16365 : Good 11 12 :=
  good_of_piece (fun i q h => OneFamilyPaperSourceAdapter.paperTable_inPaper i q h) OneFamilyPaperSourceAdapter.walk_11_12
    (sub_of_mem (p := (1+4*16365, 11, 12)) (by decide))

/-! ## Assembly (the landed assembly, with `Good` in place of `PaperRow`) -/

theorem good_0_2 : Good 0 2 :=
  (good_two (r := 0) (h := 2) (good_49064 : Good 0 4) (good_three (r := 2) (h := 4) (good_49005 : Good 2 12) (good_two (r := 6) (h := 12) (good_two (r := 6) (h := 24) (good_two (r := 6) (h := 48) (good_two (r := 6) (h := 96) (good_two (r := 6) (h := 192) (good_8142 : Good 6 384) (good_8162 : Good 198 384)) (good_16345 : Good 102 192)) (good_24415 : Good 54 96)) (good_two (r := 30) (h := 48) (good_two (r := 30) (h := 96) (good_32501 : Good 30 192) (good_32596 : Good 126 192)) (good_32638 : Good 78 96))) (good_33903 : Good 18 24)) (good_two (r := 10) (h := 12) (good_48966 : Good 10 24) (good_three (r := 22) (h := 24) (good_48907 : Good 22 72) (good_two (r := 46) (h := 72) (good_48865 : Good 46 144) (good_48885 : Good 118 144)) (good_48947 : Good 70 72)))))

theorem good_1_4 : Good 1 4 :=
  (good_three (r := 1) (h := 4) (good_two (r := 1) (h := 12) (good_three (r := 1) (h := 24) (good_two (r := 1) (h := 72) (good_59868 : Good 1 144) (good_59888 : Good 73 144)) (good_65350 : Good 25 72) (good_two (r := 49) (h := 72) (good_65288 : Good 49 144) (good_65308 : Good 121 144))) (good_65409 : Good 13 24)) (good_81780 : Good 5 12) (good_two (r := 9) (h := 12) (good_two (r := 9) (h := 24) (good_three (r := 9) (h := 48) (good_73509 : Good 9 144) (good_73526 : Good 57 144) (good_73546 : Good 105 144)) (good_73692 : Good 33 48)) (good_81741 : Good 21 24)))

theorem good_3_24 : Good 3 24 :=
  (good_two (r := 3) (h := 24) (good_89994 : Good 3 48) (good_two (r := 27) (h := 48) (good_two (r := 27) (h := 96) (good_89848 : Good 27 192) (good_two (r := 123) (h := 192) (good_89806 : Good 123 384) (good_89826 : Good 315 384))) (good_89972 : Good 75 96)))

theorem good_15_24 : Good 15 24 :=
  good_two (r := 15) (h := 24)
    (good_two (r := 15) (h := 48)
      (good_two (r := 15) (h := 96)
        (good_110621 : Good 15 192)
        (good_two (r := 111) (h := 192)
          (good_90069 : Good 111 384)
          (good_90089 : Good 303 384)))
      (good_two (r := 63) (h := 96)
        (good_114614 : Good 63 192)
        (good_114634 : Good 159 192)))
    (good_two (r := 39) (h := 48)
      (good_two (r := 39) (h := 96)
        (good_two (r := 39) (h := 192)
          (good_136795 : Good 39 384)
          (good_136815 : Good 231 384))
        (good_138163 : Good 135 192))
      (good_138205 : Good 87 96))

theorem good_7_12 : Good 7 12 :=
  good_two (r := 7) (h := 12)
    (good_three (r := 7) (h := 24)
      (good_163487 : Good 7 72)
      (good_two (r := 31) (h := 72)
        (good_two (r := 31) (h := 144)
          (good_139050 : Good 31 288)
          (good_139070 : Good 175 288))
        (good_139238 : Good 103 144))
      (good_two (r := 55) (h := 72)
        (good_163445 : Good 55 144)
        (good_two (r := 127) (h := 144)
          (good_163403 : Good 127 288)
          (good_163423 : Good 271 288))))
    (good_three (r := 19) (h := 24)
      (good_178667 : Good 19 72)
      (good_178687 : Good 43 72)
      (good_178704 : Good 67 72))

/-- The whole residue tree (the top splits of `OneFamilyReduction.root_row`). -/
theorem good_root : Good 0 1 :=
  good_two (r := 0) (h := 1) good_0_2
    (good_two (r := 1) (h := 2) good_1_4
      (good_three (r := 3) (h := 4)
        (good_two (r := 3) (h := 12) good_3_24 good_15_24) good_7_12 good_16365))

/-- Every hard start lies on an actual row that passes the landed leaf check. -/
theorem hard_cover (n : ℕ) (hn : n % 4 = 3) :
    ∃ e ∈ rows, ∃ j', n = 4*(e.2.1+e.2.2*j')+3 ∧ LeafSound e := by
  obtain ⟨e, he, j', hj, hs⟩ := good_root (n/4)
  exact ⟨e, he, j', by omega, hs⟩

/-! ## Liveness, retained sources and the retained-source set `SStar` -/

/-- The exact survival test of `TriplingMersenneSupport.S` at `n`: no positive `T^j n < n` for
`j ≤ bit_length n` (`Nat.size`). -/
def live (n : ℕ) : Prop := TriplingOneFamilySparseRequests.drops n (Nat.size n) n = false

/-- `Keep y`: `y` is even, or a ternary unit, or some actual row ends at `y` (`y = b + d t`) from a live
start `x = start e + stride e * t` with `2x ≤ 3y+1`. -/
def Keep (y : ℕ) : Prop :=
  y % 2 = 0 ∨ y % 3 ≠ 0 ∨
    ∃ e ∈ rows, ∃ b d, term e = some (b, d) ∧ ∃ t, b + d * t = y ∧
      live (start e + stride e * t) ∧ 2 * (start e + stride e * t) ≤ 3 * y + 1

/-- **S\***: the parents of ORIGINAL paper request occurrences (`TriplingMersenneSupport.paperRequests`)
whose actual source is both live and retained (`Keep`). -/
def SStar (c : ℕ) : Prop :=
  ∃ q ∈ TriplingMersenneSupport.paperRequests, ∃ t, 0 < q.parentStride ∧
    TriplingOneFamilySparseRequests.parent q t = c ∧ c % 144 = 10 ∧
    live (TriplingOneFamilySparseRequests.source q t) ∧
    Keep (TriplingOneFamilySparseRequests.source q t)

/-- `SStar` is contained in the paper's sparse set `S`. -/
theorem sStar_sub_S {c : ℕ} (h : SStar c) : TriplingMersenneSupport.S c := by
  obtain ⟨q, mem, t, stride, eq, prof, lv, _⟩ := h
  exact TriplingOneFamilySparseRequests.sparse_iff.mpr ⟨q, mem, t, stride, eq, prof, lv⟩

theorem sStar_pos {c : ℕ} (h : SStar c) : 0 < c := by
  obtain ⟨_, _, _, _, _, prof, _⟩ := h
  omega

/-- Both arms of the gate at `c` pay forward at the original price `K = 196609`: some positive forward
shortcut iterates `u` of `c` and `v` of `9c-1` have `K u ≤ c` and `K v ≤ c`. -/
def ForwardPaid (c : ℕ) : Prop :=
  ∃ i j, 0 < shortcutStep^[i] c ∧ 196609 * shortcutStep^[i] c ≤ c ∧
    0 < shortcutStep^[j] (9*c-1) ∧ 196609 * shortcutStep^[j] (9*c-1) ≤ c

/-- An ordinary meeting of the forward shortcut orbits of `c` and `9c-1` (different clocks allowed). -/
def Meet (c : ℕ) : Prop := ∃ a b, shortcutStep^[a] c = shortcutStep^[b] (9*c-1)

/-! ## Arithmetic of the shortcut -/

theorem step_eq (x : ℕ) : shortcutStep x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := by
  unfold shortcutStep
  by_cases h : x % 2 = 0
  · rw [if_pos (Nat.even_iff.mpr h), if_pos h]
  · rw [if_neg (fun e => h (Nat.even_iff.mp e)), if_neg h]

theorem step_odd {x : ℕ} (hx : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  rw [step_eq, if_neg (by omega)]

/-- The shortcut preserves ternary units. -/
theorem step_unit {x : ℕ} (hx : x % 3 ≠ 0) : shortcutStep x % 3 ≠ 0 := by
  rw [step_eq]
  split <;> omega

theorem iterate_unit {x : ℕ} (hx : x % 3 ≠ 0) : ∀ i, shortcutStep^[i] x % 3 ≠ 0
  | 0 => hx
  | i+1 => by
    rw [Function.iterate_succ_apply']
    exact step_unit (iterate_unit hx i)

theorem base_step_eq (x : ℕ) : OneFamilySparseBaseStandalone.step x = shortcutStep x := by
  unfold OneFamilySparseBaseStandalone.step
  rw [step_eq]
  by_cases h : x % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    omega

theorem base_drops_eq (n : ℕ) : ∀ f x, OneFamilySparseBaseStandalone.drops n f x =
    TriplingOneFamilySparseRequests.drops n f x
  | 0, _ => rfl
  | f+1, x => by
    simp only [OneFamilySparseBaseStandalone.drops, TriplingOneFamilySparseRequests.drops,
      base_step_eq, base_drops_eq n f]

/-- A drop found from a ternary unit is a ternary unit. -/
theorem drops_unit {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    ∀ f x, x % 3 ≠ 0 → TriplingOneFamilySparseRequests.drops n f x = true →
      ∃ y, 0 < y ∧ y < n ∧ y % 3 ≠ 0 ∧ (P x ↔ P y)
  | 0, x, hx, h => by
    have h' : 0 < x ∧ x < n := by simpa [TriplingOneFamilySparseRequests.drops] using h
    exact ⟨x, h'.1, h'.2, hx, Iff.rfl⟩
  | f+1, x, hx, h => by
    simp only [TriplingOneFamilySparseRequests.drops, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨x, h.1, h.2, hx, Iff.rfl⟩
    · obtain ⟨y, py, lt, uy, lab⟩ := drops_unit hp n f _ (step_unit hx) h
      exact ⟨y, py, lt, uy, (hp x).trans lab⟩

/-- An odd start that drops reaches a smaller ternary unit: already its first step is a unit. -/
theorem odd_drop {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {n f : ℕ} (hodd : n % 2 = 1)
    (h : TriplingOneFamilySparseRequests.drops n f n = true) :
    ∃ y, 0 < y ∧ y < n ∧ y % 3 ≠ 0 ∧ (P n ↔ P y) := by
  cases f with
  | zero => simp [TriplingOneFamilySparseRequests.drops] at h
  | succ f =>
    simp only [TriplingOneFamilySparseRequests.drops, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · have u : shortcutStep n % 3 ≠ 0 := by
        rw [step_odd hodd]
        omega
      obtain ⟨y, py, lt, uy, lab⟩ := drops_unit hp n f _ u h
      exact ⟨y, py, lt, uy, (hp n).trans lab⟩

/-! ## The restricted-source induction -/

/-- **The restricted induction.** Comparisons at the unpaid parents of `SStar` make every shortcut-invariant
label constant on the retained positive integers. -/
theorem restricted {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStar c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c) :
    ∀ n, 0 < n → Keep n → (P n ↔ P 1) := by
  have L := laws_of_invariant hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro pn kn
  have unitIH : ∀ m, 0 < m → m < n → m % 3 ≠ 0 → (P m ↔ P 1) :=
    fun m pm lt um => IH m lt pm (Or.inr (Or.inl um))
  -- an odd `y` with `T y < n`: its step is a smaller unit
  have deleted : ∀ y, 0 < y → y % 2 = 1 → 3 * y + 1 < 2 * n → (P y ↔ P 1) := by
    intro y py oy lt
    have e := hp y
    rw [step_odd oy] at e
    exact e.trans (unitIH _ (by omega) (by omega) (by omega))
  rcases Nat.lt_or_ge n 2 with small | big
  · have one : n = 1 := by omega
    subst one
    exact Iff.rfl
  by_cases ev : n % 2 = 0
  · have e1 : P n ↔ P (n/2) := by
      have := L.even (n/2)
      rwa [show 2*(n/2) = n by omega] at this
    by_cases km : Keep (n/2)
    · exact e1.trans (IH (n/2) (by omega) (by omega) km)
    · have o : (n/2) % 2 = 1 := by
        by_contra h
        exact km (Or.inl (by omega))
      have t3 : (n/2) % 3 = 0 := by
        by_contra h
        exact km (Or.inr (Or.inl h))
      exact e1.trans (deleted _ (by omega) o (by omega))
  by_cases m4 : n % 4 = 1
  · have e : P n ↔ P (3*(n/4)+1) := by
      have h1 := L.odd (2*(n/4))
      have h2 := L.even (3*(n/4)+1)
      rw [show 2*(2*(n/4))+1 = n by omega, show 3*(2*(n/4))+2 = 2*(3*(n/4)+1) by ring] at h1
      exact h1.trans h2
    exact e.trans (unitIH _ (by omega) (by omega) (by omega))
  have m3 : n % 4 = 3 := by omega
  have odd : n % 2 = 1 := by omega
  by_cases lv : live n
  · obtain ⟨e, he, j', hx, base, b, d, ht, pb, bs, ds, sound⟩ := hard_cover n m3
    cases j' with
    | zero =>
      -- a base point: the landed ordinary drop of the leaf
      have hb : TriplingOneFamilySparseRequests.drops n 178 n = true := by
        have h0 := base
        unfold OneFamilySparseBaseStandalone.baseOK OneFamilySparseBaseStandalone.baseFuel at h0
        rw [base_drops_eq] at h0
        rwa [show 4*e.2.1+3 = n by omega] at h0
      obtain ⟨y, py, lt, uy, lab⟩ := odd_drop hp odd hb
      exact lab.trans (unitIH y py lt uy)
    | succ t =>
      have xn : start e + stride e * t = n := by
        unfold start stride
        rw [hx]
        ring
      have calls : CallsPaper P (start e + stride e * t) := by
        rw [xn]
        unfold CallsPaper
        intro q hq t' hs
        obtain ⟨spos, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds q hq
        obtain ⟨ppos, prof, plt⟩ := hb t'
        rw [hs] at plt
        by_cases paid : ForwardPaid (TriplingOneFamilySparseRequests.parent q t')
        · -- both arms pay forward at the original price; the terminals are units below `n`
          obtain ⟨i, k, pu, ku, pv, kv⟩ := paid
          have c3 : TriplingOneFamilySparseRequests.parent q t' % 3 = 1 := by omega
          have hu := unitIH _ pu (by omega) (iterate_unit (by omega) i)
          have hv := unitIH _ pv (by omega) (iterate_unit (by omega) k)
          have lu := OneFamilyChainEndToEnd.label_iterate hp i (TriplingOneFamilySparseRequests.parent q t')
          have lw := OneFamilyChainEndToEnd.label_iterate hp k
            (9 * TriplingOneFamilySparseRequests.parent q t' - 1)
          exact (lu.trans hu).trans (lw.trans hv).symm
        · exact gates _ ⟨q, hq, t', spos, rfl, prof, by rw [hs]; exact lv, by rw [hs]; exact kn⟩ paid
      have lab := sound P L t calls
      rw [xn] at lab
      have yn : b + d * t < n := by
        rw [← xn]
        have := Nat.mul_le_mul_right t ds
        omega
      by_cases ky : Keep (b + d * t)
      · exact lab.trans (IH _ yn (by omega) ky)
      · have oy : (b + d * t) % 2 = 1 := by
          by_contra h
          exact ky (Or.inl (by omega))
        have big2 : ¬ (2 * (start e + stride e * t) ≤ 3 * (b + d * t) + 1) := fun hle =>
          ky (Or.inr (Or.inr ⟨e, he, b, d, ht, t, rfl, by rw [xn]; exact lv, hle⟩))
        rw [xn] at big2
        exact lab.trans (deleted _ (by omega) oy (by omega))
  · -- not live: a smaller unit within the bit length
    have hd : TriplingOneFamilySparseRequests.drops n (Nat.size n) n = true := by
      unfold live at lv
      simpa using lv
    obtain ⟨y, py, lt, uy, lab⟩ := odd_drop hp odd hd
    exact lab.trans (unitIH y py lt uy)

/-! ## Label constancy and the smaller-residual equivalence -/

/-- **Label constancy from the unpaid part of `SStar`.** For every shortcut-invariant `P`, the comparisons at
the parents of `SStar` that are not `ForwardPaid` make `P` constant on the positive integers. -/
theorem constant_of_sStar_unpaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStar c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  by_cases kn : Keep n
  · exact restricted hp gates n pn kn
  · have o : n % 2 = 1 := by
      by_contra h
      exact kn (Or.inl (by omega))
    have e := hp n
    rw [step_odd o] at e
    exact e.trans (restricted hp gates _ (by omega) (Or.inr (Or.inl (by omega))))

/-- **Label constancy from `SStar`.** -/
theorem constant_of_sStar {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStar c → TriplingOneFamilySparseRequests.Q P c) (n : ℕ) (pn : 0 < n) :
    P n ↔ P 1 :=
  constant_of_sStar_unpaid hp (fun c h _ => gates c h) n pn

/-- The label-constancy equivalence on `SStar`: a shortcut-invariant `P` is constant on the positive
integers iff it satisfies the comparisons at every parent of `SStar`. -/
theorem constant_iff_sStar {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔ ∀ c, SStar c → TriplingOneFamilySparseRequests.Q P c :=
  ⟨fun h c hc => (h c (sStar_pos hc)).trans (h _ (by have := sStar_pos hc; omega)).symm,
    fun g n pn => constant_of_sStar hp g n pn⟩

/-- The same equivalence with the forward-paid parents removed. -/
theorem constant_iff_sStar_unpaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔
      ∀ c, SStar c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c :=
  ⟨fun h c hc _ => (h c (sStar_pos hc)).trans (h _ (by have := sStar_pos hc; omega)).symm,
    fun g n pn => constant_of_sStar_unpaid hp g n pn⟩

theorem q_of_meet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ} (m : Meet c) :
    TriplingOneFamilySparseRequests.Q P c := by
  obtain ⟨a, b, e⟩ := m
  have e1 := OneFamilyChainEndToEnd.label_iterate hp a c
  have e2 := OneFamilyChainEndToEnd.label_iterate hp b (9*c-1)
  rw [e] at e1
  exact e1.trans e2.symm

theorem meet_of_collatz (h : ∀ n, 0 < n → ReachesOne n) {c : ℕ} (pc : 0 < c) : Meet c := by
  obtain ⟨a, ha⟩ := (reachesOne_iff_shortcut c).mp (h c pc)
  obtain ⟨b, hb⟩ := (reachesOne_iff_shortcut (9*c-1)).mp (h _ (by omega))
  exact ⟨a, b, ha.trans hb.symm⟩

theorem reachesOne_of_meet_unpaid (h : ∀ c, SStar c → ¬ ForwardPaid c → Meet c)
    (n : ℕ) (pn : 0 < n) : ReachesOne n :=
  (constant_of_sStar_unpaid OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    (fun c hc hu => q_of_meet OneFamilyChainEndToEnd.reachesOne_shortcut_invariant (h c hc hu))
    n pn).mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- **The smaller-residual equivalence.** Every positive integer reaches 1 iff, at every parent `c` of
`SStar`, the forward shortcut orbits of `c` and `9c-1` meet. -/
theorem collatz_iff_meet_sStar :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ c, SStar c → Meet c :=
  ⟨fun h c hc => meet_of_collatz h (sStar_pos hc),
    fun h => reachesOne_of_meet_unpaid (fun c hc _ => h c hc)⟩

/-- The same equivalence on `SStar` minus the forward-paid parents. -/
theorem collatz_iff_meet_sStar_unpaid :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ c, SStar c → ¬ ForwardPaid c → Meet c :=
  ⟨fun h c hc _ => meet_of_collatz h (sStar_pos hc), reachesOne_of_meet_unpaid⟩

/-- The official statement's form from the meetings on `SStar`. -/
theorem official_of_meet_sStar (h : ∀ c, SStar c → Meet c) (n : ℕ) (hn : n > 0) :
    ∃ m, collatzStep^[m] n = 1 :=
  collatz_iff_meet_sStar.mpr h n hn

#print axioms pieceRows_eq
#print axioms good_root
#print axioms sStar_sub_S
#print axioms restricted
#print axioms constant_of_sStar_unpaid
#print axioms constant_of_sStar
#print axioms constant_iff_sStar
#print axioms constant_iff_sStar_unpaid
#print axioms collatz_iff_meet_sStar
#print axioms collatz_iff_meet_sStar_unpaid
#print axioms official_of_meet_sStar

end CollatzConjecture.OneFamilyRetainedSource
