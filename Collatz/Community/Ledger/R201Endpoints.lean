import Collatz.Community.Ledger.R201EndpointsMerged01_02
import Collatz.Community.Ledger.R201EndpointsMerged03_04
import Collatz.Community.Ledger.R201EndpointsMerged05_06
import Collatz.Community.Ledger.R201EndpointsMerged07_08
import Collatz.Community.Ledger.R201EndpointsMerged09_10
-- R=201 mod512 forest assembly (part lean-2147063d1c54; payload
-- n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method). Verification/formalization only, not a new mechanism.
-- No callback discharged by these files alone; deusalter
-- lean-55665fb21bb7 / kelvinleung lean-5e87057a20e0 not duplicated.
-- Efficiency: endpoint-label (imgBits) checker; stored endpoints
-- in R201Endpoints01..10, per-hop d<=26 img steps in kernel decide
-- instead of two runFull128 over sub f r p (avg ~85 fsteps each).

namespace R201Forest

/-- All 2590 stored helper endpoint pairs. -/
def endsTree : ETree :=
  ETree.node 2590
    (ETree.node 2072
      (ETree.node 1036
        (ETree.node 518 endsTree01 endsTree02)
        (ETree.node 518 endsTree03 endsTree04))
      (ETree.node 1036
        (ETree.node 518 endsTree05 endsTree06)
        (ETree.node 518 endsTree07 endsTree08)))
    (ETree.node 518 endsTree09 endsTree10)

theorem endsTree_wf : ETree.WF endsTree :=
  ETree.WF.node rfl
    (ETree.WF.node rfl
      (ETree.WF.node rfl
        (ETree.WF.node rfl endsTree01_wf endsTree02_wf)
        (ETree.WF.node rfl endsTree03_wf endsTree04_wf))
      (ETree.WF.node rfl
        (ETree.WF.node rfl endsTree05_wf endsTree06_wf)
        (ETree.WF.node rfl endsTree07_wf endsTree08_wf)))
    (ETree.WF.node rfl endsTree09_wf endsTree10_wf)

theorem helpers_segments :
    (helpers.take 259) ++ ((helpers.drop 259).take 259) ++ ((helpers.drop 518).take 259) ++ ((helpers.drop 777).take 259) ++ ((helpers.drop 1036).take 259) ++ ((helpers.drop 1295).take 259) ++ ((helpers.drop 1554).take 259) ++ ((helpers.drop 1813).take 259) ++ ((helpers.drop 2072).take 259) ++ ((helpers.drop 2331).take 259) = helpers := by
  decide +kernel

theorem endsTree_flatten :
    endsTree.flatten =
      helpers.map (fun f => (runFull 128 f, runFull 128 (up f))) := by
  have hseg := congrArg
    (fun l => l.map (fun f => (runFull 128 f, runFull 128 (up f))))
    helpers_segments
  simp only [List.map_append] at hseg
  unfold endsTree
  simp only [ETree.flatten, endsTree01_flatten, endsTree02_flatten, endsTree03_flatten, endsTree04_flatten, endsTree05_flatten, endsTree06_flatten, endsTree07_flatten, endsTree08_flatten, endsTree09_flatten, endsTree10_flatten]
  rw [← hseg]
  simp [List.append_assoc]

theorem endsTree_slopes :
    (endsTree.flatten.all fun e =>
      decide (e.1.2 % 2 = 1 ∧ e.2.2 % 2 = 1)) = true := by
  unfold endsTree
  simp only [ETree.flatten, List.all_append, Bool.and_eq_true,
    endsTree01_slopes, endsTree02_slopes, endsTree03_slopes, endsTree04_slopes, endsTree05_slopes, endsTree06_slopes, endsTree07_slopes, endsTree08_slopes, endsTree09_slopes, endsTree10_slopes, and_self]

theorem endsTree_size : endsTree.size = 2590 := rfl

/-- Stored endpoint pair for signed hop `j`. -/
def endsAt (j : Int) : Form × Form :=
  endsTree.get (j.natAbs - 1)

theorem endsAt_eq {j : Int} (h1 : 1 ≤ j.natAbs) (h2 : j.natAbs ≤ 2590) :
    endsAt j =
      (runFull 128 (helperAt helpers j),
        runFull 128 (up (helperAt helpers j))) := by
  unfold endsAt helperAt
  rw [ETree.get_eq_getD_flatten endsTree_wf _
      (by rw [endsTree_size]; omega), endsTree_flatten]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [helpers_length]; omega),
    List.getElem_map]
  rw [Option.getD_some, List.getElem_eq_getD]

theorem endsAt_slope_odd {j : Int} (h1 : 1 ≤ j.natAbs)
    (h2 : j.natAbs ≤ 2590) :
    (endsAt j).1.2 % 2 = 1 ∧ (endsAt j).2.2 % 2 = 1 := by
  have hmem : endsAt j ∈ endsTree.flatten := by
    unfold endsAt
    rw [ETree.get_eq_getD_flatten endsTree_wf _
        (by rw [endsTree_size]; omega),
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by
        rw [← ETree.size_eq_flatten_length endsTree_wf, endsTree_size]
        omega)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp endsTree_slopes _ hmem
  simpa using h

/-- Contact checker for one leaf path over endpoint labels. -/
def chainCheckImg : Form -> Nat -> Nat -> List Int -> Bool
  | cur, r, d, [] => imgBits d r baseB.2 == cur
  | cur, r, d, j :: js =>
      let e := endsAt j
      let a := imgBits d r e.1
      let b := imgBits d r e.2
      (if j < 0 then b == cur else a == cur) &&
        chainCheckImg (if j < 0 then a else b) r d js

def leafCheckImg (leaf : Nat × Nat × List Int) : Bool :=
  chainCheckImg (imgBits (Nat.log2 leaf.2.1) leaf.1 baseB.1)
    leaf.1 (Nat.log2 leaf.2.1) leaf.2.2

theorem eval_endpoint {f : Form} {r d w : Nat} (hr : r < 2 ^ d)
    (hodd : (runFull 128 f).2 % 2 = 1) :
    ∃ n, eval (imgBits d r (runFull 128 f)) w =
      iter n (eval f (r + 2 ^ d * w)) := by
  obtain ⟨n, hn⟩ := iter_runFull 128 f (r + 2 ^ d * w)
  refine ⟨d + n, ?_⟩
  rw [eval_imgBits d r w hr hodd, ← hn, iter_add]

theorem eval_endpoint_up {f : Form} {r d w : Nat} (hr : r < 2 ^ d)
    (hpos : 0 < f.1) (hodd : (runFull 128 (up f)).2 % 2 = 1) :
    ∃ n, eval (imgBits d r (runFull 128 (up f))) w =
      iter n (9 * eval f (r + 2 ^ d * w) - 1) := by
  obtain ⟨n, hn⟩ := iter_runFull 128 (up f) (r + 2 ^ d * w)
  refine ⟨d + n, ?_⟩
  rw [eval_imgBits d r w hr hodd, ← hn, iter_add, eval_up hpos]

theorem chain_sound_img {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (hok : ∀ f ∈ helpers, HelperOK f) :
    ∀ (path : List Int) (cur : Form) (r d w : Nat), r < 2 ^ d ->
      (∀ j ∈ path, 1 ≤ j.natAbs ∧ j.natAbs ≤ 2590) ->
      chainCheckImg cur r d path = true ->
      PathAbs V (W (r + 2 ^ d * w)) (eval cur w)
        (9 * B (r + 2 ^ d * w) - 1)
  | [], cur, r, d, w, hr, _hshape, hcheck => by
      have hform : imgBits d r baseB.2 = cur := by
        simpa [chainCheckImg] using hcheck
      obtain ⟨n, hn⟩ := eval_endpoint_up (f := Bform) hr
        (by unfold Bform; omega)
        (by have hodd := baseB_slope_odd.2; rw [baseB_eq] at hodd; exact hodd)
      rw [baseB_eq] at hform
      have hcur : eval cur w = iter n (9 * B (r + 2 ^ d * w) - 1) := by
        rw [← hform, hn]
        rfl
      rw [hcur]
      exact pathAbs_symm (pathAbs_iter n _)
  | j :: js, cur, r, d, w, hr, hshape, hcheck => by
      have hj := hshape j (List.Mem.head js)
      have hf : helperAt helpers j ∈ helpers :=
        helperAt_mem hj.1 hj.2
      have ok := hok _ hf
      have hcompare : PathAbs V (W (r + 2 ^ d * w))
          (eval (helperAt helpers j) (r + 2 ^ d * w))
          (9 * eval (helperAt helpers j) (r + 2 ^ d * w) - 1) :=
        pathAbs_compare (eval_pos ok _) (eval_res9 ok _)
          (hadm _ hf _)
      have hrest : ∀ cur' : Form,
          chainCheckImg cur' r d js = true ->
          PathAbs V (W (r + 2 ^ d * w)) (eval cur' w)
            (9 * B (r + 2 ^ d * w) - 1) :=
        fun cur' hc => chain_sound_img hadm hok js cur' r d w hr
          (fun j' hj' => hshape j' (List.Mem.tail j hj')) hc
      have hodd := endsAt_slope_odd hj.1 hj.2
      rw [endsAt_eq hj.1 hj.2] at hodd
      obtain ⟨na, hna⟩ := eval_endpoint hr hodd.1
      obtain ⟨nb, hnb⟩ := eval_endpoint_up hr ok.pos hodd.2
      by_cases hneg : j < 0
      · have hcheck' :
            (imgBits d r (endsAt j).2 == cur) = true ∧
            chainCheckImg (imgBits d r (endsAt j).1) r d js = true := by
          simpa [chainCheckImg, hneg, Bool.and_eq_true] using hcheck
        obtain ⟨hb, hchain⟩ := hcheck'
        have hbform : imgBits d r (endsAt j).2 = cur := by simpa using hb
        rw [endsAt_eq hj.1 hj.2] at hbform hchain
        have hcur : eval cur w =
            iter nb (9 * eval (helperAt helpers j) (r + 2 ^ d * w) - 1) := by
          rw [← hbform]; exact hnb
        rw [hcur]
        exact pathAbs_trans (pathAbs_symm (pathAbs_iter nb _))
          (pathAbs_trans (pathAbs_symm hcompare)
            (pathAbs_trans (by
                have hiter := pathAbs_iter (V := V)
                  (budget := W (r + 2 ^ d * w)) na
                  (eval (helperAt helpers j) (r + 2 ^ d * w))
                rw [← hna] at hiter
                exact hiter)
              (hrest _ hchain)))
      · have hcheck' :
            (imgBits d r (endsAt j).1 == cur) = true ∧
            chainCheckImg (imgBits d r (endsAt j).2) r d js = true := by
          simpa [chainCheckImg, hneg, Bool.and_eq_true] using hcheck
        obtain ⟨ha, hchain⟩ := hcheck'
        have haform : imgBits d r (endsAt j).1 = cur := by simpa using ha
        rw [endsAt_eq hj.1 hj.2] at haform hchain
        have hcur : eval cur w =
            iter na (eval (helperAt helpers j) (r + 2 ^ d * w)) := by
          rw [← haform]; exact hna
        rw [hcur]
        exact pathAbs_trans (pathAbs_symm (pathAbs_iter na _))
          (pathAbs_trans hcompare
            (pathAbs_trans (by
                have hiter := pathAbs_iter (V := V)
                  (budget := W (r + 2 ^ d * w)) nb
                  (9 * eval (helperAt helpers j) (r + 2 ^ d * w) - 1)
                rw [← hnb] at hiter
                exact hiter)
              (hrest _ hchain)))

theorem leaf_sound_img {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (hok : ∀ f ∈ helpers, HelperOK f)
    {r p : Nat} {path : List Int}
    (hcheck : leafCheckImg (r, p, path) = true)
    (hshape : ∀ j ∈ path, 1 ≤ j.natAbs ∧ j.natAbs ≤ 2590)
    (hr : r < p) (hp : p = 2 ^ Nat.log2 p) (w : Nat) :
    PathAbs V (W (r + p * w)) (B (r + p * w))
      (9 * B (r + p * w) - 1) := by
  have hr' : r < 2 ^ Nat.log2 p := by rw [← hp]; exact hr
  obtain ⟨n, hn⟩ := eval_endpoint (f := Bform) (w := w) hr'
    (by have hodd := baseB_slope_odd.1; rw [baseB_eq] at hodd; exact hodd)
  have hfirst : PathAbs V (W (r + 2 ^ Nat.log2 p * w))
      (B (r + 2 ^ Nat.log2 p * w))
      (eval (imgBits (Nat.log2 p) r baseB.1) w) := by
    have hbase : baseB.1 = runFull 128 Bform := by rw [baseB_eq]
    rw [hbase, hn]
    exact pathAbs_iter n _
  have h := pathAbs_trans hfirst
    (chain_sound_img hadm hok path
      (imgBits (Nat.log2 p) r baseB.1) r (Nat.log2 p) w hr' hshape hcheck)
  rwa [← hp] at h

#print axioms endsTree_flatten
#print axioms chain_sound_img
#print axioms leaf_sound_img
end R201Forest
