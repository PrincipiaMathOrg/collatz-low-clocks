import Mathlib
import Collatz.Community.Ledger.B17ArmPathOk
import Collatz.Community.Ledger.B17ArmRoot
import Collatz.Community.Ledger.B17ArmMatchingAffine

/-! B17 arm matching step 14 (delegate lean-514db225444d,
lean-h). Row assembly: for every table row, `n, S` with
`26 <= S`, the certificate endpoint
`(u_d(n), v_d(S))` is `Considered` by the exact C
recursion `arm_category(A, M, 11 + S)` for bounds
`(B, N) = (3111415570 + 9663676416 * r_param,
9663676416 * 2^S)`, `r_param = 230 + 256*low + 65536*n`,
and its candidate ratio is `< 4`. Hence `armBest < 4`
for every nonempty finset of candidate ratios containing
it (the `best < 4` half of the C category test; literal
`c1 <= 3` follows under the delegate's stated iff
`c1 <= 3 iff best < 4`, which is a definition-matching
statement about the C code, not proved here). -/

namespace B17ArmMatching

open B17StrataTable

theorem row_considered_candidate
    {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows)
    (n S : Nat) (hS : 26 ≤ S) :
    ∃ u w,
      Considered
        (3111415570 + 9663676416 * (230 + 256 * r.1 + 65536 * n))
        (9663676416 * 2 ^ S)
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) (11 + S) u w ∧
      candidate
        (3111415570 + 9663676416 * (230 + 256 * r.1 + 65536 * n))
        (9663676416 * 2 ^ S) u w < 4 := by
  have hb := B17StrataPackage.row_package_bounds hr hS
  have hrb := B17StrataRowBounds.row_bounds hr
  have hlen6 : r.2.2.2.1.length ≤ 6 := hrb.2.2.2.2.2.1
  have ho11 : 11 ≤ r.2.2.1 := hrb.2.2.2.1
  have hlen10 : r.2.2.2.1.length ≤ 10 := hb.2.2.1
  have hid := List.all_eq_true.mp all_rows_identified r hr
  simp only [identOk, Bool.and_eq_true, decide_eq_true_eq] at hid
  obtain ⟨⟨-, hident⟩, hback0⟩ := hid
  have hpath := pathOk_of_identPath
    (B0 := 3111415570 + 9663676416 * (230 + 256 * r.1))
    (j := r.2.1) (o := r.2.2.1) (S := S) (n := n)
    (by omega) hb.2.1 r.2.2.2.1 hident hb.2.2.2.1
    (by simp; omega)
  simp only [Nat.add_zero, Nat.sub_zero] at hpath
  have hroot := fwdPair_row_root hr n S hS
  have hB : 3111415570 + 9663676416 * (230 + 256 * r.1 + 65536 * n)
      = (3111415570 + 9663676416 * (230 + 256 * r.1))
        + 9663676416 * 65536 * n := by ring
  rw [← hB] at hpath
  have hvisited : Visited
      (3111415570 + 9663676416 * (230 + 256 * r.1 + 65536 * n))
      (9663676416 * 2 ^ S)
      (fwdPair (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) r.2.1).1
      (fwdPair (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) r.2.1).2
      r.2.2.2.1.length
      (r.2.2.2.1.foldl (fun u f => xChild u f)
        (fwdPair (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
          (4478976 * 2 ^ S) r.2.1).1)
      (backY (fwdPair
          (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
          (4478976 * 2 ^ S) r.2.1).2 r.2.2.2.1) := by
    have h := visited_path r.2.2.2.1
      (B := 3111415570 + 9663676416 * (230 + 256 * r.1 + 65536 * n))
      (N := 9663676416 * 2 ^ S)
      (a := (fwdPair
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) r.2.1).1)
      (m := (fwdPair
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) r.2.1).2)
      (d := 0)
      (u := (fwdPair
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) r.2.1).1)
      (v := (fwdPair
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) r.2.1).2)
      Visited.root (by simp; omega) (by
        rw [hroot]
        exact hpath)
    simpa using h
  have hu_end : r.2.2.2.1.foldl (fun u f => xChild u f)
        (fwdPair (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
          (4478976 * 2 ^ S) r.2.1).1
      = r.2.2.2.2
        + 2 ^ (27 - r.2.1 + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) * n := by
    rw [hroot, ← back_eq_foldl_xChild]
    show back ((fwd (1442098 + 4478976 * (230 + 256 * r.1))
          r.2.1).1
        + 2 ^ (27 - r.2.1) * 3 ^ (7 + r.2.2.1) * n) r.2.2.2.1
      = r.2.2.2.2
        + 2 ^ (27 - r.2.1 + (r.2.2.2.1.map (fun f => f + 1)).sum)
          * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) * n
    have hexact := identPath_backExact hident
    have hform : (fwd (1442098 + 4478976 * (230 + 256 * r.1))
            r.2.1).1
          + 2 ^ (27 - r.2.1) * 3 ^ (7 + r.2.2.1) * n
        = (fwd (1442098 + 4478976 * (230 + 256 * r.1)) r.2.1).1
          + 3 ^ r.2.2.2.1.length
            * (2 ^ (27 - r.2.1)
              * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)) * n := by
      have hpow := pow_add (3 : Nat) r.2.2.2.1.length
        (7 + r.2.2.1 - r.2.2.2.1.length)
      have hexp : r.2.2.2.1.length
          + (7 + r.2.2.1 - r.2.2.2.1.length) = 7 + r.2.2.1 := by
        omega
      rw [hexp] at hpow
      rw [hpow]
      ring
    rw [hform, B17StrataBackward.back_affine r.2.2.2.1 _ _ hexact,
      hback0, show 27 - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum
        = (r.2.2.2.1.map (fun f => f + 1)).sum + (27 - r.2.1) by
        omega, pow_add]
    ring
  have hw_end : backY (fwdPair
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) r.2.1).2 r.2.2.2.1
      = 2 ^ (11 + S - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) := by
    rw [hroot]
    show backY (2 ^ (11 + S - r.2.1) * 3 ^ (7 + r.2.2.1))
        r.2.2.2.1
      = 2 ^ (11 + S - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)
    rw [backY_form r.2.2.2.1 (by omega)]
  refine ⟨r.2.2.2.2
      + 2 ^ (27 - r.2.1 + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) * n,
    2 ^ (11 + S - r.2.1
        + (r.2.2.2.1.map (fun f => f + 1)).sum)
      * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length),
    ⟨r.2.1, hb.2.1, r.2.2.2.1.length, ?_⟩, ?_⟩
  · rw [hu_end, hw_end] at hvisited
    exact hvisited
  ·
    have hu : C * (r.2.2.2.2
          + 2 ^ (27 - r.2.1 + (r.2.2.2.1.map (fun f => f + 1)).sum)
            * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) * n)
        = 393218 * r.2.2.2.2
          + (393218 * 2 ^ (27 - r.2.1
              + (r.2.2.2.1.map (fun f => f + 1)).sum)
            * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)) * n := by
      unfold C
      ring
    have hv : C * (2 ^ (11 + S - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length))
        = 393218 * (2 ^ (11 + S - r.2.1
          + (r.2.2.2.1.map (fun f => f + 1)).sum)
        * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length)) := rfl
    have heq : candidate
          (3111415570 + 9663676416 * (230 + 256 * r.1 + 65536 * n))
          (9663676416 * 2 ^ S)
          (r.2.2.2.2
            + 2 ^ (27 - r.2.1 + (r.2.2.2.1.map (fun f => f + 1)).sum)
              * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length) * n)
          (2 ^ (11 + S - r.2.1
              + (r.2.2.2.1.map (fun f => f + 1)).sum)
            * 3 ^ (7 + r.2.2.1 - r.2.2.2.1.length))
        = candidateAffine r n S := by
      rw [candidate_eq_affine hu hB hv rfl]
      unfold candidateAffine
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [heq]
    exact row_candidateAffine_lt_four hr n hS

theorem row_armBest_lt_four
    {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows)
    (n S : Nat) (hS : 26 ≤ S)
    {s : Finset ℝ} (hs : s.Nonempty)
    (hmem : ∀ u w,
      Considered
        (3111415570 + 9663676416 * (230 + 256 * r.1 + 65536 * n))
        (9663676416 * 2 ^ S)
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) (11 + S) u w →
      candidate
        (3111415570 + 9663676416 * (230 + 256 * r.1 + 65536 * n))
        (9663676416 * 2 ^ S) u w ∈ s) :
    armBest s hs < 4 := by
  obtain ⟨u, w, hcons, h4⟩ := row_considered_candidate hr n S hS
  exact armBest_lt_four_of_considered hcons h4 hs (hmem u w hcons)

end B17ArmMatching
