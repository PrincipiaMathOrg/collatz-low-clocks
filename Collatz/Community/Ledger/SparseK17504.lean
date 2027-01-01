import Collatz.Community.Ledger.ReturnBranch17504

/-! The sparse test at the row-17504 parent K r is exactly the survival of Y.

A gcd screen over every row of the packed paper table shows that only rows
0 and 17504 have a parent on the progression K r. Row 0 has source 4K-1, and
it always drops at clock 16 (to T X). So
`S (K r) ↔ drops (Y r) (size (Y r)) (Y r) = false` (`sparse_K_iff`). With
`ReturnBranch17504.return_iff`, for a component minimum X:
`S (K r) ↔ ¬ Ret r` (`sparse_iff_no_return`). At r = 9, K is not sparse
(`not_sparse_K9`). -/

namespace CollatzConjecture.SparseK17504
open TriplingPaperOccupancyCensus
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum ActualSparseIncidence
open TriplingSparseRankedPivots (SparsePivot)
open BoundedPivotWitnesses RedirectedPivotSelection
open BoundaryFirst (X M)
open BoundaryIncidence (C)
open AlternateSupportRow17504 (qR Y K row17504)
open ReturnBranch17504 (Ret)

private theorem necessary {a b c d k q : ℕ} (e : a+b*k=c+d*q) :
    a%Nat.gcd b d=c%Nat.gcd b d := by
  let g := Nat.gcd b d
  have z : b*k%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have w : d*q%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have h := congrArg (fun x => x%g) e
  rwa [Nat.add_mod, Nat.add_mod c, z,w,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod] at h

def rowZero : RequestRay := ⟨615,576,154,144⟩

theorem K_ray (r : ℕ) : K r = 128297798944346630324908600839106798618 +
    344924929349575916216734437462132129792 * r := by
  rw [AlternateSupportRow17504.K_val]; rfl

/-- Gcd screen of one paper row against the progression K r. -/
def screenK (row : RequestRay) : Bool :=
  let g := Nat.gcd row.parentStride 344924929349575916216734437462132129792
  decide (row.parentBase%g = 128297798944346630324908600839106798618%g →
    row=rowZero ∨ row=row17504)

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all screenK
def passGroup (g : List PackedChunk) := g.all chunkPass

private theorem prepend {p : PackedChunk} {ps : List PackedChunk}
    (ok : chunkPass p = true) (tail : passGroup ps = true) : passGroup (p::ps)=true :=
  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
private theorem rows00 : passGroup numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows01 : passGroup numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows02 : passGroup numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows03 : passGroup numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows04 : passGroup numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows05 : passGroup numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows06 : passGroup numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows07 : passGroup numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows09 : passGroup numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows10 : passGroup numericGroup10 = true := by
  unfold numericGroup10
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows11 : passGroup numericGroup11 = true := by
  unfold numericGroup11
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows12 : passGroup numericGroup12 = true := by
  unfold numericGroup12
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows13 : passGroup numericGroup13 = true := by
  unfold numericGroup13
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows14 : passGroup numericGroup14 = true := by
  unfold numericGroup14
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows15 : passGroup numericGroup15 = true := by
  unfold numericGroup15
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows16 : passGroup numericGroup16 = true := by
  unfold numericGroup16
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows17 : passGroup numericGroup17 = true := by
  unfold numericGroup17
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows18 : passGroup numericGroup18 = true := by
  unfold numericGroup18
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem join (gg : List (List PackedChunk)) :
    (gg.flatten.flatMap readChunk).all screenK = gg.all passGroup := by
  induction gg with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,
      List.all_cons,ih,passGroup,List.all_flatMap]
    rfl

private theorem whole_cons (g : List PackedChunk) (gs : List (List PackedChunk))
    (head : passGroup g = true) (tail : gs.all passGroup = true) :
    (g::gs).all passGroup = true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

private theorem all_groups : verifiedPackedGroups.all passGroup = true := by
  unfold verifiedPackedGroups
  refine whole_cons numericGroup00 _ rows00 ?_
  refine whole_cons numericGroup01 _ rows01 ?_
  refine whole_cons numericGroup02 _ rows02 ?_
  refine whole_cons numericGroup03 _ rows03 ?_
  refine whole_cons numericGroup04 _ rows04 ?_
  refine whole_cons numericGroup05 _ rows05 ?_
  refine whole_cons numericGroup06 _ rows06 ?_
  refine whole_cons numericGroup07 _ rows07 ?_
  refine whole_cons numericGroup08 _ rows08 ?_
  refine whole_cons numericGroup09 _ rows09 ?_
  refine whole_cons numericGroup10 _ rows10 ?_
  refine whole_cons numericGroup11 _ rows11 ?_
  refine whole_cons numericGroup12 _ rows12 ?_
  refine whole_cons numericGroup13 _ rows13 ?_
  refine whole_cons numericGroup14 _ rows14 ?_
  refine whole_cons numericGroup15 _ rows15 ?_
  refine whole_cons numericGroup16 _ rows16 ?_
  refine whole_cons numericGroup17 _ rows17 ?_
  refine whole_cons numericGroup18 _ rows18 ?_
  rfl

/-- Every actual paper row passes the screen for price K r. -/
private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk))
    (heads : xs.all screenK = true) (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all screenK = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem all_screenK : paperRequests.all screenK = true :=
  (congrArg (fun xs : List RequestRay => xs.all screenK) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)

/-- Only rows 0 and 17504 have a parent on the progression K r. -/
theorem rows_K {row : RequestRay} (mem : row ∈ paperRequests) {t r : ℕ}
    (par : parent row t = K r) : row = rowZero ∨ row = row17504 := by
  have h := List.all_eq_true.mp all_screenK row mem
  unfold screenK at h
  rw [K_ray] at par
  unfold parent at par
  exact (of_decide_eq_true h) (necessary par)

/-- Row 0 at K: its source 4K-1 reaches T X < 4K-1 at clock 16. -/
theorem row0_drops (r : ℕ) :
    drops (4*K r-1) (Nat.size (4*K r-1)) (4*K r-1) = true := by
  have hx : 32768 < X (qR r) := by
    rw [AlternateSupportRow17504.X_val]; simp only [AlternateSupportRow17504.aval]; omega
  have keq := AlternateSupportRow17504.K_eq r
  have Kpos : 0 < K r := by omega
  have e : shortcutStep^[16] (4*K r-1) = shortcutStep (X (qR r)) := by
    show shortcutStep^[14+2] (4*K r-1) = _
    rw [Function.iterate_add_apply shortcutStep 14 2, upper_rep Kpos,
      AlternateSupportRow17504.upper_meet]
  have step : 0 < shortcutStep (X (qR r)) ∧ shortcutStep (X (qR r)) ≤ 2 * X (qR r) := by
    unfold shortcutStep; split <;> omega
  have p15 : (2:ℕ)^15 = 32768 := by norm_num
  have sz : 16 ≤ Nat.size (4*K r-1) := Nat.lt_size.mpr (by rw [p15]; omega)
  exact ReturnBranch17504.drops_of_clock _ _ 16 sz (by rw [e]; omega) (by rw [e]; omega)

/-- **The sparse test at K is exactly the survival of Y.** -/
theorem sparse_K_iff (r : ℕ) :
    S (K r) ↔ drops (Y r) (Nat.size (Y r)) (Y r) = false := by
  constructor
  · intro h
    have h' : sparse Nat.size paperRequests (K r) = true := h
    obtain ⟨row, mem, t, _, par, _, surv⟩ := sparse_iff.mp h'
    rcases rows_K mem par with rfl | rfl
    · have e : source rowZero t = 4*K r-1 := by
        simp only [source, parent, rowZero] at par ⊢; omega
      rw [e, row0_drops] at surv
      exact absurd surv (by decide)
    · have e : source row17504 t = Y r := by
        simp only [AlternateSupportRow17504.K, AlternateSupportRow17504.Y, source, parent,
          row17504] at par ⊢
        omega
      rwa [e] at surv
  · intro hd
    obtain ⟨stride, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds _
      AlternateSupportRow17504.row17504_mem
    obtain ⟨_, prof, _⟩ := hb (AlternateSupportRow17504.tR r)
    exact sparse_of_request (fuel := Nat.size) AlternateSupportRow17504.row17504_mem
      stride prof hd

/-- For a component minimum X: K is sparse iff X has no return. -/
theorem sparse_iff_no_return (r : ℕ) (hX : ComponentMin (X (qR r))) :
    S (K r) ↔ ¬ Ret r := by
  rw [sparse_K_iff, ReturnBranch17504.return_iff r hX, Bool.not_eq_true]

/-- At r = 9 the parent K is not sparse. -/
theorem not_sparse_K9 : ¬ S (K 9) := by
  rw [sparse_K_iff, ReturnBranch17504.return_drops 9 ReturnBranch17504.return9]
  decide

/-- With K sparse, every exception at C(qR r) has pivot price at most K r. -/
theorem selection_le_K_of_sparse (r : ℕ) (hK : S (K r))
    {n : ℕ} (p : Fin n → ℕ) (ord : StrictMono p) (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      ∀ j, 4 * TriplingRankedPivotCore.B (p (σ j)) ≤ m j → c j = C (qR r) →
        TriplingRankedPivotCore.B (p (σ j)) ≤ K r :=
  ReturnBranch17504.selection_le_K r ((sparse_K_iff r).mp hK) p ord hp

#print axioms sparse_K_iff
#print axioms sparse_iff_no_return
#print axioms not_sparse_K9
#print axioms selection_le_K_of_sparse

end CollatzConjecture.SparseK17504
