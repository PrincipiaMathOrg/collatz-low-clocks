import Collatz.Community.Ledger.BoundaryIncidence
import Collatz.Community.Ledger.GroundedPivotSelection

/-! The price A is exclusive to X on q % 128 = 34 (n-39ab0abe19), checked by a
gcd screen over every row of the actual packed paper table: only rows 0, 9169
and 11230 can hit A(34+128 s), and the issuers of rows 0 and 11230 drop. -/

namespace CollatzConjecture.AlternateSupportScreenA
open TriplingPaperOccupancyCensus
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open BoundaryFirst (X M)
open BoundaryIncidence (C A B)
open ActualSparseIncidence OneFamilyComponentMinimum

def aval (p : ℕ × ℕ) (q : ℕ) : ℕ := p.1 + p.2 * q

def astep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2) else ((3 * p.1 + 1) / 2, 3 * (p.2 / 2))

theorem astep_value (p : ℕ × ℕ) (q : ℕ) (even : 2 ∣ p.2) :
    shortcutStep (aval p q) = aval (astep p) q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨d, hd⟩ := even
  change b = 2 * d at hd
  subst b
  simp only [astep, aval, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_assoc]
  split <;> simp only [Nat.mul_assoc]
  · rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  · rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega

theorem aiterate (p : ℕ × ℕ) (q i n : ℕ) (hi : i ≤ n)
    (even : ∀ j : Fin n, 2 ∣ (astep^[j.val] p).2) :
    shortcutStep^[i] (aval p q) = aval (astep^[i] p) q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact astep_value _ _ (even ⟨i, hi⟩)

/-- Evaluate n affine steps from a checked endpoint. -/
theorem iter_eval (p e : ℕ × ℕ) (q n : ℕ)
    (even : ∀ j : Fin n, 2 ∣ (astep^[j.val] p).2) (h : astep^[n] p = e) :
    shortcutStep^[n] (aval p q) = aval e q := by
  rw [aiterate p q n n le_rfl even, h]

theorem one_eval (p e : ℕ × ℕ) (q : ℕ) (even : 2 ∣ p.2) (h : astep p = e) :
    shortcutStep (aval p q) = aval e q := by
  rw [astep_value p q even, h]


private theorem necessary {a b c d k q : ℕ} (e : a+b*k=c+d*q) :
    a%Nat.gcd b d=c%Nat.gcd b d := by
  let g := Nat.gcd b d
  have z : b*k%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have w : d*q%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have h := congrArg (fun x => x%g) e
  rwa [Nat.add_mod, Nat.add_mod c, z,w,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod] at h

/-! ### The price A is exclusive to X when q % 128 = 34 -/

def rowZero : RequestRay := ⟨615,576,154,144⟩
def rowA : RequestRay := ⟨525403,497664,1532075914,1451188224⟩
def row11230 : RequestRay := ⟨803007,497664,102784906,63700992⟩

/-- Gcd screen of one paper row against the progression A(34+128 s). -/
def screenA (r : RequestRay) : Bool :=
  let g := Nat.gcd r.parentStride 185752092672
  decide (r.parentBase%g = 50872475530%g → r=rowZero ∨ r=rowA ∨ r=row11230)

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all screenA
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
    (gg.flatten.flatMap readChunk).all screenA = gg.all passGroup := by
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

/-- Every actual paper row passes the screen for price A(34+128 s). -/
private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk))
    (heads : xs.all screenA = true) (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all screenA = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem all_screen : paperRequests.all screenA = true :=
  (congrArg (fun xs : List RequestRay => xs.all screenA) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)

/-- The only possible issuers of A(34+128 s). -/
theorem sourcesA {s x : ℕ} (rq : Request x (A (34+128*s))) :
    x = 203489902119+743008370688*s ∨ x = X (34+128*s) ∨
      x = 397441215+1451188224*s := by
  obtain ⟨r,mem,k,src,par⟩ := rq
  have eq : A (34+128*s) = 50872475530+185752092672*s := by unfold A; omega
  rw [eq] at par
  have h := List.all_eq_true.mp all_screen r mem
  unfold screenA at h
  unfold parent at par
  rcases (of_decide_eq_true h) (necessary par) with rfl | rfl | rfl <;>
    simp only [source,rowZero,rowA,row11230,X] at * <;> omega

theorem drop_rowZero (s : ℕ) :
    shortcutStep^[8] (203489902119+743008370688*s) = 193156430528+705277476864*s := by
  exact iter_eval (203489902119,743008370688) (193156430528,705277476864) s 8
    (by decide +kernel) (by decide +kernel)

theorem drop_row11230 (s : ℕ) :
    shortcutStep^[12] (397441215+1451188224*s) = 212207993+774840978*s := by
  exact iter_eval (397441215,1451188224) (212207993,774840978) s 12
    (by decide +kernel) (by decide +kernel)

/-- **A is exclusive to X**: on q % 128 = 34 the only component minimum
issuing the price A q is X q. -/
theorem exclusiveA {q x : ℕ} (h : q%128=34) (rq : Request x (A q))
    (mn : ComponentMin x) : x = X q := by
  have e : q = 34+128*(q/128) := by omega
  generalize q/128 = s at e
  subst q
  rcases sourcesA rq with rfl | rfl | rfl
  · have le := mn (193156430528+705277476864*s) (by omega) ⟨8,0,drop_rowZero s⟩
    omega
  · rfl
  · have le := mn (212207993+774840978*s) (by omega) ⟨12,0,drop_row11230 s⟩
    omega

#print axioms exclusiveA

/-- In the project's selection vocabulary: if X q issues A q, the price A q
is exclusive to X q (`GroundedPivotSelection.Exclusive`). -/
theorem exclusive_X {q : ℕ} (h : q%128=34)
    (ix : RedirectedPivotSelection.Issuer (X q) (A q)) :
    GroundedPivotSelection.Exclusive (X q) (A q) :=
  ⟨ix, fun _ iz => exclusiveA h iz.2.2.1 iz.2.1⟩

#print axioms exclusive_X
end CollatzConjecture.AlternateSupportScreenA
