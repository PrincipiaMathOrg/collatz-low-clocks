import Collatz.Community.Ledger.BoundedPivotWitnesses
import Collatz.Community.Ledger.TriplingPaperPackedTable

/-! Rows 22/292 of the paper table (n-70aa2fc0aa, Theorem B exception; part
lean-3cf3dba3e634). With t = 5170503+10616832q and m = 176685819+362797056q:
(a) the requests of t are exactly C and c'; (b) the only request of m is C,
by a gcd screen of all 18822 paper rows against both source progressions;
(c) five forced joins as affine orbit identities in q; (d) the Usable facts
under ComponentMin t, ComponentMin m; (e) t is not a ComponentMin on
q % 2187 ∈ {1004, 275, 1733}. -/

namespace CollatzConjecture.Rows22
open TriplingPaperOccupancyCensus
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open ActualSparseIncidence OneFamilyComponentMinimum BoundedPivotWitnesses

def t (q : ℕ) : ℕ := 5170503+10616832*q
def m (q : ℕ) : ℕ := 176685819+362797056*q
def C (q : ℕ) : ℕ := 52351354+107495424*q
def c' (q : ℕ) : ℕ := 73536058+150994944*q

/-! ### Affine orbit arithmetic -/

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

theorem iter_eval (p e : ℕ × ℕ) (q n : ℕ)
    (even : ∀ j : Fin n, 2 ∣ (astep^[j.val] p).2) (h : astep^[n] p = e) :
    shortcutStep^[n] (aval p q) = aval e q := by
  rw [aiterate p q n n le_rfl even, h]

theorem joined_trans {a b c : ℕ} (h : OneFamilyComponentMinimum.Joined a b) (k : OneFamilyComponentMinimum.Joined b c) : OneFamilyComponentMinimum.Joined a c :=
  (joined_label (joined_step a) k).mp h

theorem joined_symm {a b : ℕ} (h : OneFamilyComponentMinimum.Joined a b) : OneFamilyComponentMinimum.Joined b a := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

/-! ### (c) Forced joins -/

/-- T^7 t = T^4 C. -/
theorem join_t_C (q : ℕ) : OneFamilyComponentMinimum.Joined (t q) (C q) := by
  refine ⟨7,4,?_⟩
  change shortcutStep^[7] (aval (5170503,10616832) q) =
    shortcutStep^[4] (aval (52351354,107495424) q)
  rw [iter_eval _ (9815879,20155392) q 7 (by decide +kernel) (by decide +kernel),
    iter_eval _ (9815879,20155392) q 4 (by decide +kernel) (by decide +kernel)]

/-- T^4 m = T^7 (9C-1). -/
theorem join_m_9C (q : ℕ) : OneFamilyComponentMinimum.Joined (m q) (9*C q-1) := by
  refine ⟨4,7,?_⟩
  have e : 9*C q-1 = aval (471162185,967458816) q := by simp only [aval, C]; omega
  rw [e]
  change shortcutStep^[4] (aval (176685819,362797056) q) = _
  rw [iter_eval _ (298157321,612220032) q 4 (by decide +kernel) (by decide +kernel),
    iter_eval _ (298157321,612220032) q 7 (by decide +kernel) (by decide +kernel)]

/-- T^10 (9c'-1) = 9C-1. -/
theorem upper_c' (q : ℕ) : shortcutStep^[10] (9*c' q-1) = 9*C q-1 := by
  have e : 9*c' q-1 = aval (661824521,1358954496) q := by simp only [aval, c']; omega
  have f : 9*C q-1 = aval (471162185,967458816) q := by simp only [aval, C]; omega
  rw [e, f, iter_eval _ (471162185,967458816) q 10 (by decide +kernel) (by decide +kernel)]

/-- T^4 m = T^17 (9c'-1), i.e. T^4 m = T^7 (T^10 (9c'-1)). -/
theorem join_m_9c' (q : ℕ) : OneFamilyComponentMinimum.Joined (m q) (9*c' q-1) := by
  refine ⟨4,17,?_⟩
  have e : 9*c' q-1 = aval (661824521,1358954496) q := by simp only [aval, c']; omega
  rw [e]
  change shortcutStep^[4] (aval (176685819,362797056) q) = _
  rw [iter_eval _ (298157321,612220032) q 4 (by decide +kernel) (by decide +kernel),
    iter_eval _ (298157321,612220032) q 17 (by decide +kernel) (by decide +kernel)]

/-- T^24 c' = w = 86273+177147q. -/
theorem drop_c' (q : ℕ) : shortcutStep^[24] (c' q) = 86273+177147*q := by
  change shortcutStep^[24] (aval (73536058,150994944) q) = _
  rw [iter_eval _ (86273,177147) q 24 (by decide +kernel) (by decide +kernel)]
  rfl

theorem join_c'_w (q : ℕ) : OneFamilyComponentMinimum.Joined (c' q) (86273+177147*q) := ⟨24,0,drop_c' q⟩

/-- T^4 m = T^9 (4C-1). -/
theorem join_m_4C (q : ℕ) : OneFamilyComponentMinimum.Joined (m q) (4*C q-1) := by
  refine ⟨4,9,?_⟩
  have e : 4*C q-1 = aval (209405415,429981696) q := by simp only [aval, C]; omega
  rw [e]
  change shortcutStep^[4] (aval (176685819,362797056) q) = _
  rw [iter_eval _ (298157321,612220032) q 4 (by decide +kernel) (by decide +kernel),
    iter_eval _ (298157321,612220032) q 9 (by decide +kernel) (by decide +kernel)]

theorem forced_joins (q : ℕ) :
    OneFamilyComponentMinimum.Joined (t q) (C q) ∧ OneFamilyComponentMinimum.Joined (m q) (9*C q-1) ∧ OneFamilyComponentMinimum.Joined (m q) (9*c' q-1) ∧
      OneFamilyComponentMinimum.Joined (c' q) (86273+177147*q) ∧ OneFamilyComponentMinimum.Joined (m q) (4*C q-1) :=
  ⟨join_t_C q, join_m_9C q, join_m_9c' q, join_c'_w q, join_m_4C q⟩

/-! ### Gcd screen of every paper row against the sources t(q), m(q) -/

def row22 : RequestRay := ⟨69447,41472,703162,419904⟩
def row23 : RequestRay := ⟨69447,41472,987706,589824⟩
def row292 : RequestRay := ⟨512763,497664,151930,147456⟩

def screen (r : RequestRay) : Bool :=
  let a := Nat.gcd r.sourceStride 10616832
  let b := Nat.gcd r.sourceStride 362797056
  decide ((r.sourceBase%a = 5170503%a → r=row22 ∨ r=row23) ∧
          (r.sourceBase%b = 176685819%b → r=row292))

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all screen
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
    (gg.flatten.flatMap readChunk).all screen = gg.all passGroup := by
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

private theorem joined_rows (xs : List RequestRay) (gg : List (List PackedChunk))
    (heads : xs.all screen = true) (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all screen = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

/-- Every actual paper row passes the screen. -/
theorem all_screen : paperRequests.all screen = true :=
  (congrArg (fun xs : List RequestRay => xs.all screen) original_numeric_rows).trans
    (joined_rows initialRequests verifiedPackedGroups (by decide +kernel) all_groups)

private theorem necessary {a b c d k q : ℕ} (e : a+b*k=c+d*q) :
    a%Nat.gcd b d=c%Nat.gcd b d := by
  let g := Nat.gcd b d
  have z : b*k%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have w : d*q%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have h := congrArg (fun x => x%g) e
  rwa [Nat.add_mod, Nat.add_mod c, z,w,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod] at h

private theorem mem_chunk {α : Type} {xs : List α} {f : α → List RequestRay}
    {r : RequestRay} (i j : ℕ)
    (hit : xs[i]?.bind (fun x => (f x)[j]?) = some r) : r ∈ xs.flatMap f := by
  obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hit
  exact List.mem_flatMap.mpr ⟨x, List.mem_of_getElem? hx, List.mem_of_getElem? hr⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem hit22 : row22 ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 0 20
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem hit23 : row23 ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 0 21
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem hit292 : row292 ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 4 34
  decide +kernel

/-! ### (a), (b) Complete request lists -/

theorem request_t_C (q : ℕ) : Request (t q) (C q) :=
  ⟨row22, hit22, 123+256*q, by simp only [source,row22,t]; omega,
    by simp only [parent,row22,C]; omega⟩

theorem request_t_c' (q : ℕ) : Request (t q) (c' q) :=
  ⟨row23, hit23, 123+256*q, by simp only [source,row23,t]; omega,
    by simp only [parent,row23,c']; omega⟩

theorem request_m_C (q : ℕ) : Request (m q) (C q) :=
  ⟨row292, hit292, 354+729*q, by simp only [source,row292,m]; omega,
    by simp only [parent,row292,C]; omega⟩

/-- (a) The requests of t q are exactly C q and c' q. -/
theorem requests_t (q c : ℕ) : Request (t q) c ↔ c = C q ∨ c = c' q := by
  refine ⟨fun rq => ?_, ?_⟩
  · obtain ⟨r,mem,k,src,par⟩ := rq
    have h := List.all_eq_true.mp all_screen r mem
    unfold screen at h
    unfold source t at src
    rcases (of_decide_eq_true h).1 (necessary src) with rfl | rfl <;>
      simp only [parent,row22,row23,C,c'] at * <;> omega
  · rintro (rfl | rfl)
    · exact request_t_C q
    · exact request_t_c' q

/-- (b) The only request of m q is C q. -/
theorem requests_m (q c : ℕ) : Request (m q) c ↔ c = C q := by
  refine ⟨fun rq => ?_, ?_⟩
  · obtain ⟨r,mem,k,src,par⟩ := rq
    have h := List.all_eq_true.mp all_screen r mem
    unfold screen at h
    unfold source m at src
    obtain rfl := (of_decide_eq_true h).2 (necessary src)
    simp only [parent,row292,C] at *
    omega
  · rintro rfl
    exact request_m_C q

/-! ### (d) Usable facts -/

theorem not_twoRequests_m (q : ℕ) : ¬ TwoRequests (m q) := by
  rintro ⟨a,b,ra,rb,ne,_,_⟩
  rw [requests_m] at ra rb
  exact ne (ra.trans rb.symm)

theorem twoRequests_t (q : ℕ) : TwoRequests (t q) :=
  ⟨C q, c' q, request_t_C q, request_t_c' q, by unfold C c'; omega,
    by unfold t C; omega, by unfold t c'; omega⟩

theorem usable (q : ℕ) (ht : ComponentMin (t q)) (hm : ComponentMin (m q)) :
    Usable (m q) (C q) ∧ Usable (t q) (C q) ∧ Usable (t q) (c' q) ∧
      ¬ TwoRequests (m q) := by
  refine ⟨⟨request_m_C q, by unfold m C; omega, ?_, Or.inl ⟨?_, ?_⟩⟩,
    ⟨request_t_C q, by unfold t C; omega, ?_, Or.inr (twoRequests_t q)⟩,
    ⟨request_t_c' q, by unfold t c'; omega, ?_, Or.inr (twoRequests_t q)⟩,
    not_twoRequests_m q⟩
  · rintro ⟨_, y, py, lt, jy⟩
    have := hm y py (joined_trans (join_m_9C q) (joined_symm jy))
    omega
  · exact ⟨t q, by unfold t; omega, by unfold t m; omega, join_t_C q⟩
  · exact ⟨m q, by unfold m; omega, by omega, join_m_9C q⟩
  · rintro ⟨⟨y, py, lt, jy⟩, _⟩
    have := ht y py (joined_trans (join_t_C q) (joined_symm jy))
    omega
  · rintro ⟨_, y, py, lt, jy⟩
    have := hm y py (joined_trans (join_m_9c' q) (joined_symm jy))
    have : t q < m q := by unfold t m; omega
    omega

/-- c' is Low for t: its orbit reaches w < t. -/
theorem low_c' (q : ℕ) : Low (t q) (c' q) :=
  ⟨86273+177147*q, by omega, by unfold t; omega, joined_symm (join_c'_w q)⟩

/-! ### (e) t is not a ComponentMin on three classes mod 2187 -/

/-- Row 11939: x = 7489998015+16307453952k, T^10 x = T t on q = 1004+2187k. -/
theorem meet1004 (k : ℕ) :
    shortcutStep^[1] (t (1004+2187*k)) =
      shortcutStep^[10] (7489998015+16307453952*k) := by
  have e : t (1004+2187*k) = aval (10664469831,23219011584) k := by
    simp only [aval, t]; omega
  rw [e, iter_eval _ (15996704747,34828517376) k 1 (by decide +kernel) (by decide +kernel)]
  change _ = shortcutStep^[10] (aval (7489998015,16307453952) k)
  rw [iter_eval _ (15996704747,34828517376) k 10 (by decide +kernel) (by decide +kernel)]

/-- Row 11943: x = 2054180031+16307453952k, T^10 x = T t on q = 275+2187k. -/
theorem meet275 (k : ℕ) :
    shortcutStep^[1] (t (275+2187*k)) =
      shortcutStep^[10] (2054180031+16307453952*k) := by
  have e : t (275+2187*k) = aval (2924799303,23219011584) k := by
    simp only [aval, t]; omega
  rw [e, iter_eval _ (4387198955,34828517376) k 1 (by decide +kernel) (by decide +kernel)]
  change _ = shortcutStep^[10] (aval (2054180031,16307453952) k)
  rw [iter_eval _ (4387198955,34828517376) k 10 (by decide +kernel) (by decide +kernel)]

/-- Row 11947: x = 12925815999+16307453952k, T^10 x = T t on q = 1733+2187k. -/
theorem meet1733 (k : ℕ) :
    shortcutStep^[1] (t (1733+2187*k)) =
      shortcutStep^[10] (12925815999+16307453952*k) := by
  have e : t (1733+2187*k) = aval (18404140359,23219011584) k := by
    simp only [aval, t]; omega
  rw [e, iter_eval _ (27606210539,34828517376) k 1 (by decide +kernel) (by decide +kernel)]
  change _ = shortcutStep^[10] (aval (12925815999,16307453952) k)
  rw [iter_eval _ (27606210539,34828517376) k 10 (by decide +kernel) (by decide +kernel)]

theorem not_min_t {q : ℕ} (h : q%2187=1004 ∨ q%2187=275 ∨ q%2187=1733) :
    ¬ ComponentMin (t q) := by
  intro mn
  have e : q = q%2187+2187*(q/2187) := (Nat.mod_add_div q 2187).symm
  generalize q/2187 = k at e
  rcases h with h | h | h <;> rw [h] at e <;> subst e
  · have := mn _ (by omega) ⟨1,10,meet1004 k⟩
    unfold t at this; omega
  · have := mn _ (by omega) ⟨1,10,meet275 k⟩
    unfold t at this; omega
  · have := mn _ (by omega) ⟨1,10,meet1733 k⟩
    unfold t at this; omega

#print axioms requests_t
#print axioms requests_m
#print axioms forced_joins
#print axioms usable
#print axioms not_min_t
end CollatzConjecture.Rows22
