import Collatz.Community.Ledger.RetainedSourceClockReceipts
import Collatz.Community.Ledger.OneFamilyRetainedSource
import Collatz.Community.Ledger.TriplingPaperPackedTable
import Collatz.Community.Ledger.DirectedPrefixSourceRule
import Collatz.Community.Ledger.ResidualBandExcursionMember

namespace CollatzConjecture.PermanentSourceBridge
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport RetainedSourceClockReceipts
open TriplingForwardBandResidual

def Survives (x : ℕ) := drops x (Nat.size x) x = false
def Occ (x c : ℕ) := ∃ r ∈ paperRequests, ∃ t, source r t = x ∧ parent r t = c
def Permanent (c : ℕ) := ∃ x, Survives x ∧ x%3 ≠ 0 ∧ Occ x c

inductive Walk (M : ℕ) : ℕ → ℕ → Prop where
  | stay {a} : 0 < a → a ≤ M → Walk M a a
  | step {a b} : Walk M a b → 0 < shortcutStep b → shortcutStep b ≤ M → Walk M a (shortcutStep b)
  | rev {a b} : Walk M a b → Walk M b a
  | join {a b c} : Walk M a b → Walk M b c → Walk M a c

theorem Walk.label {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {M a b} (w : Walk M a b) : P a ↔ P b := by
  induction w with
  | stay => exact Iff.rfl
  | step _ _ _ ih => exact ih.trans (hp _)
  | rev _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

def Bridge (x : ℕ) := ∃ c z, Permanent c ∧ 196609 ≤ c ∧ c < 196609*x ∧
  Walk (x^2) x c ∧ Walk (x^2) (9*c-1) z ∧ 0 < z ∧ z < x ∧ z%3 ≠ 0

def Keep (Row : ℕ → ℕ → Prop) (y : ℕ) :=
  Even y ∨ y%3 ≠ 0 ∨ NeedsRetention y ∨
    ∃ x, Row x y ∧ Survives x ∧ 2*x ≤ 3*y+1 ∧ ¬ Bridge x

def E (Row : ℕ → ℕ → Prop) (c : ℕ) :=
  ∃ x, Survives x ∧ Keep Row x ∧ Occ x c

/-- The endpoint-specific interface to the shifted paper words. Easy cases
use a smaller unit, a half step, or a direct base proof. -/
def RowLaw (Row : ℕ → ℕ → Prop) : Prop :=
  ∀ P : ℕ → Prop, (∀ a, P a ↔ P (shortcutStep a)) → ∀ x, 1 < x →
    (P x ↔ P 1) ∨ (∃ z, 0 < z ∧ z < x ∧ z%3 ≠ 0 ∧ (P x ↔ P z)) ∨
    (∃ y, 0 < y ∧ x = 2*y ∧ (P x ↔ P y)) ∨
    (Survives x ∧ ∃ y, Row x y ∧ 0 < y ∧ y < x ∧ ((∀ c, Occ x c → Q P c) → (P x ↔ P y)))

private theorem profile_price {x c : ℕ} (h : Occ x c) :
    c%144=10 ∧ c<196609*x := by
  obtain ⟨r,hr,t,rfl,rfl⟩ := h
  exact ((OneFamilyPaperRequestBounds.paper_ray_bounds r hr).2 t).2

theorem constant_iff {Row : ℕ → ℕ → Prop} (rows : RowLaw Row) {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) :
    (∀ x, 0 < x → (P x ↔ P 1)) ↔ ∀ c, E Row c → ResidualBand c → Q P c := by
  constructor
  · intro all c ec _
    obtain ⟨_,_,_,occ⟩ := ec
    have := (profile_price occ).1
    exact (all c (by omega)).trans (all (9*c-1) (by omega)).symm
  intro gates
  have move (y : ℕ) (nk : ¬ Keep Row y) :
      shortcutStep y = (3*y+1)/2 ∧ shortcutStep y%3 ≠ 0 ∧ 0 < shortcutStep y := by
    have odd : ¬ Even y := fun h => nk (Or.inl h)
    rw [shortcutStep, ite_eq_right odd]
    rw [Nat.even_iff] at odd
    omega
  have kept (x : ℕ) : 0 < x → Keep Row x → (P x ↔ P 1) := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro px kx
      by_cases one : x=1
      · subst x; rfl
      have pay {c : ℕ} (ec : E Row c) (price : c<196609*x) : Q P c := by
        by_cases b : ResidualBand c
        · exact gates c ec b
        obtain ⟨_,_,_,occ⟩ := ec
        exact comparison_of_outside_clock hp (fun _ h => Or.inr (Or.inl h))
          (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ => 0)
          (fun z p l k => ih z l p k) (profile_price occ).1 price (fun h => b h.1)
      rcases rows P hp x (by omega) with done | ⟨z,pz,lz,uz,lab⟩ | ⟨y,py,eq,lab⟩ |
        ⟨live,y,row,py,lt,word⟩
      · exact done
      · exact lab.trans (ih z lz pz (Or.inr (Or.inl uz)))
      · by_cases ky : Keep Row y
        · exact lab.trans (ih y (by omega) py ky)
        have ⟨eqt,unit,pos⟩ := move y ky
        have nonunit : y%3=0 := by by_contra h; exact ky (Or.inr (Or.inl h))
        exact lab.trans ((hp y).trans (ih _ (by omega) pos (Or.inr (Or.inl unit))))
      · by_cases br : Bridge x
        · obtain ⟨c,z,⟨u,lu,uu,occ⟩,_,price,left,right,pz,lz,uz⟩ := br
          exact (left.label hp).trans ((pay ⟨u,lu,Or.inr (Or.inl uu),occ⟩ price).trans
            ((right.label hp).trans (ih z lz pz (Or.inr (Or.inl uz)))))
        have lab := word (fun c occ => pay ⟨x,live,kx,occ⟩ (profile_price occ).2)
        by_cases ky : Keep Row y
        · exact lab.trans (ih y lt py ky)
        have ⟨eqt,unit,pos⟩ := move y ky
        have cheap : ¬ 2*x ≤ 3*y+1 := fun h =>
          ky (Or.inr (Or.inr (Or.inr ⟨x,row,live,h,br⟩)))
        exact lab.trans ((hp y).trans (ih _ (by omega) pos (Or.inr (Or.inl unit))))
  intro y py
  by_cases ky : Keep Row y
  · exact kept y py ky
  obtain ⟨_,unit,pos⟩ := move y ky
  exact (hp y).trans (kept _ pos (Or.inr (Or.inl unit)))


set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem walk_forward (M a j : ℕ)
    (bounds : ∀ i ≤ j, 0 < shortcutStep^[i] a ∧ shortcutStep^[i] a ≤ M) :
    Walk M a (shortcutStep^[j] a) := by
  induction j with
  | zero => exact Walk.stay (bounds 0 (by omega)).1 (bounds 0 (by omega)).2
  | succ j ih =>
    have w := ih (fun i h => bounds i (by omega))
    rw [iterate_succ_apply']
    apply Walk.step w
    · simpa only [iterate_succ_apply'] using (bounds (j+1) (by omega)).1
    · simpa only [iterate_succ_apply'] using (bounds (j+1) (by omega)).2

abbrev N : ℕ := 3716509988199
abbrev X : ℕ := 5574764982299
abbrev C : ℕ := 3857628485623690
abbrev Z : ℕ := 5231359875286

open private paper_at from Collatz.Community.Ledger.DirectedPrefixSourceRule

theorem permanent_gate : Permanent C := by
  let r : RequestRay := ⟨898075,497664,258645898,143327232⟩
  have mem : r ∈ paperRequests :=
    paper_at 145 52 _ _ (by decide +kernel) rfl (by decide +kernel)
  exact ⟨13394543352859, by unfold Survives; decide +kernel, by decide,
    r,mem,26914831,by decide,by decide⟩

theorem bridge_input : Bridge X := by
  have a := walk_forward (X^2) X 18 (by decide +kernel)
  have b := walk_forward (X^2) C 10 (by decide +kernel)
  have d := walk_forward (X^2) (9*C-1) 65 (by decide +kernel)
  have eq : shortcutStep^[18] X = shortcutStep^[10] C := by decide +kernel
  rw [eq] at a
  have endpt : shortcutStep^[65] (9*C-1) = Z := by decide +kernel
  rw [endpt] at d
  exact ⟨C,Z,permanent_gate,by decide,by decide,a.join b.rev,d,by decide,by decide,by decide⟩

theorem no_inverse_guard : ¬ NeedsRetention N := by
  rintro ⟨B,hB,fee,_,inv⟩
  rcases inv with ⟨j,hj,orbit⟩ | ⟨d,_,h,_,u,_,dy,eq⟩
  · have top : 196609 * shortcutStep N < 2^60 := by decide +kernel
    have loglt := (Nat.log2_lt (by omega : B ≠ 0)).2 (lt_trans hB top)
    have check : ∀ i ≤ 60, shortcutStep^[i] N < 196609*N := by decide +kernel
    have bound := check j (by omega)
    rcases orbit with e|e <;> omega
  · exact no_bank_of_seven (by decide : N%16=7) (by decide) fee dy eq


abbrev B : ℕ := ResidualBandExcursionMember.bigParent

def checkRay (r : RequestRay) : Bool :=
  let t := (B-r.parentBase)/r.parentStride
  decide (parent r t ≠ B ∨ source r t = N ∨ drops (source r t) (Nat.size (source r t)) (source r t) = true)

open TriplingPaperOccupancyCensus
private def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
private def groupOK (xs : List PackedChunk) := (xs.flatMap readChunk).all checkRay

private theorem groups_ok (xss : List (List PackedChunk)) :
    (xss.flatten.flatMap readChunk).all checkRay = xss.all groupOK := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.flatMap_append, List.all_append, List.all_cons, ih, groupOK]

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
private theorem ok00 : groupOK numericGroup00 = true := by decide +kernel
private theorem ok01 : groupOK numericGroup01 = true := by decide +kernel
private theorem ok02 : groupOK numericGroup02 = true := by decide +kernel
private theorem ok03 : groupOK numericGroup03 = true := by decide +kernel
private theorem ok04 : groupOK numericGroup04 = true := by decide +kernel
private theorem ok05 : groupOK numericGroup05 = true := by decide +kernel
private theorem ok06 : groupOK numericGroup06 = true := by decide +kernel
private theorem ok07 : groupOK numericGroup07 = true := by decide +kernel
private theorem ok08 : groupOK numericGroup08 = true := by decide +kernel
private theorem ok09 : groupOK numericGroup09 = true := by decide +kernel
private theorem ok10 : groupOK numericGroup10 = true := by decide +kernel
private theorem ok11 : groupOK numericGroup11 = true := by decide +kernel
private theorem ok12 : groupOK numericGroup12 = true := by decide +kernel
private theorem ok13 : groupOK numericGroup13 = true := by decide +kernel
private theorem ok14 : groupOK numericGroup14 = true := by decide +kernel
private theorem ok15 : groupOK numericGroup15 = true := by decide +kernel
private theorem ok16 : groupOK numericGroup16 = true := by decide +kernel
private theorem ok17 : groupOK numericGroup17 = true := by decide +kernel
private theorem ok18 : groupOK numericGroup18 = true := by decide +kernel

/-- All 18,822 rows of the original table pass the two phase checks. -/
theorem paper_rows_ok : paperRequests.all checkRay = true := by
  rw [original_numeric_rows, List.all_append]
  change (initialRequests.all checkRay &&
    (verifiedPackedGroups.flatten.flatMap readChunk).all checkRay) = true
  rw [groups_ok]
  have init : initialRequests.all checkRay = true := by decide
  have grp : verifiedPackedGroups.all groupOK = true := by
    delta verifiedPackedGroups
    simp only [List.all_cons, List.all_nil, Bool.and_true, ok00, ok01, ok02, ok03,
      ok04, ok05, ok06, ok07, ok08, ok09, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18]
  exact Bool.and_eq_true_iff.mpr ⟨init, grp⟩


theorem unique_live_source {x : ℕ} (occ : Occ x B) (live : Survives x) : x=N := by
  obtain ⟨r,mem,t,rfl,eq⟩ := occ
  have pos := (OneFamilyPaperRequestBounds.paper_ray_bounds r mem).1
  have atIndex : (B-r.parentBase)/r.parentStride = t := by
    rw [← eq, parent, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ pos]
  have ok := (List.all_eq_true.mp paper_rows_ok) r mem
  simp only [checkRay,atIndex,decide_eq_true_eq] at ok
  rcases ok with miss | hit | drop
  · contradiction
  · exact hit
  · unfold Survives at live
    simp [drop] at live

theorem excluded {Row : ℕ → ℕ → Prop}
    (terminal : ∀ x, Row x N → Survives x → 2*x ≤ 3*N+1 → x=X) :
    ¬ E Row B := by
  rintro ⟨x,live,kept,occ⟩
  have eq := unique_live_source occ live
  subst x
  rcases kept with even | unit | guard | ⟨u,row,alive,high,miss⟩
  · exact (by decide : ¬ Even N) even
  · exact unit (by decide)
  · exact no_inverse_guard guard
  · exact miss ((terminal u row alive high).symm ▸ bridge_input)


open OneFamilyRetainedSource OneFamilyReduction

def ActualRow (x y : ℕ) := ∃ e ∈ rows, ∃ b d t,
  term e = some (b,d) ∧ start e + stride e*t = x ∧ b+d*t = y

theorem actual_law : RowLaw ActualRow := by
  intro P hp n large
  let L := laws_of_invariant hp
  by_cases ev : n%2=0
  · right; right; left
    refine ⟨n/2, by omega, by omega, ?_⟩
    have e := L.even (n/2)
    rwa [show 2*(n/2)=n by omega] at e
  by_cases m4 : n%4=1
  · right; left
    refine ⟨3*(n/4)+1,by omega,by omega,by omega,?_⟩
    have h1 := L.odd (2*(n/4))
    have h2 := L.even (3*(n/4)+1)
    rw [show 2*(2*(n/4))+1=n by omega, show 3*(2*(n/4))+2=2*(3*(n/4)+1) by ring] at h1
    exact h1.trans h2
  have odd : n%2=1 := by omega
  by_cases lv : Survives n
  · obtain ⟨e,he,j,hx,base,b,d,ht,pb,bs,ds,sound⟩ := hard_cover n (by omega)
    cases j with
    | zero =>
      have hb : drops n 178 n = true := by
        unfold OneFamilySparseBaseStandalone.baseOK OneFamilySparseBaseStandalone.baseFuel at base
        rw [base_drops_eq] at base
        rwa [show 4*e.2.1+3=n by omega] at base
      exact Or.inr (Or.inl (odd_drop hp odd hb))
    | succ t =>
      have xn : start e + stride e*t = n := by unfold start stride; rw [hx]; ring
      right; right; right
      refine ⟨lv,b+d*t,⟨e,he,b,d,t,ht,xn,rfl⟩,by omega,?_,?_⟩
      · rw [← xn]
        have := Nat.mul_le_mul_right t ds
        omega
      · intro paid
        rw [← xn]
        apply sound P L
        exact fun q hq t' hs => paid _ ⟨q,hq,t',hs.trans xn,rfl⟩
  · have hd : drops n (Nat.size n) n=true := by unfold Survives at lv; simpa using lv
    exact Or.inr (Or.inl (odd_drop hp odd hd))

theorem historical_iff {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a)) :
    (∀ x, 0 < x → (P x ↔ P 1)) ↔ ∀ c, E ActualRow c → ResidualBand c → Q P c :=
  constant_iff actual_law hp

theorem collatz_iff_meets :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ c, E ActualRow c → ResidualBand c → Meet c := by
  constructor
  · intro h c ec _
    obtain ⟨_,_,_,occ⟩ := ec
    have := (profile_price occ).1
    exact meet_of_collatz h (by omega)
  · intro h n pos
    have hp := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    exact ((historical_iff hp).mpr (fun c ec hb => q_of_meet hp (h c ec hb)) n pos).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)

def termOK (e : Leaf) : Bool :=
  match term e with
  | none => true
  | some (b,d) =>
    let t := (N-b)/d
    let x := start e + stride e*t
    decide (0<d ∧ (b+d*t ≠ N ∨ 3*N+1 < 2*x ∨ x=X ∨ drops x (Nat.size x) x=true))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem table_term_ok : rows.all termOK = true := by decide +kernel

theorem no_other_terminal (u : ℕ) (row : ActualRow u N) (live : Survives u)
    (high : 2*u ≤ 3*N+1) : u=X := by
  obtain ⟨e,he,b,d,t,ht,hu,hy⟩ := row
  have good := List.all_eq_true.mp table_term_ok e he
  simp only [termOK,ht,decide_eq_true_eq] at good
  have idx : (N-b)/d=t := by
    rw [← hy,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ good.1]
  rw [idx,hu] at good
  unfold Survives at live
  rcases good.2 with miss|cheap|hit|drop
  · contradiction
  · omega
  · exact hit
  · simp [drop] at live

theorem positive_wallet_strict :
    196609 ≤ B ∧ ResidualBand B ∧ ¬ E ActualRow B :=
  ⟨by decide,ResidualBandExcursionMember.big_member.2.2.1,excluded no_other_terminal⟩


def Sharp (c : ℕ) := ∃ x, Survives x ∧ (OneFamilyRetainedSource.Keep x ∨ NeedsRetention x) ∧ Occ x c

theorem sub_sharp {c : ℕ} (h : E ActualRow c) : Sharp c := by
  obtain ⟨x,lv,k,occ⟩ := h
  refine ⟨x,lv,?_,occ⟩
  rcases k with ev|unit|guard|⟨u,⟨e,he,b,d,t,te,eu,ey⟩,lu,high,_⟩
  · exact Or.inl (Or.inl (Nat.even_iff.mp ev))
  · exact Or.inl (Or.inr (Or.inl unit))
  · exact Or.inr guard
  · subst u
    exact Or.inl (Or.inr (Or.inr ⟨e,he,b,d,te,t,ey,lu,high⟩))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem old_witness : Sharp B := by
  let e : Leaf := (4490,2,12)
  have he : e ∈ rows := by decide +kernel
  have te : term e = some (39,32) := by decide +kernel
  let r : RequestRay := ⟨615,576,154,144⟩
  have mr : r ∈ paperRequests :=
    List.mem_append_left _ (show r ∈ initialRequests from List.Mem.head _)
  refine ⟨N,by unfold Survives; decide +kernel, Or.inl (Or.inr (Or.inr
    ⟨e,he,39,32,te,116140937130,by decide,?_,by decide⟩)),
    r,mr,6452274284,by decide,by decide⟩
  unfold OneFamilyRetainedSource.live
  decide +kernel

theorem strictly_smaller :
    {c : ℕ | E ActualRow c ∧ ResidualBand c ∧ 196609 ≤ c} ⊂
    {c : ℕ | Sharp c ∧ ResidualBand c ∧ 196609 ≤ c} := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨fun _ h => ⟨sub_sharp h.1,h.2⟩,?_⟩
  intro eq
  have mem : B ∈ {c : ℕ | Sharp c ∧ ResidualBand c ∧ 196609 ≤ c} :=
    ⟨old_witness,positive_wallet_strict.2.1,positive_wallet_strict.1⟩
  rw [← eq] at mem
  exact positive_wallet_strict.2.2 mem.1

end CollatzConjecture.PermanentSourceBridge
