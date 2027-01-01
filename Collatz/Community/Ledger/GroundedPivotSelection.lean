import Collatz.Community.Ledger.TriplingPaperPackedTable
import Collatz.Community.Ledger.FirstIncidentSparsePivot
import Collatz.Community.Ledger.TightPivotSelection

/-! Select physical prices using only the forced pivots left between
components with no smaller positive representative, and at most two
further forced pivots per price. All choices precede the determinant. -/

namespace CollatzConjecture.GroundedPivotSelection

open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingRankedPivotCore (B U)
open TriplingSparseRankedPivots (SparsePivot)
open BoundedPivotWitnesses TriplingMersenneSupport Relation Matrix
open RedirectedPivotSelection

def Least (t c : ℕ) : Prop := Issuer t c ∧ ∀ x, Issuer x c → t ≤ x
def Core (t c j : ℕ) : Prop := OnPath c j ∧ ¬ Low t (B j) ∧ ¬ Low t (U j)
def Via (A : ℕ → Prop) := EqvGen (Move B A)
def Port (t c z j : ℕ) : Prop :=
  OnPath c j ∧ ¬ Low t z ∧
    ((Via (Core t c) z (B j) ∧ Low t (U j)) ∨
      (Via (Core t c) z (U j) ∧ Low t (B j)))
def MaxPort (t c z j : ℕ) := Port t c z j ∧ ∀ i, Port t c z i → i ≤ j
def Allowed (t c j : ℕ) := Core t c j ∨
  (¬Via (Core t c) c (9*c-1) ∧ (MaxPort t c c j ∨ MaxPort t c (9*c-1) j))

private theorem low_eq (t v : ℕ) : Low t v ↔ Low t (shortcutStep v) := by
  unfold Low
  exact exists_congr fun u => and_congr_right fun _ =>
    and_congr_right fun _ => joined_step u v

private theorem label_path {A P : ℕ → Prop} {x y : ℕ} (h : Via A x y)
    (inv : ∀ v, P v ↔ P (shortcutStep v))
    (gate : ∀ j, A j → (P (B j) ↔ P (U j))) : P x ↔ P y := by
  induction h with
  | rel x y e =>
    rcases e with rfl | ⟨j,hj,rfl,rfl⟩
    · exact inv _
    · exact gate j hj
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

private theorem along_core {t c x y : ℕ} (h : Via (Core t c) x y) :
    Low t x ↔ Low t y :=
  label_path h (low_eq _) (fun _ ok => iff_of_false ok.2.1 ok.2.2)

private theorem along_via {A : ℕ → Prop} (z v : ℕ) :
    Via A z v ↔ Via A z (shortcutStep v) := by
  have e : Via A v (shortcutStep v) := .rel _ _ (Or.inl rfl)
  have ev := EqvGen.is_equivalence (Move B A)
  exact ⟨fun h => ev.trans h e,fun h => ev.trans h (ev.symm e)⟩

theorem Allowed.forced {t c j : ℕ} (h : Allowed t c j) : OnPath c j := by
  rcases h with core | ⟨_,a|b⟩
  · exact core.1
  · exact a.1.1
  · exact b.1.1

private theorem maximum {t c z} (h : ∃ j, Port t c z j) : ∃ j, MaxPort t c z j := by
  classical
  have ex : ∃ n : ℕ, ∃ j, Port t c z j ∧ n = c-j := by
    obtain ⟨j,p⟩ := h
    exact ⟨_,j,p,rfl⟩
  obtain ⟨j,p,e⟩ := Nat.find_spec ex
  refine ⟨j,p,?_⟩
  intro i f
  have l : Nat.find ex ≤ c-i := Nat.find_min' ex ⟨i,f,rfl⟩
  have b := f.1.2.1
  unfold B at b
  omega

private theorem outlet {t c z : ℕ} (sp : S c)
    (sep : ¬Via (Core t c) c (9*c-1)) (side : z=c ∨ z=9*c-1) :
    ∃ u, 0 < u ∧ u < t ∧ Via (Allowed t c) z u := by
  classical
  have ev := EqvGen.is_equivalence (Move B (Allowed t c))
  have finish {v : ℕ} (h : Via (Allowed t c) z v) (l : Low t v) :
      ∃ u, 0 < u ∧ u < t ∧ Via (Allowed t c) z u := by
    obtain ⟨u,pu,lt,j⟩ := l
    exact ⟨u,pu,lt,(joined_label (along_via z) j).mpr h⟩
  by_cases ground : Low t z
  · exact finish (.refl _) ground
  let R := Via (Core t c) z
  let F := fun v => if R v then (1 : ZMod 2) else 0
  have inv : ∀ v, F v = F (shortcutStep v) :=
    fun v => if_congr (along_via (A:=Core t c) z v) rfl rfl
  have self : R z := .refl _
  have diff : F c + F (9*c-1) ≠ 0 := by
    rcases side with e | e
    · have nx : ¬R (9*c-1) := fun h => sep (by simpa only [R,e] using h)
      have a : R c := e ▸ self
      simp [F,a,nx]
    · have nx : ¬R c := fun h => sep (.symm _ _ (by simpa only [R,e,Via] using h))
      have a : R (9*c-1) := e ▸ self
      simp [F,a,nx]
  obtain ⟨s,hs,hb⟩ := forced_expansion sp
  rw [hb F inv] at diff
  obtain ⟨j,hj,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero diff
  have no : ¬Core t c j := by
    intro core
    have e : Via (Core t c) (B j) (U j) := .rel _ _ (Or.inr ⟨j,core,rfl,rfl⟩)
    have ev0 := EqvGen.is_equivalence (Move B (Core t c))
    have eq : R (B j) ↔ R (U j) :=
      ⟨fun h => ev0.trans h e,fun h => ev0.trans h (ev0.symm e)⟩
    have ch : F (B j) = F (U j) := if_congr eq rfl rfl
    change F (B j) + F (U j) ≠ 0 at nz
    exact nz (by rw [ch,CharTwo.add_self_eq_zero])
  have port : Port t c z j := by
    refine ⟨hs j hj,ground,?_⟩
    by_cases l : R (B j)
    · exact Or.inl ⟨l,by
        by_contra h
        exact no ⟨hs j hj,fun a => ground ((along_core l).mpr a),h⟩⟩
    · have r : R (U j) := by
        by_contra h
        change F (B j) + F (U j) ≠ 0 at nz
        simp [F,l,h] at nz
      exact Or.inr ⟨r,by
        by_contra h
        exact no ⟨hs j hj,h,fun a => ground ((along_core r).mpr a)⟩⟩
  obtain ⟨d,hd⟩ := maximum ⟨j,port⟩
  have ok : Allowed t c d := by
    refine Or.inr ⟨sep,?_⟩
    rcases side with rfl | rfl
    · exact Or.inl hd
    · exact Or.inr hd
  have jump : Via (Allowed t c) (B d) (U d) := .rel _ _ (Or.inr ⟨d,ok,rfl,rfl⟩)
  have add {v} (h : R v) : Via (Allowed t c) z v := by
    apply EqvGen.mono (r:=Move B (Core t c)) _ _ _ h
    intro x y e
    rcases e with a | ⟨i,hi,a,b⟩
    · exact Or.inl a
    · exact Or.inr ⟨i,Or.inl hi,a,b⟩
  rcases hd.1.2.2 with ⟨l,r⟩ | ⟨l,r⟩
  · exact finish (ev.trans (add l) jump) r
  · exact finish (ev.trans (add l) (ev.symm jump)) r

private def Side (p : ℕ) := EqvGen (Move B (fun j => SparsePivot j ∧ j ≠ p)) (B p)

private noncomputable def lab (p x : ℕ) : ZMod 2 := by
  classical
  exact if Side p x then 1 else 0

private theorem same {p x y : ℕ}
    (e : Move B (fun j => SparsePivot j ∧ j ≠ p) x y) :
    lab p x = lab p y := by
  classical
  have ev := EqvGen.is_equivalence (Move B (fun j => SparsePivot j ∧ j ≠ p))
  have h : Side p x ↔ Side p y :=
    ⟨fun a => ev.trans a (.rel _ _ e), fun a => ev.trans a (ev.symm (.rel _ _ e))⟩
  unfold lab
  exact if_congr h rfl rfl

private theorem invariant (p x : ℕ) : lab p x = lab p (shortcutStep x) :=
  same (Or.inl rfl)

private theorem separates {p : ℕ} (hp : SparsePivot p) :
    lab p (B p) + lab p (9 * B p - 1) = 1 := by
  have self : Side p (B p) := .refl _
  have no : ¬Side p (9 * B p - 1) := by
    intro h
    obtain ⟨s, hs, hb⟩ := support h
    have e : ({p} : Finset ℕ) = s :=
      unique_support (by simpa using hp) (fun i hi => (hs i hi).1)
        (fun _ _ => by rw [Finset.sum_singleton]) hb
    exact (hs p (e ▸ Finset.mem_singleton_self p)).2 rfl
  simp [lab, self, no]

private theorem along (p x k : ℕ) : lab p x = lab p (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (invariant p x).trans (ih _)


private theorem detect {A : ℕ → Prop} {p x y : ℕ} (piv : ∀ j, A j → SparsePivot j) (h : Via A x y)
    (ne : lab p x ≠ lab p y) : A p := by
  by_contra no
  have via : Via (fun j => SparsePivot j ∧ j ≠ p) x y := by
    apply EqvGen.mono (r:=Move B A) _ _ _ h
    intro u v e
    rcases e with step | ⟨j,hj,a,b⟩
    · exact Or.inl step
    · exact Or.inr ⟨j,⟨piv j hj,fun e => no (e ▸ hj)⟩,a,b⟩
  apply ne
  clear h ne
  induction via with
  | rel _ _ e => exact same e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

private def Coding (c : ℕ) (f : ℕ → ZMod 2) : Prop :=
  (∀ t, Least t c → ∀ p, f p ≠ 0 → Allowed t c p) ∧
  ∀ x, Issuer x c → ∃ u v, 0 < u ∧ u < x ∧ 0 < v ∧ v < x ∧
    ∀ p, lab p c + lab p (9*c-1) = f p + (lab p u + lab p v)

private theorem least {c : ℕ} (h : ∃ x, Issuer x c) : ∃ t, Least t c := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ ix => Nat.find_min' h ix⟩

private theorem exists_coding (c : ℕ) : ∃ f, Coding c f := by
  classical
  by_cases h : ∃ x, Issuer x c
  swap
  · exact ⟨fun _ => 0,fun t ht => (h ⟨t,ht.1⟩).elim,fun x ix => (h ⟨x,ix⟩).elim⟩
  obtain ⟨t,mt⟩ := least h
  have eq (v) (mv : Least v c) : v=t := le_antisymm (mv.2 _ mt.1) (mt.2 _ mv.1)
  have sp := (request_bounds mt.1.2.1 mt.1.2.2.1).1
  by_cases joined : Via (Core t c) c (9*c-1)
  · refine ⟨fun p => lab p c + lab p (9*c-1),?_,?_⟩
    · intro v mv p nz
      dsimp only at nz
      rw [eq v mv]
      exact Or.inl (detect (fun _ f => f.1.1) joined
        (fun e => nz (by rw [e,CharTwo.add_self_eq_zero])))
    · intro x ix
      exact ⟨1,1,by decide,ix.1,by decide,ix.1,fun p => by rw [CharTwo.add_self_eq_zero,add_zero]⟩
  obtain ⟨u,pu,lu,l⟩ := outlet sp joined (Or.inl rfl)
  obtain ⟨v,pv,lv,r⟩ := outlet sp joined (Or.inr rfl)
  refine ⟨fun p => lab p c + lab p u + (lab p (9*c-1) + lab p v),?_,?_⟩
  · intro x mx p nz
    dsimp only at nz
    rw [eq x mx]
    by_contra no
    have piv : ∀ j, Allowed t c j → SparsePivot j := fun _ a => a.forced.1
    have a : lab p c = lab p u := by
      by_contra ne
      exact no (detect piv l ne)
    have b : lab p (9*c-1) = lab p v := by
      by_contra ne
      exact no (detect piv r ne)
    exact nz (by rw [a,b,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero])
  · intro x ix
    refine ⟨u,v,pu,lu.trans_le (mt.2 x ix),pv,lv.trans_le (mt.2 x ix),?_⟩
    intro p
    dsimp only
    rw [add_add_add_comm (lab p c),add_assoc (lab p c + lab p (9*c-1)),CharTwo.add_self_eq_zero,add_zero]

private noncomputable def code (c : ℕ) := (exists_coding c).choose
private theorem sound (c : ℕ) : Coding c (code c) := (exists_coding c).choose_spec


/-- A price usable at this minimum and at no other eligible minimum. -/
def Exclusive (x c : ℕ) := Issuer x c ∧ ∀ z, Issuer z c → z=x

def Own (x p : ℕ) := ∃ c, Exclusive x c ∧ OnPath c p

/-- All the pivot edges in this path can be charged to prices
available only at x. They need not be the same price. -/
def Escape (x : ℕ) := ∃ y, 0 < y ∧ y < x ∧ Via (Own x) x y

private noncomputable def target (x : ℕ) := by
  classical
  exact if e : Escape x then e.choose else x

private theorem targets {x : ℕ} (e : Escape x) :
    0 < target x ∧ target x < x ∧ Via (Own x) x (target x) := by
  classical
  unfold target
  rw [dite_eq_left e]
  exact e.choose_spec

private def Active (mode : Bool) (x : ℕ) := mode = true ∧ Escape x
private def Local (mode : Bool) (p c : ℕ) :=
  ∃ x, Issuer x c ∧ x < 4*B p ∧ ¬Active mode x

private noncomputable def entry (mode : Bool) (p c : ℕ) : ZMod 2 := by
  classical
  exact if Local mode p c then code c p else 0

private noncomputable def personal (p x : ℕ) : ZMod 2 :=
  if x < 4*B p then lab p x + lab p (target x) else 0

private def Descent (y : ℕ → ℕ) (s : ℕ → Finset ℕ) : Prop :=
  ∀ m, 1 < m → ComponentMin m → 0 < y m ∧ y m < m ∧
    (∀ c ∈ s m, Usable m c) ∧ Boundary id (s m) m (y m)

private theorem exists_descent : ∃ y s, Descent y s := by
  have h (m : ℕ) : ∃ z : ℕ, ∃ t : Finset ℕ, 1 < m → ComponentMin m → 0 < z ∧ z < m ∧
      (∀ c ∈ t, Usable m c) ∧ Boundary id t m z := by
    by_cases gt : 1 < m ∧ ComponentMin m
    · obtain ⟨z, pz, lt, t, ht⟩ := usable_path gt.1
      exact ⟨z, t, fun _ _ => ⟨pz, lt, ht⟩⟩
    · exact ⟨0, ∅, fun h i => (gt ⟨h,i⟩).elim⟩
  choose y s hs using h
  exact ⟨y, s, hs⟩

private noncomputable def column (mode : Bool) (s : ℕ → Finset ℕ) (p m : ℕ) : ZMod 2 := by
  classical
  exact if Active mode m then personal p m else ∑ c ∈ s m, entry mode p c

private def Expansion (mode : Bool) (s : ℕ → Finset ℕ) (x : ℕ) :=
  ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m ≤ x) ∧
    ∀ p, x < 4 * B p → (L.map (column mode s p)).sum = lab p x + lab p 1

/-- The two discrepancies in each changed column are both smaller
representatives. Thus all corrections can be chosen simultaneously
for the entire suffix of rows on which the column must be exact. -/
private theorem correction (mode : Bool) {x : ℕ} (inactive : ¬Active mode x) {s : ℕ → Finset ℕ}
    (ih : ∀ y < x, 0 < y → Expansion mode s y)
    (r : Finset ℕ) (ok : ∀ c ∈ r, Issuer x c) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m ≤ x) ∧
      ∀ p, x < 4 * B p → (∑ c ∈ r, entry mode p c) + (L.map (column mode s p)).sum =
        ∑ c ∈ r, (lab p c + lab p (9*c-1)) := by
  classical
  induction r using Finset.induction_on with
  | empty => exact ⟨[],by simp,fun _ _ => by simp⟩
  | @insert c r hc ind =>
    have ix := ok c (Finset.mem_insert_self _ _)
    obtain ⟨L,hl,el⟩ := ind (fun d hd => ok d (Finset.mem_insert_of_mem hd))
    obtain ⟨u,v,pu,lu,pv,lv,h⟩ := (sound c).2 x ix
    obtain ⟨A,ha,ea⟩ := ih u lu pu
    obtain ⟨D,hd,ed⟩ := ih v lv pv
    refine ⟨(A ++ D) ++ L,?_,?_⟩
    · intro m hm
      simp only [List.mem_append] at hm
      rcases hm with (h1|h2)|h3
      · obtain ⟨a,b,d⟩ := ha m h1
        exact ⟨a,b,d.trans lu.le⟩
      · obtain ⟨a,b,d⟩ := hd m h2
        exact ⟨a,b,d.trans lv.le⟩
      · exact hl m h3
    · intro p budget
      have here : Local mode p c := ⟨x,ix,budget,inactive⟩
      rw [Finset.sum_insert hc,Finset.sum_insert hc,List.map_append,List.map_append,
        List.sum_append,List.sum_append,ea _ (lu.trans budget),ed _ (lv.trans budget),
        add_add_add_comm (lab p u), CharTwo.add_self_eq_zero,add_zero,
        add_add_add_comm,el _ budget,h p,entry,ite_eq_left here]

private theorem descend (mode : Bool) {y s} (d : Descent y s) (x : ℕ) (px : 0 < x) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m ≤ x) ∧
      ∀ p, x < 4 * B p → (L.map (column mode s p)).sum = lab p x + lab p 1 := by
  classical
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases gt : 1 < x
    · by_cases mn : ComponentMin x
      · obtain ⟨py,lt,ok,hb⟩ := d x gt mn
        by_cases active : Active mode x
        · obtain ⟨py',lt',_⟩ := targets active.2
          obtain ⟨L,hl,el⟩ := ih _ lt' py'
          refine ⟨x::L,?_,?_⟩
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨gt,mn,le_rfl⟩
            · obtain ⟨a,b,c⟩ := hl m h
              exact ⟨a,b,c.trans lt'.le⟩
          · intro p budget
            rw [List.map_cons,List.sum_cons,el p (lt'.trans budget),column,
              ite_eq_left active,personal,ite_eq_left budget,add_assoc,← add_assoc (lab p (target x)),
              CharTwo.add_self_eq_zero,zero_add]
        obtain ⟨L,hl,el⟩ := ih _ lt py
        obtain ⟨A,ha,ea⟩ := correction mode (s:=s) (x:=x) active ih (s x)
          (fun c hc => ⟨gt,mn,ok c hc⟩)
        refine ⟨(x :: A) ++ L,?_,?_⟩
        · intro m hm
          simp only [List.mem_append,List.mem_cons] at hm
          rcases hm with (rfl|h)|h
          · exact ⟨gt,mn,le_rfl⟩
          · exact ha _ h
          · obtain ⟨a,b,c⟩ := hl _ h
            exact ⟨a,b,c.trans lt.le⟩
        · intro p budget
          have bound := hb _ (invariant p)
          simp only [id_eq] at bound
          rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
            show column mode s p x = ∑ c ∈ s x, entry mode p c by simp only [column,ite_eq_right active],
            ea p budget,← bound,el p (lt.trans budget),add_assoc,←add_assoc (lab p (y x)),
            CharTwo.add_self_eq_zero,zero_add]
      · unfold ComponentMin at mn
        push Not at mn
        obtain ⟨z, pz, ⟨i, j, meet⟩, lt⟩ := mn
        obtain ⟨L, ok, eq⟩ := ih z lt pz
        refine ⟨L, ?_, ?_⟩
        · intro m hm
          obtain ⟨a, b, c⟩ := ok m hm
          exact ⟨a, b, c.trans lt.le⟩
        · intro p budget
          rw [eq p (lt.trans budget), along p x i, meet, ← along p z j]
    · have one : x = 1 := by omega
      subst x
      exact ⟨[], by simp, fun p _ => by simp [CharTwo.add_self_eq_zero]⟩

private theorem expand_unit (mode : Bool) {y s} (d : Descent y s) (q : ℕ) (hq : SparsePivot q) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m < 4 * B q) ∧
      ∀ p, q ≤ p → (L.map (column mode s p)).sum = if p = q then 1 else 0 := by
  have bq : 0 < B q := by unfold B; omega
  obtain ⟨L, hl, el⟩ := descend mode d _ bq
  obtain ⟨R, hr, er⟩ := descend mode d (4 * B q - 1) (by omega)
  refine ⟨L ++ R, ?_, ?_⟩
  · intro m h
    rcases List.mem_append.mp h with a | a
    · obtain ⟨gt, mn, le⟩ := hl _ a
      exact ⟨gt, mn, by omega⟩
    · obtain ⟨gt, mn, le⟩ := hr _ a
      exact ⟨gt, mn, by omega⟩
  · intro p le
    have cmp : B q ≤ B p := by unfold B; omega
    rw [List.map_append, List.sum_append, el p (by omega), er p (by omega),
      along p (4 * B q - 1) 2, upper_rep bq, add_add_add_comm,
      CharTwo.add_self_eq_zero, add_zero]
    by_cases e : p = q
    · subst p
      simpa using separates hq
    · have eq : lab p (B q) = lab p (9 * B q - 1) :=
        same (Or.inr ⟨q, ⟨hq, Ne.symm e⟩, rfl, rfl⟩)
      simp [eq, e, CharTwo.add_self_eq_zero]

variable {n : ℕ}

private theorem select_minima (mode : Bool) {y s} (d : Descent y s)
    (p : Fin n → ℕ) (ord : StrictMono p) (hp : ∀ j, SparsePivot (p j)) :
    ∃ m : Fin n → ℕ, Function.Injective m ∧
      (∀ j, 1 < m j ∧ ComponentMin (m j) ∧ m j < 4 * B (p j)) ∧
      (Matrix.of fun i j => column mode s (p i) (m j)).det ≠ 0 := by
  classical
  choose L ok h using fun j => expand_unit mode d _ (hp j)
  let v := fun (j : Fin n) (a : Fin (L j).length) (i : Fin n) =>
    column mode s (p i) ((L j).get a)
  let A := Matrix.of (fun i j => ∑ a, v j a i)
  have tri (i j : Fin n) (le : j ≤ i) : A i j = if i = j then 1 else 0 := by
    have he := h j (p i) (ord.monotone le)
    have sum : ((L j).map (column mode s (p i))).sum = A i j := by
      change _ = ∑ a, column mode s (p i) ((L j).get a)
      rw [← List.sum_ofFn]
      change _ = (List.ofFn (column mode s (p i) ∘ (L j).get)).sum
      rw [← List.map_ofFn, List.ofFn_get]
    rw [← sum, he]
    exact if_congr ord.injective.eq_iff rfl rfl
  have up : A.IsUpperTriangular := by
    intro i j lt
    have ne : i ≠ j := ne_of_gt lt
    simpa [ne] using tri i j lt.le
  have hd : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular up]
    simp [fun i => tri i i le_rfl]
  obtain ⟨a, ha⟩ := DependentIncidence.choose_column v hd
  let m := fun j => (L j).get (a j)
  exact ⟨m, DistinctIncidenceSelection.labels_injective (fun x i => column mode s (p i) x) m ha,
    fun j => ok j _ (List.get_mem (L j) (a j)), ha⟩

private abbrev Key := Sum ℕ ℕ

private noncomputable def keys (mode : Bool) (s : ℕ → Finset ℕ) (m : ℕ) : Finset Key := by
  classical
  exact if Active mode m then {.inl m} else (s m).image Sum.inr

private noncomputable def weight (mode : Bool) (p : ℕ) : Key → ZMod 2
  | .inl x => personal p x
  | .inr c => entry mode p c

private theorem select_requests {y s} (_d : Descent y s) (mode : Bool)
    (p m : Fin n → ℕ)
    (hd : (Matrix.of fun i j => column mode s (p i) (m j)).det ≠ 0) :
    ∃ k : Fin n → Key, Function.Injective k ∧
      (∀ j, k j ∈ keys mode s (m j)) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ j, weight mode (p (σ j)) (k j) ≠ 0 := by
  classical
  let v := fun (j : Fin n) (a : ↥(keys mode s (m j))) (i : Fin n) =>
    weight mode (p i) a.val
  have eq : (Matrix.of fun i j => ∑ a, v j a i) =
      Matrix.of (fun i j => column mode s (p i) (m j)) := by
    ext i j
    change (∑ a : ↥(keys mode s (m j)), weight mode (p i) a.val) = _
    rw [Finset.sum_coe_sort]
    change _ = column mode s (p i) (m j)
    by_cases h : Active mode (m j)
    · simp [keys,column,h,weight]
    rw [keys,ite_eq_right h,Finset.sum_image (fun _ _ _ _ e => Sum.inr.inj e),column,ite_eq_right h]
    rfl
  obtain ⟨a, ha⟩ := DependentIncidence.choose_column v (by rw [eq]; exact hd)
  let c := fun j => (a j).val
  refine ⟨c, DistinctIncidenceSelection.labels_injective (fun x i => weight mode (p i) x) c ha,
    fun j => (a j).property, ?_⟩
  exact DistinctIncidenceSelection.selected_incident (A := c)
    (fun x i => weight mode (p i) x) (fun i x => weight mode (p i) x ≠ 0) (fun _ _ h => h) ha

private def Record (mode : Bool) (p x c : ℕ) (k : Key) :=
  Issuer x c ∧ LocalIssuer p c ∧ OnPath c p ∧
    ((Active mode x ∧ k = .inl x ∧ Exclusive x c ∧ x < 4*B p) ∨
     (¬Active mode x ∧ k = .inr c ∧ Local mode p c ∧ code c p ≠ 0))

private theorem read_key {y s} (d : Descent y s) {mode : Bool} {p x : ℕ} {k : Key}
    (gt : 1 < x) (mn : ComponentMin x)
    (mem : k ∈ keys mode s x) (nz : weight mode p k ≠ 0) :
    ∃ c, Record mode p x c k := by
  classical
  by_cases ac : Active mode x
  · rw [keys,ite_eq_left ac,Finset.mem_singleton] at mem
    subst k
    change personal p x ≠ 0 at nz
    have lt : x < 4*B p := by
      by_contra no
      simp [personal,no] at nz
    rw [personal,ite_eq_left lt] at nz
    have sp : ∀ j, Own x j → SparsePivot j := by
      rintro j ⟨_,_,a⟩
      exact a.1
    obtain ⟨c,ex,path⟩ := detect sp (targets ac.2).2.2
      (fun eq => nz (by rw [eq,CharTwo.add_self_eq_zero]))
    exact ⟨c,ex.1,⟨x,gt,mn,lt,ex.1.2.2⟩,path,Or.inl ⟨ac,rfl,ex,lt⟩⟩
  rw [keys,ite_eq_right ac] at mem
  obtain ⟨c,mc,rfl⟩ := Finset.mem_image.mp mem
  have ix : Issuer x c := ⟨gt,mn,(d x gt mn).2.2.1 c mc⟩
  change entry mode p c ≠ 0 at nz
  by_cases sm : Local mode p c
  · have ne : code c p ≠ 0 := by simpa [entry,sm] using nz
    obtain ⟨t,mt⟩ := least (c:=c) ⟨x,ix⟩
    obtain ⟨w,iw,bw,nw⟩ := sm
    exact ⟨c,ix,⟨w,iw.1,iw.2.1,bw,iw.2.2⟩,((sound c).1 t mt p ne).forced,
      Or.inr ⟨ac,rfl,⟨w,iw,bw,nw⟩,ne⟩⟩
  · simp [entry,sm] at nz

private theorem chosen (mode : Bool) (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      ∀ j, (Active mode (m j) ∧ Exclusive (m j) (c j) ∧ m j < 4*B (p (σ j))) ∨
        (¬Active mode (m j) ∧ Local mode (p (σ j)) (c j) ∧ code (c j) (p (σ j)) ≠ 0) := by
  classical
  obtain ⟨y,s,d⟩ := exists_descent
  obtain ⟨m,im,hm,hd⟩ := select_minima mode d p ord hp
  obtain ⟨k,ik,mk,σ,he⟩ := select_requests d mode p m hd
  choose c hc using fun j => read_key d (hm j).1 (hm j).2.1 (mk j) (he j)
  have ic : Function.Injective c := by
    intro i j e
    rcases (hc i).2.2.2 with l|l
    · exact im (l.2.2.1.2 (m j) (e.symm ▸ (hc j).1)).symm
    rcases (hc j).2.2.2 with r|r
    · exact im (r.2.2.1.2 (m i) (e ▸ (hc i).1))
    exact ik (l.2.1.trans ((congrArg Sum.inr e).trans r.2.1.symm))
  have bd (j : Fin n) := request_bounds (hm j).2.1 (hc j).1.2.2.1
  refine ⟨m,c,σ,⟨im,ic,hm,fun j => (hc j).1.2.2,fun j => (hc j).2.2.1,
    fun j => (hc j).2.1,?_,?_⟩,?_⟩
  · intro j
    obtain ⟨t,_,mn,small,req,_⟩ := (hc j).2.1
    have hi := (request_bounds mn req).2
    exact ⟨(hc j).1.2.2.2.1,(bd j).2,(hc j).2.2.1.2.1,by omega⟩
  · intro i j e
    have path := (hc i).2.2.1
    rw [e] at path
    exact ord.injective (self_only (hp j) path).symm
  · intro j
    rcases (hc j).2.2.2 with l|r
    · exact Or.inl ⟨l.1,l.2.2⟩
    · exact Or.inr ⟨r.1,r.2.2⟩

private theorem anchor (t c z : ℕ) :
    ∃ a, ∀ j, MaxPort t c z j → j = a := by
  classical
  by_cases h : ∃ a, MaxPort t c z a
  · obtain ⟨a,p⟩ := h
    exact ⟨a,fun j hj => le_antisymm (p.2 j hj.1) (hj.2 a p.1)⟩
  exact ⟨0,fun j hj => (h ⟨j,hj⟩).elim⟩

/-- At most two allowed pivots have either endpoint below the least
issuer, even when the price itself greatly exceeds its threshold. -/
theorem at_most_two (t c : ℕ) :
    ∃ a b, ∀ j, Allowed t c j → Low t (B j) ∨ Low t (U j) → j=a ∨ j=b := by
  obtain ⟨a,fa⟩ := anchor t c c
  obtain ⟨b,fb⟩ := anchor t c (9*c-1)
  refine ⟨a,b,?_⟩
  intro j ok low
  rcases ok with core | ⟨_,l | r⟩
  · exact (low.elim core.2.1 core.2.2).elim
  · exact Or.inl (fa _ l)
  · exact Or.inr (fb _ r)

private theorem small_lower {j t : ℕ} (h : B j < 8*t+2) : Low t (B j) := by
  unfold B at h
  exact ⟨1+18*j,by omega,by omega,1,4,(lower_rep j).symm⟩

theorem cheap_upper {t c p : ℕ} (ok : Allowed t c p) (small : B p < 8*t+2) :
    ¬Via (Core t c) c (9*c-1) ∧ ¬Low t (U p) ∧
    ((MaxPort t c c p ∧ Via (Core t c) c (U p)) ∨
     (MaxPort t c (9*c-1) p ∧ Via (Core t c) (9*c-1) (U p))) := by
  have lo := small_lower small
  have port {z} (h : MaxPort t c z p) :
      ¬Low t (U p) ∧ Via (Core t c) z (U p) := by
    rcases h.1.2.2 with ⟨path,_⟩ | ⟨path,_⟩
    · exact (h.1.2.1 ((along_core path).mpr lo)).elim
    · exact ⟨fun l => h.1.2.1 ((along_core path).mpr l),path⟩
  rcases ok with core | ⟨sep,l|r⟩
  · exact (core.2.1 lo).elim
  · exact ⟨sep,(port l).1,Or.inl ⟨l,(port l).2⟩⟩
  · exact ⟨sep,(port r).1,Or.inr ⟨r,(port r).2⟩⟩

theorem small_budget (t c : ℕ) :
    ∃ a b, ∀ j m, Allowed t c j → 4*B j ≤ m → m < 32*t+8 →
      (j=a ∨ j=b) ∧ ¬Low t (U j) ∧ ¬Via (Core t c) c (9*c-1) := by
  obtain ⟨a,b,two⟩ := at_most_two t c
  refine ⟨a,b,?_⟩
  intro j m ok bad cap
  have h : B j < 8*t+2 := by omega
  have tip := cheap_upper ok h
  exact ⟨two j ok (Or.inl (small_lower h)),tip.2.1,tip.1⟩

private theorem sharp {p m t c : ℕ} (a : Allowed t c p)
    (im : Issuer m c) (lt : t < m) (bad : 4*B p ≤ m)
    (np : ∀ j, c = B j → ¬SparsePivot j) (h : c ≤ 8*t+2) :
    c = 8*t+2 ∧ OneFamilyComponentMinimum.Joined t (U p) ∧
      ∀ j, OnPath c j → OneFamilyComponentMinimum.Joined t (U j) → j ≤ p := by
  have str (j) (e : OnPath c j) : B j < 8*t+2 :=
    (lt_of_le_of_ne e.2.1 (fun k => np j k.symm e.1)).trans_le h
  have empty (j) (e : Core t c j) : False := e.2.1 (small_lower (str j e.1))
  have prop {P : ℕ → Prop} {x y} (path : Via (Core t c) x y)
      (inv : ∀ v, P v ↔ P (shortcutStep v)) : P x ↔ P y :=
    label_path path inv (fun j e => (empty j e).elim)
  have sp := (request_bounds im.2.1 im.2.2.1).1
  have low (x : ℕ) (hx : c < 8*x+2) : Low x c := by
    have e := TriplingSparsePivotWallet.sparse_index sp
    rw [e] at hx ⊢
    exact small_lower hx
  rcases (cheap_upper a (str p a.forced)).2.2 with ⟨left,path⟩ | ⟨_,path⟩
  · have eq : c = 8*t+2 :=
      le_antisymm h (le_of_not_gt (fun z => left.1.2.1 (low _ z)))
    have hit : OneFamilyComponentMinimum.Joined t c := by
      obtain ⟨k,rfl⟩ : ∃ k, c = B k := ⟨_,TriplingSparsePivotWallet.sparse_index sp⟩
      rw [show t=1+18*k by unfold B at eq; omega]
      exact ⟨1,4,(lower_rep k).symm⟩
    refine ⟨eq,(prop path (joined_step t)).mp hit,?_⟩
    intro j hc hj
    have inv := along_via (A:=Core t c) c
    have st : Via (Core t c) c t := (joined_label inv hit).mpr (.refl _)
    exact left.2 j ⟨hc,left.1.2.1,Or.inr
      ⟨(joined_label inv hj).mp st,small_lower (str j hc)⟩⟩
  · have pos : 0 < B p := by unfold B; omega
    have upper : Low m (U p) := ⟨4*B p-1,by omega,by omega,2,0,upper_rep pos⟩
    exact (im.2.2.2.2.1 ⟨low m (by omega),(prop path (low_eq m)).mpr upper⟩).elim

open TightPivotSelection (Strong)

private theorem strengthen {p m c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (w : Witnesses p m c σ) (j : Fin n) (bad : 4 * B (p (σ j)) ≤ m j)
    (nz : code (c j) (p (σ j)) ≠ 0) : Strong (p (σ j)) (m j) (c j) := by
  classical
  have im : Issuer (m j) (c j) := ⟨(w.heights j).1,(w.heights j).2.1,w.usable j⟩
  have ex : ∃ t, Issuer t (c j) := ⟨_,im⟩
  let t := Nat.find ex
  have it : Issuer t (c j) := Nat.find_spec ex
  have mn (x) (ix : Issuer x (c j)) : t ≤ x := Nat.find_min' ex ix
  obtain ⟨u,gu,mu,bu,hu⟩ := w.local_issuer j
  have bt := lt_of_le_of_lt (mn u ⟨gu,mu,hu⟩) bu
  have lt := bt.trans_le bad
  have np (d) (h : c j = B d) (pd : SparsePivot d) : False := by
    have path := w.forced j
    rw [h] at path
    have he := self_only pd path
    have lo := (w.prices j).1
    rw [he] at h
    omega
  have allow := (sound _).1 t ⟨it,mn⟩ _ nz
  have price : 8*t+2 ≤ c j := by
    by_contra no
    exact no (sharp allow im lt bad np (by omega)).1.ge
  refine ⟨t,it,mn,bt,lt,price,?_,?_⟩
  · rcases it.2.2.2.2.2 with both | rich
    · have up {z : ℕ} (l : Low (t+1) z) : Low (m j) z := by
        obtain ⟨y,py,ly,meet⟩ := l
        exact ⟨y,py,by omega,meet⟩
      exact ((w.usable j).2.2.1 ⟨up both.1,up both.2⟩).elim
    · obtain ⟨a,b,ra,rb,ne,la,lb⟩ := rich
      by_cases e : b = c j
      · exact ⟨a,ra,by omega,by omega⟩
      · exact ⟨b,rb,lb,e⟩
  · intro e
    exact (sharp allow im lt bad np e.le).2

theorem prescribed (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      (∀ j t, Least t (c j) → Allowed t (c j) (p (σ j))) ∧
      ∀ j, 4 * B (p (σ j)) ≤ m j → Strong (p (σ j)) (m j) (c j) := by
  classical
  obtain ⟨m,c,σ,w,r⟩ := chosen false p ord hp
  have nz (j) : code (c j) (p (σ j)) ≠ 0 := by
    rcases r j with v|v
    · simp [Active] at v
    exact v.2.2
  exact ⟨m,c,σ,w,fun j t h => (sound _).1 t h _ (nz j),
    fun j bad => strengthen w j bad (nz j)⟩

/-- In the second selection every minimum that can descend using
its own exclusive prices is served exclusively, with no budget violation.
The remaining owners still use the two-exit rule. An exception needs
a second, smaller issuer that also lacks an exclusive descent. -/
theorem exclusive_selection (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      (∀ j, Escape (m j) → Exclusive (m j) (c j) ∧ m j < 4 * B (p (σ j))) ∧
      (∀ j, ¬ Escape (m j) → ∀ t, Least t (c j) → Allowed t (c j) (p (σ j))) ∧
      ∀ j, 4 * B (p (σ j)) ≤ m j →
        Strong (p (σ j)) (m j) (c j) ∧ ¬Escape (m j) ∧
        ∃ u, Issuer u (c j) ∧ u < 4*B (p (σ j)) ∧ ¬Escape u := by
  classical
  obtain ⟨m,c,σ,w,r⟩ := chosen true p ord hp
  refine ⟨m,c,σ,w,?_,?_,?_⟩
  · intro j h
    rcases r j with v|v
    · exact v.2
    · exact (v.1 ⟨rfl,h⟩).elim
  · intro j h t ht
    rcases r j with v|v
    · exact (h v.1.2).elim
    · exact (sound _).1 t ht _ v.2.2
  · intro j bad
    rcases r j with v|v
    · exact (Nat.not_lt.mpr bad v.2.2).elim
    obtain ⟨u,iu,bu,nu⟩ := v.2.1
    exact ⟨strengthen w j bad v.2.2,fun e => v.1 ⟨rfl,e⟩,u,iu,bu,fun e => nu ⟨rfl,e⟩⟩

/-- A pivot joining the issuer to a lower component can be charged
to any exclusive price whose forced support contains it. -/
theorem escape_of_tip {t a p : ℕ} (ex : Exclusive t a) (forced : OnPath a p)
    (hit : OneFamilyComponentMinimum.Joined t (U p)) (low : Low t (B p)) : Escape t := by
  obtain ⟨y,pos,lt,meets⟩ := low
  have h : Via (Own t) t (U p) :=
    (joined_label (along_via (A:=Own t) t) hit).mp (.refl _)
  have k : Via (Own t) (B p) (U p) :=
    .rel _ _ (Or.inr ⟨p,⟨a,ex,forced⟩,rfl,rfl⟩)
  have q : Via (Own t) t (B p) := .trans _ _ _ h (.symm _ _ k)
  exact ⟨y,pos,lt,(joined_label (along_via (A:=Own t) t) meets).mpr q⟩

theorem not_own_tip {t a p : ℕ} (blocked : ¬ Escape t) (ex : Exclusive t a)
    (hit : OneFamilyComponentMinimum.Joined t (U p)) (small : B p < 8*t+2) :
    ¬OnPath a p :=
  fun f => blocked (escape_of_tip ex f hit (small_lower small))

#print axioms escape_of_tip
#print axioms exclusive_selection
#print axioms at_most_two
#print axioms small_budget
#print axioms prescribed
end CollatzConjecture.GroundedPivotSelection

namespace CollatzConjecture.GroundedPivotSelection.Prices
open TriplingPaperOccupancyCensus
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

def permitted (r : RequestRay) : Bool :=
  decide ((r.sourceBase = 4*r.parentBase-1 ∧ 0 < r.parentBase ∧
           r.sourceStride = 4*r.parentStride) ∨
    (4*r.parentBase ≤ r.sourceBase ∧ 4*r.parentStride ≤ r.sourceStride) ∨
    (8*r.sourceBase+6 ≤ 27*r.parentBase ∧ 8*r.sourceStride ≤ 27*r.parentStride))

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all permitted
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
    (gg.flatten.flatMap readChunk).all permitted = gg.all passGroup := by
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

private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk)) (heads : xs.all permitted = true)
    (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all permitted = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem all_prices : paperRequests.all permitted = true :=
  (congrArg (fun xs : List RequestRay => xs.all permitted) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)

open ActualSparseIncidence

theorem large_source_bound {m c : ℕ} (rq : Request m c) (live : m < 4*c)
    (other : m ≠ 4*c-1) : 8*m+6 ≤ 27*c := by
  obtain ⟨r,mem,t,rfl,rfl⟩ := rq
  have h := List.all_eq_true.mp all_prices r mem
  unfold permitted at h
  unfold source parent at *
  rcases of_decide_eq_true h with ⟨eq,pos,s⟩ | ⟨l,d⟩ | ⟨l,d⟩
  · rw [s,mul_assoc] at other
    omega
  · have ht := Nat.mul_le_mul_right t d
    rw [mul_assoc] at ht
    omega
  · have ht := Nat.mul_le_mul_right t d
    rw [mul_assoc,mul_assoc] at ht
    omega

#print axioms large_source_bound
end CollatzConjecture.GroundedPivotSelection.Prices

namespace CollatzConjecture.GroundedPivotSelection
open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingRankedPivotCore (B U)
open BoundedPivotWitnesses

/-- A price gap at every exception in any selection, before contracting
low components. -/
theorem exception_bound {n : ℕ} {p m c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (w : Witnesses p m c σ) {j : Fin n} (bad : 4*B (p (σ j)) ≤ m j) :
    8*m j + 6 ≤ 27*c j ∧ 32*B (p (σ j)) + 6 ≤ 27*c j := by
  have rq := (w.usable j).1
  have ne := FirstIncidentSparsePivot.not_row_zero
    (w.heights j).2.1 rq (w.forced j) bad
  have h := Prices.large_source_bound rq (w.prices j).1 ne
  exact ⟨h,by omega⟩

/-- Below the stated physical price, every violation permitted by
the new selection lies among two indices depending only on t and C. -/
theorem narrow (t C : ℕ) :
    ∃ a b, ∀ {n : ℕ} {p m c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)},
      Witnesses p m c σ → ∀ j,
      c j = C → Allowed t C (p (σ j)) → 4*B (p (σ j)) ≤ m j →
      27*C < 256*t+70 →
      (p (σ j)=a ∨ p (σ j)=b) ∧ ¬Low t (U (p (σ j))) ∧
        ¬Via (Core t C) C (9*C-1) := by
  obtain ⟨a,b,h⟩ := small_budget t C
  refine ⟨a,b,?_⟩
  intro n p m c σ w j hc ok bad below
  have le := (exception_bound w bad).1
  exact h _ _ ok bad (by omega)

#print axioms exception_bound
#print axioms narrow
end CollatzConjecture.GroundedPivotSelection
