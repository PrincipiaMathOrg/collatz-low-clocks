import Collatz.Community.Ledger.TriplingTierSuccessorRank
import Collatz.Community.Ledger.TriplingProfile313EliminationCore

/-! # Row (3;1,3) at a tier successor: the certificate interface and the rank binding

A cover certificate for the row `118 mod 288` whose gates are of three kinds:

* a helper in one of the classes of a list `U`, below `K B`;
* a parent of the row itself, below `B`;
* any admitted parent below `B / 152`.

`check_sound` turns an accepted certificate into the comparison at `B` from the three matching
families of comparisons (`Hyps`).  `Covers U K a s` is that conclusion for the cell `a + s k`;
`covers_of_check`, `covers_two`, `covers_three` assemble it from certificates checked in separate
files.  `hyps_of_below` supplies `Hyps` from `Below` at
`TriplingTierSuccessorRank.rank bl (118 mod 288) K`, for every class list `bl` at which the row
and the classes of `U` are free.  `collatz_of_cover` then removes the row from the callback of
`bl`: the accepted interval cover of `bl`, a cover of the row, and the comparisons at the other
free parents under `Below` at the successor rank give `ReachesOne n` for all positive `n`.

No certificate is checked in this file and no row is closed by it.  The certificate type, `Q` and
`target_iff` are those of `TriplingProfile313EliminationCore` (@ChristianKudeba); the
relative-cover method is @saahilpatel's and @mali's (findings n-c65d5124ab, n-7da4bddf7e). -/

namespace CollatzConjecture.TriplingProfile313TierCover
open TriplingAffineRoute TriplingTowerForkRoute
open TriplingLowClockTree (NCover)
open TriplingProfile313Elimination (Q Cert target_iff)
open private follow walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The target row (3;1,3). -/
abbrev Target (n : ℕ) : Prop := n % 288 = 118

def inU (U : List (ℕ × ℕ)) (n : ℕ) : Bool := U.any (fun c => n%c.1 == c.2)
def resU (U : List (ℕ × ℕ)) (x : Form) : Bool :=
  U.any (fun c => decide (x.1%c.1=c.2 ∧ x.2%c.1=0))
def resOwn (x : Form) : Bool := decide (x.1%288=118 ∧ x.2%288=0)

/-- A gate at the form `x` for the parent form `pa + ps k`: a helper class below `K` times the
parent, the row itself below the parent, or anything below the parent over 152. -/
def gateOK (U : List (ℕ × ℕ)) (K pa ps : ℕ) (x : Form) : Bool :=
  (resU U x && decide (x.1<K*pa ∧ x.2≤K*ps)) ||
  (resOwn x && decide (x.1<pa ∧ x.2≤ps)) ||
  decide (152*x.1<pa ∧ 152*x.2≤ps)

theorem resU_sound {U : List (ℕ × ℕ)} {x : Form} (h : resU U x=true) (k : ℕ) :
    inU U (value x k)=true := by
  obtain ⟨c,hc,ok⟩ := List.any_eq_true.mp h
  have hm : x.1%c.1=c.2 ∧ x.2%c.1=0 := of_decide_eq_true ok
  apply List.any_eq_true.mpr
  exact ⟨c,hc,by simpa only [beq_iff_eq,value] using test_mod x.1 x.2 k c.1 c.2 hm.1 hm.2⟩

/-- What a certificate may use at the parent `B`. -/
structure Hyps (U : List (ℕ × ℕ)) (K : ℕ) (P : ℕ → Prop) (B : ℕ) : Prop where
  prof : ∀ c, 0<c → c%9=1 → inU U c=true → c<K*B → Q P c
  target : ∀ c, 0<c → c%288=118 → c<B → Q P c
  cheap : ∀ c, 0<c → c%9=1 → 152*c<B → Q P c

theorem gate_sound {U : List (ℕ × ℕ)} {K : ℕ} {P : ℕ → Prop} {pa ps k : ℕ}
    (H : Hyps U K P (pa+ps*k)) (x : Form) (pos : 0<value x k) (adm : value x k%9=1)
    (ok : gateOK U K pa ps x=true) : Q P (value x k) := by
  rcases Bool.or_eq_true_iff.mp ok with h|low
  · rcases Bool.or_eq_true_iff.mp h with u|own
    · obtain ⟨cls,bound⟩ := Bool.and_eq_true_iff.mp u
      have b : x.1<K*pa ∧ x.2≤K*ps := of_decide_eq_true bound
      apply H.prof _ pos adm (resU_sound cls k)
      calc value x k = x.1+x.2*k := rfl
        _ < K*pa+(K*ps)*k := Nat.add_lt_add_of_lt_of_le b.1 (Nat.mul_le_mul_right k b.2)
        _ = K*(pa+ps*k) := by ring
    · obtain ⟨ownClass,small⟩ := Bool.and_eq_true_iff.mp own
      have hc : x.1%288=118 ∧ x.2%288=0 := of_decide_eq_true ownClass
      have sz : x.1<pa ∧ x.2≤ps := of_decide_eq_true small
      apply H.target _ pos (test_mod x.1 x.2 k 288 118 hc.1 hc.2)
      exact Nat.add_lt_add_of_lt_of_le sz.1 (Nat.mul_le_mul_right k sz.2)
  · have sz : 152*x.1<pa ∧ 152*x.2≤ps := of_decide_eq_true low
    apply H.cheap _ pos adm
    calc 152*value x k = 152*(x.1+x.2*k) := rfl
      _ = 152*x.1+(152*x.2)*k := by ring
      _ < pa+ps*k := Nat.add_lt_add_of_lt_of_le sz.1 (Nat.mul_le_mul_right k sz.2)

def leafOK (U : List (ℕ × ℕ)) (K : ℕ) (look : ℕ → List ℕ) (a s l r : ℕ) : Bool :=
  match follow (gateOK U K (118+288*a) (288*s)) (59+144*a,144*s) (look l),
        follow (gateOK U K (118+288*a) (288*s)) (199+486*a,486*s) (look r) with
  | some x,some y => decide (x=y)
  | _,_ => false

def check (U : List (ℕ × ℕ)) (K : ℕ) (look : ℕ → List ℕ) : Cert → ℕ → ℕ → Bool
  | .leaf l r,a,s => leafOK U K look a s l r
  | .two l r,a,s => check U K look l a (2*s) && check U K look r (a+s) (2*s)
  | .three l m r,a,s =>
      check U K look l a (3*s) && check U K look m (a+s) (3*s) &&
        check U K look r (a+2*s) (3*s)

theorem leaf_sound {U : List (ℕ × ℕ)} {K : ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {look : ℕ → List ℕ} {a s l r k : ℕ}
    (h : leafOK U K look a s l r=true) (H : Hyps U K P (118+288*(a+s*k))) :
    Q P (118+288*(a+s*k)) := by
  have eqB : (118+288*a)+(288*s)*k=118+288*(a+s*k) := by ring
  have Ht : Hyps U K P ((118+288*a)+(288*s)*k) := eqB.symm ▸ H
  have gate : ∀ c : Form, 0<value c k → value c k%9=1 →
      gateOK U K (118+288*a) (288*s) c=true →
      (P (value c k) ↔ P (9*value c k-1)) :=
    fun c pc ac ok => gate_sound Ht c pc ac ok
  rw [target_iff hp]
  unfold leafOK at h
  split at h
  · rename_i x y hx hy
    have eq : x=y := of_decide_eq_true h
    have lu := walk_label hp gate _ _ _ hx
    have lv := walk_label hp gate _ _ _ hy
    have vu : value (59+144*a,144*s) k=59+144*(a+s*k) := by
      simp only [value]; ring
    have vv : value (199+486*a,486*s) k=199+486*(a+s*k) := by
      simp only [value]; ring
    rw [vu] at lu
    rw [vv,←eq] at lv
    exact lu.trans lv.symm
  · exact absurd h (by simp)

theorem check_sound {U : List (ℕ × ℕ)} {K : ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (look : ℕ → List ℕ) :
    ∀ (t : Cert) (a s k : ℕ), check U K look t a s=true →
      Hyps U K P (118+288*(a+s*k)) → Q P (118+288*(a+s*k))
  | .leaf l r,a,s,k,h,H => leaf_sound hp h H
  | .two l r,a,s,k,h,H => by
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look l a (2*s) j hl H
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look r (a+s) (2*s) j hr H
  | .three l m r,a,s,k,h,H => by
    obtain ⟨hlm,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp hlm
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look l a (3*s) j hl H
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look m (a+s) (3*s) j hm H
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at H ⊢
      exact check_sound hp look r (a+2*s) (3*s) j hr H

/-- The cell `a + s k` of the row is covered: at each of its parents the comparison follows from
the three families of `Hyps`. -/
def Covers (U : List (ℕ × ℕ)) (K a s : ℕ) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ k : ℕ,
    Hyps U K P (118+288*(a+s*k)) → Q P (118+288*(a+s*k))

theorem covers_of_check {U : List (ℕ × ℕ)} {K : ℕ} {look : ℕ → List ℕ} {t : Cert} {a s : ℕ}
    (h : check U K look t a s=true) : Covers U K a s :=
  fun _ hp k H => check_sound hp look t a s k h H

theorem covers_two {U : List (ℕ × ℕ)} {K a s : ℕ}
    (l : Covers U K a (2*s)) (r : Covers U K (a+s) (2*s)) : Covers U K a s := by
  intro P hp k H
  obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  rcases e with e|e
  · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
    rw [eq] at H ⊢
    exact l P hp j H
  · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
    rw [eq] at H ⊢
    exact r P hp j H

theorem covers_three {U : List (ℕ × ℕ)} {K a s : ℕ}
    (l : Covers U K a (3*s)) (m : Covers U K (a+s) (3*s)) (r : Covers U K (a+2*s) (3*s)) :
    Covers U K a s := by
  intro P hp k H
  obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
  rcases e with e|e|e
  · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
    rw [eq] at H ⊢
    exact l P hp j H
  · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
    rw [eq] at H ⊢
    exact m P hp j H
  · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
    rw [eq] at H ⊢
    exact r P hp j H

/-! ## The rank binding -/

private theorem q_iff {P : ℕ → Prop} {c : ℕ} : Q P c ↔ (P c ↔ P (9*c-1)) := Iff.rfl

/-- `Below` at the successor rank supplies everything a certificate may use. -/
theorem hyps_of_below {bl U : List (ℕ × ℕ)} {K : ℕ} (hK : 0 < K)
    (tfree : ∀ n, Target n → TriplingChargedClassRank.Free bl n)
    (ufree : ∀ c, inU U c=true → TriplingChargedClassRank.Free bl c ∧ ¬Target c)
    {P : ℕ → Prop} {B : ℕ} (tB : Target B)
    (below : TriplingAgreementBelowWith (TriplingTierSuccessorRank.rank bl Target K) P B) :
    Hyps U K P B := by
  refine ⟨fun c pc ac hu lt => ?_, fun c pc hc lt => ?_, fun c pc ac lt => ?_⟩
  · exact q_iff.mpr (below c pc ac
      (TriplingTierSuccessorRank.free_helper tB (ufree c hu).2 (ufree c hu).1 lt))
  · have ac : c%9=1 := by omega
    exact q_iff.mpr (below c pc ac (TriplingTierSuccessorRank.own_helper hK tB hc lt))
  · exact q_iff.mpr (below c pc ac (TriplingTierSuccessorRank.cheap_helper hK tfree tB lt))

/-- A cover of the row closes every parent of the row under `Below` at the successor rank. -/
theorem target_step {bl U : List (ℕ × ℕ)} {K : ℕ} (hK : 0 < K)
    (tfree : ∀ n, Target n → TriplingChargedClassRank.Free bl n)
    (ufree : ∀ c, inU U c=true → TriplingChargedClassRank.Free bl c ∧ ¬Target c)
    (cover : Covers U K 0 1)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (tb : Target b)
    (below : TriplingAgreementBelowWith (TriplingTierSuccessorRank.rank bl Target K) P b) :
    P b ↔ P (9*b-1) := by
  have H := hyps_of_below (U:=U) hK tfree ufree tb below
  obtain ⟨k,e⟩ : ∃ k, b=118+288*(0+1*k) := ⟨b/288,by have t : b%288=118 := tb; omega⟩
  subst e
  exact q_iff.mp (cover P hp k H)

/-- The row leaves the callback of `bl`: the interval cover of `bl`, a cover of the row, and the
other free parents at the successor rank. -/
theorem collatz_of_cover {bl U : List (ℕ × ℕ)} {K : ℕ} (hK : 0 < K)
    (tfree : ∀ n, Target n → TriplingChargedClassRank.Free bl n)
    (ufree : ∀ c, inU U c=true → TriplingChargedClassRank.Free bl c ∧ ¬Target c)
    {t : NCover} (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1=true)
    (cover : Covers U K 0 1)
    (callback : ∀ b, 0<b → b%9=1 → TriplingChargedClassRank.Free bl b → ¬Target b →
      TriplingAgreementBelowWith (TriplingTierSuccessorRank.rank bl Target K) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact TriplingTierSuccessorRank.collatz_of ht hK tfree
    (fun _ _ _ tb below => target_step hK tfree ufree cover hp tb below) callback n pos

/-- The three rows that are free at the Six list: (2;3,5), (3;0,3), (3;1,4). -/
def sixHelpers : List (ℕ × ℕ) := [(576,568),(144,91),(288,82)]

#print axioms check_sound
#print axioms covers_two
#print axioms covers_three
#print axioms hyps_of_below
#print axioms target_step
#print axioms collatz_of_cover
end CollatzConjecture.TriplingProfile313TierCover
