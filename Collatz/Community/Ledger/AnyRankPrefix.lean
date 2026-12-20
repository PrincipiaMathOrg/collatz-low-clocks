import Collatz.Community.Ledger.Row314SharperInterval
import Collatz.Community.Ledger.Row314CriticalTransfer
import Collatz.Community.Ledger.Row314OrbitSource
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0

/-!
The cutoff equivalence of `Row314PairedSeparation.prefix_iff` holds for
EVERY rank `W : ℕ → ℕ`, with no hypothesis at all. A block of `W` is a
valid caller `b` with a shortcut-invariant colour `P` that is paid at every
strictly cheaper caller, fails at `b`, avoids `1`, and has least positive
member `m`.

* `away`: every block minimum is a counterexample (any `W`).
* `exists_block`: every counterexample `n` gives a block with minimum `≤ n`
  (any `W`; the price threshold is the maximum of `W` on the finitely many
  low gates `10+288k` below `196609 n`).
* `prefix_iff`: (all `0<n≤N` reach 1) ↔ (no block with minimum `≤ N`).
* `guarded_prefix_iff`: the same for blocks restricted to any guard `R`
  that every `Active W` caller satisfies (a rank's callback theorem).
* `exists_block_priced`: under `Row314SharperInterval.Capped W` the caller
  costs `W b < A*(196609*n)`, as for the original rank.

So the least block minimum is the least counterexample for every rank:
a successor rank can move which caller carries a block, never shrink
the open link. Distinctness is used nowhere here (it only buys the
one-comparison `Matches` refinement).
-/

namespace CollatzConjecture.AnyRankPrefix

open Row314CriticalTransfer (Valid Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314OrbitSource (Orbit)

/-- A block of the rank `W` at caller `b` with least positive member `m`. -/
def Block (W : ℕ → ℕ) (b m : ℕ) : Prop :=
  Valid b ∧ ∃ P : ℕ → Prop, Inv P ∧ Below W P b ∧ ¬Q P b ∧ ¬P 1 ∧
    0 < m ∧ P m ∧ ∀ k, 0 < k → k < m → ¬P k

variable {W : ℕ → ℕ} {b m n : ℕ}

theorem Block.active (blk : Block W b m) : Active W b := by
  obtain ⟨v,P,inv,below,bad,_⟩ := blk
  exact ⟨v,P,inv,below,bad⟩

/-- Every block minimum is a positive counterexample, for any rank. -/
theorem away (blk : Block W b m) : 0 < m ∧ ¬ReachesOne m := by
  obtain ⟨_,P,inv,_,_,no1,mp,hm,_⟩ := blk
  refine ⟨mp,fun ok => ?_⟩
  obtain ⟨i,eq⟩ := (reachesOne_iff_shortcut m).mp ok
  have stop := (OneFamilyChainEndToEnd.label_iterate inv i m).mp hm
  rw [eq] at stop
  exact no1 stop

/-- Colours paid at every valid caller strictly cheaper than `t` cannot
separate `n` from `1`. -/
def Joined (W : ℕ → ℕ) (n t : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Inv P → (∀ d, Valid d → W d < t → Q P d) → (P n ↔ P 1)

private theorem not_joined_zero (np : 0 < n) (away : ¬ReachesOne n) : ¬Joined W n 0 := by
  intro j
  have one : Orbit n 1 :=
    (j (Orbit n) (Row314OrbitSource.invariant n)
      (fun _ _ lt => (Nat.not_lt_zero _ lt).elim)).mp (Row314OrbitSource.self n)
  apply away
  apply (one.labels OneFamilyChainEndToEnd.reachesOne_shortcut_invariant).mpr
  exact (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩

/-- The low gates below `196609 n` have finitely many prices. -/
private theorem joined_top (W : ℕ → ℕ) (np : 0 < n) :
    Joined W n ((Finset.range (196609*n)).sup (fun k => W (10+288*k)) + 1) := by
  intro P inv paid
  refine EvenCoverCert.invariant_below_of_low0 inv n (fun k lt => ?_) n np le_rfl
  apply paid _ ⟨by omega,by omega⟩
  apply Nat.lt_succ_of_le
  exact Finset.le_sup (f := fun k => W (10+288*k)) (Finset.mem_range.mpr (by omega))

/-- Strip one price layer: the first threshold where `n` joins `1`. -/
private theorem pivot (np : 0 < n) {t : ℕ} (apart : ¬Joined W n 0) (join : Joined W n t) :
    ∃ b P, Valid b ∧ W b < t ∧ Inv P ∧ Below W P b ∧ ¬Q P b ∧ ¬(P n ↔ P 1) := by
  classical
  have ex : ∃ t, Joined W n t := ⟨t,join⟩
  let s := Nat.find ex
  have hs : Joined W n s := Nat.find_spec ex
  have s0 : s ≠ 0 := by
    intro z
    exact apart (z ▸ hs)
  obtain ⟨k,hk⟩ : ∃ k, s = k+1 := ⟨s-1,by omega⟩
  have notk : ¬Joined W n k := Nat.find_min ex (by omega)
  obtain ⟨P,inv,paid,sep⟩ : ∃ P : ℕ → Prop, Inv P ∧ (∀ d, Valid d → W d < k → Q P d) ∧
      ¬(P n ↔ P 1) := by
    by_contra none
    apply notk
    intro P inv paid
    by_contra no
    exact none ⟨P,inv,paid,no⟩
  obtain ⟨b,vb,price,bad⟩ : ∃ b, Valid b ∧ W b = k ∧ ¬Q P b := by
    by_contra none
    apply sep
    apply hs P inv
    intro d vd lt
    rw [hk] at lt
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with eq | lt
    · by_contra no
      exact none ⟨d,vd,eq,no⟩
    exact paid d vd lt
  have st : s ≤ t := Nat.find_min' ex join
  refine ⟨b,P,vb,by omega,inv,fun d dp du lt => paid d ⟨dp,du⟩ (price ▸ lt),bad,sep⟩

/-- Every positive counterexample `n` carries a block of ANY rank `W`
whose minimum is at most `n`. -/
theorem block_below {t : ℕ} (np : 0 < n) (away : ¬ReachesOne n) (join : Joined W n t) :
    ∃ b m, Block W b m ∧ m ≤ n ∧ W b < t := by
  classical
  obtain ⟨b,P,vb,wt,inv,below,bad,sep⟩ :=
    pivot np (not_joined_zero (W := W) np away) join
  -- orient the colour so that it holds at n and fails at 1
  obtain ⟨R,rinv,rbelow,rbad,r1,rn⟩ : ∃ R : ℕ → Prop, Inv R ∧ Below W R b ∧ ¬Q R b ∧
      ¬R 1 ∧ R n := by
    by_cases p1 : P 1
    · refine ⟨fun x => ¬P x,fun x => not_congr (inv x),
        fun d dp du lt => not_congr (below d dp du lt),fun q => bad ?_,
        fun h => h p1,fun pn => sep (iff_of_true pn p1)⟩
      exact not_iff_not.mp q
    · exact ⟨P,inv,below,bad,p1,Classical.byContradiction fun pn => sep (iff_of_false pn p1)⟩
  have ex : ∃ m, 0 < m ∧ R m := ⟨n,np,rn⟩
  refine ⟨b,Nat.find ex,⟨vb,R,rinv,rbelow,rbad,r1,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun k kp lt rk => Nat.find_min ex lt ⟨kp,rk⟩⟩,Nat.find_min' ex ⟨np,rn⟩,wt⟩

theorem exists_block (W : ℕ → ℕ) (np : 0 < n) (away : ¬ReachesOne n) :
    ∃ b m, Block W b m ∧ m ≤ n := by
  obtain ⟨b,m,blk,le,_⟩ := block_below np away (joined_top W np)
  exact ⟨b,m,blk,le⟩

/-- Exact equivalence at each cutoff, for every rank. -/
theorem prefix_iff (W : ℕ → ℕ) (N : ℕ) :
    (∀ n, 0 < n → n ≤ N → ReachesOne n) ↔ (∀ b m, m ≤ N → ¬Block W b m) := by
  constructor
  · intro all b m le blk
    obtain ⟨mp,no⟩ := away blk
    exact no (all m mp le)
  intro none n np le
  by_contra no
  obtain ⟨b,m,blk,mn⟩ := exists_block W np no
  exact none b m (mn.trans le) blk

/-- The same with blocks restricted to any guard that every active caller
of `W` meets (the shape of a rank's callback theorem). -/
theorem guarded_prefix_iff (W : ℕ → ℕ) (R : ℕ → Prop) (callback : ∀ b, Active W b → R b)
    (N : ℕ) :
    (∀ n, 0 < n → n ≤ N → ReachesOne n) ↔ (∀ b m, m ≤ N → R b → ¬Block W b m) := by
  rw [prefix_iff W N]
  exact ⟨fun h b m le _ => h b m le,fun h b m le blk => h b m le (callback b blk.active) blk⟩

/-- Least block minimum = least counterexample: every rank has the same
block minima below any counterexample. -/
theorem least_iff (W : ℕ → ℕ) (m : ℕ) :
    ((∃ b, Block W b m) ∧ ∀ b k, k < m → ¬Block W b k) ↔
    (0 < m ∧ ¬ReachesOne m ∧ ∀ k, 0 < k → k < m → ReachesOne k) := by
  constructor
  · rintro ⟨⟨b,blk⟩,low⟩
    obtain ⟨mp,no⟩ := away blk
    refine ⟨mp,no,fun k kp lt => ?_⟩
    by_contra nk
    obtain ⟨c,r,blk',rk⟩ := exists_block W kp nk
    exact low c r (lt_of_le_of_lt rk lt) blk'
  · rintro ⟨mp,no,low⟩
    obtain ⟨b,r,blk,rm⟩ := exists_block W mp no
    have eq : r = m := by
      rcases rm.eq_or_lt with e | lt
      · exact e
      obtain ⟨rp,nr⟩ := away blk
      exact (nr (low r rp lt)).elim
    subst eq
    exact ⟨⟨b,blk⟩,fun c k lt blk' => (away blk').2 (low k (away blk').1 lt)⟩

/-- Under the interval cap of `Row314SharperInterval` the block caller
costs less than `A*(196609*n)`, as at the original rank. -/
theorem exists_block_priced {W : ℕ → ℕ} (capW : Row314SharperInterval.Capped W)
    (np : 0 < n) (no : ¬ReachesOne n) :
    ∃ b m, Block W b m ∧ m ≤ n ∧ W b < Row314SharperInterval.A*(196609*n) := by
  classical
  have join : Joined W n (Row314SharperInterval.A*(196609*n)) := fun P inv paid =>
    Row314SharperInterval.interval capW inv le_rfl (fun c cp cu lt => paid c ⟨cp,cu⟩ lt) n np le_rfl
  exact block_below np no join


end CollatzConjecture.AnyRankPrefix
