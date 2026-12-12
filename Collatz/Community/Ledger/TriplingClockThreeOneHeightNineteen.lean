import Mathlib.Tactic.ClearExcept
import Collatz.Community.Ledger.TriplingReceiverLadders
import Collatz.Community.Ledger.TriplingSelectiveScaledRank

namespace CollatzConjecture.TriplingClockThreeOneHeightNineteen
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 1000000

private noncomputable def S := TriplingSelectiveValuationRank.weight

private theorem parent_floor (bl : List (ℕ×ℕ)) (B : ℕ) (outside : B%576≠568) :
    B≤S bl B := by
  unfold S TriplingSelectiveValuationRank.weight
  rw [ite_eq_right outside]
  unfold rank
  split <;> omega

private theorem free_price (bl : List (ℕ×ℕ)) (c : Form) (j : ℕ)
    (allowed : permit bl c=true) : S bl (value c j)≤value c j := by
  exact TriplingSelectiveValuationRank.prices bl c j allowed

private theorem third_price (bl : List (ℕ×ℕ)) (j : ℕ) :
    S bl (146479096+161243136*j)≤16777+18468*j := by
  have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
    (n:=146479096+161243136*j) (a:=11) (b:=4) (q:=883+972*j)
    (by decide) (by decide) (by omega) (by norm_num; omega)
  change S bl (146479096+161243136*j)≤(11+2*4)*(883+972*j) at h
  convert h using 1; ring

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : Form} {w : String} (ok : follow (fun _ => false) x (digits w)=some y) (j : ℕ) :
    P (value x j) ↔ P (value y j) :=
  walk_label hp (afford:=fun _ => false) (k:=j) (by intros; contradiction) (digits w) x y ok

/-- Apply the four-height ladder at 8q and q. The first two 235 prices are bounded
by 24q and 27q. The final two are bounded by 21q and 24q. -/
private theorem height_returns {bl : List (ℕ×ℕ)} {P : ℕ → Prop} {B q : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith (S bl) P B)
    (pos : 0<q) (budget : 27*q<S bl B) :
    (P (524288*q-1) ↔ P (32768*q-1)) ∧ (P (65536*q-1) ↔ P (4096*q-1)) := by
  have pay (n a b : ℕ) (ha : 6≤a) (hb : 2≤b) (grade : a+2*b≤27)
      (form : n+8=2^a*3^b*q) : S bl n<S bl B :=
    (TriplingSelectiveValuationRank.minus_eight_price (bl:=bl) ha hb pos form).trans_lt
      ((Nat.mul_le_mul_right q grade).trans_lt budget)
  have first := TriplingReceiverLadders.minus_one_return hp below (8*q-1)
    (pay _ 20 2 (by decide) (by decide) (by decide) (by norm_num; clear * - pos; omega))
    (pay _ 9 9 (by decide) (by decide) (by decide) (by norm_num; clear * - pos; omega))
  have second := TriplingReceiverLadders.minus_one_return hp below (q-1)
    (pay _ 17 2 (by decide) (by decide) (by decide) (by norm_num; clear * - pos; omega))
    (pay _ 6 9 (by decide) (by decide) (by decide) (by norm_num; clear * - pos; omega))
  rw [show 65535+65536*(8*q-1)=524288*q-1 by clear * - pos; omega,
      show 4095+4096*(8*q-1)=32768*q-1 by clear * - pos; omega] at first
  rw [show 65535+65536*(q-1)=65536*q-1 by clear * - pos; omega,
      show 4095+4096*(q-1)=4096*q-1 by clear * - pos; omega] at second
  exact ⟨first,second⟩

private theorem one_word : follow (fun _ => false) (32767,131072)
    (digits "OOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIII")=some (65535,262144) := by decide +kernel

private def threeGates (c : Form) : Bool :=
  decide (c=(43401214,47775744) ∨ c=(86802427,95551488) ∨ c=(146479096,161243136))

private theorem three_word : follow threeGates (28934143,31850496)
    (digits "OOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIIODGOHHIDIIGHOHOOOOHODDIIIRHHHIII")=some (5425151,5971968) := by decide +kernel

private theorem permitted_index {u v q : ℕ} (shape : 27*u=1+8*v)
    (height : v+1=524288*q) (adm : (2*u)%9=1) (phase : q%4=3) :
    q=883+972*(q/972) := by
  have ur : u=5+9*(u/9) := by clear * - adm; omega
  have sm : 4194304*q=142+243*(u/9) := by
    calc
      4194304*q = 8*(524288*q) := by ring
      _ = 8*(v+1) := by rw [height]
      _ = 27*u+7 := by clear * - shape; omega
      _ = 27*(5+9*(u/9))+7 := congrArg (fun x : ℕ => 27*x+7) ur
      _ = 142+243*(u/9) := by ring
  have hm : (4194304*q)%243=142 := by
    rw [sm]
    norm_num [Nat.add_mod,Nat.mul_mod]
  norm_num [Nat.mul_mod] at hm
  simp only [Nat.mod_mod,show 124%243=124 by decide] at hm
  have finite : ∀ r : Fin 243, (124*r.val)%243=142 → r.val=154 :=
    by decide +kernel
  have r := finite ⟨q%243,Nat.mod_lt _ (by decide)⟩ hm
  change q%243=154 at r
  clear * - r phase
  omega

private theorem lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v q : ℕ} (shape : 27*u=1+8*v) (height : v+1=524288*q) (odd : q%2=1) :
    P u ↔ P (6561*q) := by
  have pre := plain hp (x:=(11,16)) (y:=(20,27)) (w:="OOHO")
    (by decide +kernel) (u/16)
  have tail := plain hp (x:=(262145,524288)) (y:=(6561,13122))
    (w:="OHOHOHOHOHOHOHOHOHHI") (by decide +kernel) (q/2)
  change P (11+16*(u/16)) ↔ P (20+27*(u/16)) at pre
  change P (262145+524288*(q/2)) ↔ P (6561+13122*(q/2)) at tail
  have oddv : v%2=1 := by clear * - height; omega
  have uf : u=11+16*(u/16) := by clear * - shape oddv; omega
  have qf : q=1+2*(q/2) := by clear * - odd; omega
  rw [←uf,show 20+27*(u/16)=262145+524288*(q/2) by clear * - shape height uf qf; omega] at pre
  rw [show 6561+13122*(q/2)=6561*q by clear * - qf; omega] at tail
  exact pre.trans tail

private theorem three_exit {bl : List (ℕ×ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (j : ℕ)
    (hb : B=274338550+301989888*j)
    (floor : B≤S bl B) (below : TriplingAgreementBelowWith (S bl) P B)
    (a : permit bl (43401214,47775744)=true) (b : permit bl (86802427,95551488)=true) :
    P (28934143+31850496*j) ↔ P (5425151+5971968*j) := by
  have fees (c : Form) (ok : threeGates c=true) : S bl (value c j)<S bl B := by
    have cases : c=(43401214,47775744) ∨ c=(86802427,95551488) ∨ c=(146479096,161243136) := by
      simpa only [threeGates,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl
    · have h := free_price bl (43401214,47775744) j a
      change S bl (43401214+47775744*j)≤43401214+47775744*j at h
      change S bl (43401214+47775744*j)<S bl B
      exact h.trans_lt ((by clear * - hb; omega : 43401214+47775744*j<B).trans_le floor)
    · have h := free_price bl (86802427,95551488) j b
      change S bl (86802427+95551488*j)≤86802427+95551488*j at h
      change S bl (86802427+95551488*j)<S bl B
      exact h.trans_lt ((by clear * - hb; omega : 86802427+95551488*j<B).trans_le floor)
    · change S bl (146479096+161243136*j)<S bl B
      have h := third_price bl j
      exact h.trans_lt ((by clear * - hb; omega : 16777+18468*j<B).trans_le floor)
  exact walk_label hp (afford:=threeGates) (k:=j)
    (fun c pos adm ok => below _ pos adm (fees c ok))
    (digits "OOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIIODGOHHIDIIGHOHOOOOHODDIIIRHHHIII")
    (28934143,31850496) (5425151,5971968) three_word

/-- The complete physical comparison at exact height nineteen. Only two ordinary
helper classes are needed, both paid at the same original physical parent. -/
theorem comparison {bl : List (ℕ×ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v q : ℕ}
    (adm : (2*u)%9=1) (shape : 27*u=1+8*v) (height : v+1=524288*q) (odd : q%2=1)
    (below : TriplingAgreementBelowWith (S bl) P (2*u))
    (intv : ∀ n, 0<n → 38*n<2*u → (P n ↔ P 1))
    (a : permit bl (43401214,47775744)=true) (b : permit bl (86802427,95551488)=true) :
    P u ↔ P v := by
  have pos : 0<q := by clear * - odd; omega
  have bound : 27*(2*u)+14=8388608*q := by clear * - shape height; omega
  have outside : (2*u)%576≠568 := by clear * - shape; omega
  have floor := parent_floor bl (2*u) outside
  have price27 : 27*q<S bl (2*u) :=
    (by clear * - bound pos; omega : 27*q<2*u).trans_le floor
  obtain ⟨first,two⟩ := height_returns hp below pos price27
  rw [←show v=524288*q-1 by clear * - height; omega] at first
  have left := (lower hp shape height odd).trans
    (intv (6561*q) (by clear * - pos; omega) (by clear * - bound pos; omega))
  apply left.trans
  apply Iff.symm
  apply first.trans
  by_cases phase : q%4=1
  · have mid := plain hp one_word (q/4)
    change P (32767+131072*(q/4)) ↔ P (65535+262144*(q/4)) at mid
    rw [show 32767+131072*(q/4)=32768*q-1 by clear * - phase; omega,
        show 65535+262144*(q/4)=65536*q-1 by clear * - phase; omega] at mid
    exact mid.trans (two.trans (intv (4096*q-1)
      (by clear * - pos; omega) (by clear * - bound pos; omega)))
  · have ix := permitted_index shape height adm (show q%4=3 by clear * - phase odd; omega)
    have hb : 2*u=274338550+301989888*(q/972) := by clear * - bound ix; omega
    have mid := three_exit hp (q/972) hb floor below a b
    rw [show 32768*q-1=28934143+31850496*(q/972) by clear * - ix; omega]
    exact mid.trans (intv (5425151+5971968*(q/972))
      (by positivity) (by clear * - hb; omega))

/-- Specialization to the common (2;2,4)+(2;2,5) class list. -/
abbrev joint : List (ℕ×ℕ) := [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),
  (288,262),(288,136),(576,172),(576,280),(288,244),(288,28)]

theorem joint_scaled {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v q : ℕ}
    (adm : (2*u)%9=1) (shape : 27*u=1+8*v) (height : v+1=524288*q) (odd : q%2=1)
    (below : TriplingAgreementBelowWith (TriplingSelectiveScaledRank.weight joint) P (2*u))
    (intv : ∀ n, 0<n → 38*n<2*u → (P n ↔ P 1)) : P u ↔ P v := by
  have outside : (2*u)%576≠568 := by clear * - shape; omega
  exact comparison hp adm shape height odd
    (TriplingSelectiveScaledRank.below_selected_outside outside below) intv
    (by decide +kernel) (by decide +kernel)

#print axioms comparison
#print axioms joint_scaled
end CollatzConjecture.TriplingClockThreeOneHeightNineteen
