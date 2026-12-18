import Collatz.Community.Ledger.Ray40ElevenReturn
import Collatz.Community.Ledger.OriginalPaidRayResidual

/- Formalization of @kelvinleung's n-20c3283a3c. The simultaneous chart
and support transfer work for other ordinary equal-clock tails too. -/
namespace CollatzConjecture.Ray40EighteenMerger
open Function
open Ray40IntervalGeometry (buyer terminal deep_endpoints)
open Ray40IntervalCorePrice (old)
open Row314CertifiedBudgetRank (Supports)
open Ray40OddAbsoluteBudget (c prepaid_fixed)
open OriginalPaidRayResidual (Merged)
open Row314PrepaidFrontier (NewPurchase)
open private residue_solution from Collatz.Community.Ledger.Ray40ElevenReturn
open private support_bridge from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private labels_of_meet from Collatz.Community.Ledger.Ray40PricedSelectorFork

set_option maxHeartbeats 4000000

private abbrev chartStep : ℕ := 31381059609
private abbrev chartStart : ℕ := 8938342108

/-- A simultaneous CRT chart for any odd dyadic residue at any depth.
Adapted from @kelvinleung's Ray40ElevenReturn.cofinal_chart. -/
theorem cofinal_chart {d r : ℕ} (dp : 0 < d) (odd : r%2=1) (lt : r<2^d) (k N : ℕ) :
    ∃ v w : ℕ, N≤v ∧ N≤w ∧ 0 < w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧ (3^k*w)%2^d=r := by
  let M : ℕ := 2^d
  have mp : 0 < M := by dsimp only [M]; positivity
  have sp : 0 < chartStep := by decide
  have fst : Nat.Coprime (4^k) chartStep := (by decide : Nat.Coprime 4 chartStep).pow_left k
  have snd : Nat.Coprime (3^k) M := ((by decide : Nat.Coprime 3 2).pow_left k).pow_right d
  have cp : Nat.Coprime chartStep M := (by decide : Nat.Coprime chartStep 2).pow_right d
  obtain ⟨wa,ea⟩ := residue_solution fst sp 8938342107
  obtain ⟨wb,eb⟩ := residue_solution snd mp r
  obtain ⟨w0,ca,cb⟩ := Nat.chineseRemainder cp wa wb
  let w : ℕ := w0+(chartStep*M)*(N+chartStart)
  have extra : Nat.ModEq (chartStep*M) ((chartStep*M)*(N+chartStart)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have congr : Nat.ModEq (chartStep*M) w w0 := by
    simpa only [w,Nat.add_zero] using (Nat.ModEq.refl w0).add extra
  have amod : Nat.ModEq chartStep (4^k*w) 8938342107 :=
    (((congr.of_dvd (dvd_mul_right chartStep M)).trans ca).mul_left (4^k)).trans ea
  have bmod : Nat.ModEq M (3^k*w) r :=
    (((congr.of_dvd (dvd_mul_left M chartStep)).trans cb).mul_left (3^k)).trans eb
  have growing : chartStep*(N+chartStart) ≤ w :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right chartStep mp)).trans (Nat.le_add_left _ _)
  have enough : chartStart+chartStep*N ≤ w := calc
    _ ≤ chartStep*chartStart+chartStep*N := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ sp) _
    _ = chartStep*(N+chartStart) := by ring
    _ ≤ w := growing
  have wp : 0 < w := (Nat.add_pos_left (by decide : 0 < chartStart) _).trans_le enough
  have chartPos : chartStart+chartStep*N ≤ 1+4^k*w :=
    enough.trans ((Nat.le_mul_of_pos_left w (by positivity)).trans (Nat.le_add_left _ _))
  have lower : chartStart ≤ 1+4^k*w := (Nat.le_add_right _ _).trans chartPos
  have xmod : Nat.ModEq chartStep (1+4^k*w) chartStart := (Nat.ModEq.refl 1).add amod
  obtain ⟨v,address⟩ := (Nat.modEq_iff_dvd' lower).mp xmod.symm
  have eq : terminal v=1+4^k*w := by
    change chartStart+chartStep*v = _
    rw [←address]
    exact Nat.add_sub_of_le lower
  have rank : chartStart+chartStep*N ≤ chartStart+chartStep*v := by
    change chartStart+chartStep*N ≤ terminal v
    rw [eq]
    exact chartPos
  have vn : N≤v := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left rank) sp
  have wn : N≤w := (Nat.le_mul_of_pos_left N sp).trans ((Nat.le_add_left _ _).trans enough)
  have two : 2 ∣ M := by
    simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1≤d from dp)
  have parity : (3^k*w)%2=1 := (bmod.of_dvd two).trans (show Nat.ModEq 2 r 1 from odd)
  have wo : w%2=1 := by
    by_contra h
    have e : 2 ∣ w := Nat.dvd_of_mod_eq_zero (by omega)
    have bad : (3^k*w)%2=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right e _)
    omega
  exact ⟨v,w,vn,wn,wp,eq,wo,Eq.trans (show (3^k*w)%2^d=r%2^d from bmod) (Nat.mod_eq_of_lt lt)⟩

/-- An ordinary meeting requires no comparison calls, at any budget. -/
theorem certificates {v : ℕ} (h : Merged (buyer v)) :
    (∀ budget, Supports old (c v) budget) ∧ Supports old (c v) (c v) ∧ NewPurchase (buyer v) := by
  obtain ⟨t,ht⟩ := h
  have free (budget : ℕ) : Supports old (c v) budget := by
    apply (support_bridge v budget).mp
    intro P inv _
    exact labels_of_meet inv ht
  exact ⟨free,free _,(prepaid_fixed (free _)).2.2⟩

/-- The affine calculation from n-20c3283a3c. -/
theorem eighteen_tails (u : ℕ) :
    shortcutStep^[18] (153602+262144*u)=3845+6561*u ∧
    shortcutStep^[18] (460805+786432*u)=3845+6561*u := by
  constructor
  · rw [show 153602+262144*u=153602+2^18*u by rfl,shortcutIterate_add_pow]
    rw [show shortcutStep^[18] 153602=3845 by decide +kernel,
      show shortcutSlope 18 153602=6561 by decide +kernel]
  · rw [show 460805+786432*u=460805+2^18*(3*u) by ring,shortcutIterate_add_pow]
    rw [show shortcutStep^[18] 460805=3845 by decide +kernel,
      show shortcutSlope 18 460805=2187 by decide +kernel]
    ring


/-- The low 17 bits determine the pair immediately before the proposed hit. -/
theorem parent_pair (u : ℕ) :
    shortcutStep^[17] (22530+131072*u)=1129+6561*u ∧
    shortcutStep^[17] (67589+393216*u)=376+2187*u := by
  constructor
  · rw [show 22530+131072*u=22530+2^17*u by rfl,shortcutIterate_add_pow]
    rw [show shortcutStep^[17] 22530=1129 by decide +kernel,
        show shortcutSlope 17 22530=6561 by decide +kernel]
  · rw [show 67589+393216*u=67589+2^17*(3*u) by ring,shortcutIterate_add_pow]
    rw [show shortcutStep^[17] 67589=376 by decide +kernel,
        show shortcutSlope 17 67589=729 by decide +kernel]
    ring

def Hit (t q : ℕ) : Prop := shortcutStep^[t] (1+q) = shortcutStep^[t] (2+3*q)

/-- Exact split at the eighteenth clock, without asserting anything about
later clocks on the other half. -/
theorem split_parent {q : ℕ} (h : q%131072=22529) :
    ¬Hit 17 q ∧ (Hit 18 q ↔ q%262144=153601) := by
  let u := q/131072
  have e : q=22529+131072*u := by dsimp only [u]; omega
  obtain ⟨a,b⟩ := parent_pair u
  have l : shortcutStep^[17] (1+q)=1129+6561*u := by
    rw [show 1+q=22530+131072*u by omega,a]
  have r : shortcutStep^[17] (2+3*q)=376+2187*u := by
    rw [show 2+3*q=67589+393216*u by omega,b]
  unfold Hit
  constructor
  · rw [l,r]
    omega
  · rw [show 18=17+1 by decide,iterate_succ_apply' shortcutStep 17 (1+q),
        iterate_succ_apply' shortcutStep 17 (2+3*q),l,r]
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega

/-- The other child contains a reversed ordinary return to the original
pair type. Its new q has odd slope, so arbitrary dyadic phases lift. -/
theorem return_twenty (u : ℕ) :
    shortcutStep^[20] (546818+1048576*u)=2+3*(3421+6561*u) ∧
    shortcutStep^[20] (1640453+3145728*u)=1+(3421+6561*u) := by
  constructor
  · rw [show 546818+1048576*u=546818+2^20*u by rfl,shortcutIterate_add_pow]
    rw [show shortcutStep^[20] 546818=10265 by decide +kernel,
        show shortcutSlope 20 546818=19683 by decide +kernel]
    ring
  · rw [show 1640453+3145728*u=1640453+2^20*(3*u) by ring,shortcutIterate_add_pow]
    rw [show shortcutStep^[20] 1640453=3422 by decide +kernel,
        show shortcutSlope 20 1640453=2187 by decide +kernel]
    ring

theorem return_iff (t u : ℕ) :
    Hit (t+20) (546817+1048576*u) ↔ Hit t (3421+6561*u) := by
  obtain ⟨a,b⟩ := return_twenty u
  unfold Hit
  rw [iterate_add_apply shortcutStep t 20 (1+(546817+1048576*u)),
      iterate_add_apply shortcutStep t 20 (2+3*(546817+1048576*u)),
      show 1+(546817+1048576*u)=546818+1048576*u by omega,
      show 2+3*(546817+1048576*u)=1640453+3145728*u by omega,a,b]
  exact eq_comm

/-- Pull an arbitrary dyadic phase back through the reversed return. -/
theorem pull {d r : ℕ} (hd : 18≤d) (hr : r<2^d) :
    ∃ s : ℕ, s<2^(d+20) ∧ s%1048576=546817 ∧
      ∀ q : ℕ, q%2^(d+20)=s → ∃ u : ℕ, q=546817+1048576*u ∧
        (3421+6561*u)%2^d=r := by
  let M : ℕ := 2^d
  have large : 3421 ≤ M :=
    (by decide : 3421 ≤ (2:ℕ)^18).trans (Nat.pow_le_pow_right (by decide) hd)
  have mp : 0 < M := by omega
  have cop : Nat.Coprime 6561 M := (by decide : Nat.Coprime 6561 2).pow_right d
  obtain ⟨z,hz⟩ := residue_solution cop mp (r+(M-3421))
  let a := z%M
  have small : a<M := Nat.mod_lt _ mp
  have aeq : Nat.ModEq M a z := Nat.mod_modEq _ _
  have shift : Nat.ModEq M (3421+6561*a) r := by
    have h := (Nat.ModEq.refl 3421).add ((aeq.mul_left 6561).trans hz)
    rw [show 3421+(r+(M-3421))=r+M by omega] at h
    exact h.trans (by simp [Nat.ModEq])
  have power : (2:ℕ)^(d+20)=1048576*M := by
    rw [pow_add]
    exact Nat.mul_comm _ _
  refine ⟨546817+1048576*a,by rw [power]; omega,by omega,?_⟩
  intro q hq
  let b := q / 2^(d+20)
  have h : q=546817+1048576*a+2^(d+20)*b := by
    simpa only [hq,b] using (Nat.mod_add_div q (2^(d+20))).symm
  refine ⟨a+M*b,?_,?_⟩
  · rw [power] at h
    rw [h]
    ring
  · have same : Nat.ModEq M (a+M*b) a := by
      simpa only [Nat.add_zero] using
        (Nat.ModEq.refl a).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M b))
    have modr := ((Nat.ModEq.refl 3421).add (same.mul_left 6561)).trans shift
    exact Eq.trans (show (3421+6561*(a+M*b))%2^d=r%2^d from modr) (Nat.mod_eq_of_lt hr)

/-- Each return adds exactly twenty steps before the first merger. -/
theorem sharp_phase (n : ℕ) :
    ∃ r : ℕ, r<2^(18+20*n) ∧ r%131072=22529 ∧
      ∀ q : ℕ, q%2^(18+20*n)=r → ¬Hit (17+20*n) q ∧ Hit (18+20*n) q := by
  induction n with
  | zero =>
    refine ⟨153601,by decide,by decide,?_⟩
    intro q hq
    change q%262144=153601 at hq
    have h := split_parent (q:=q) (by omega)
    exact ⟨h.1,h.2.mpr hq⟩
  | succ n ih =>
    obtain ⟨r,hr,_,tail⟩ := ih
    obtain ⟨s,hs,hres,back⟩ := pull (d:=18+20*n) (by omega) hr
    rw [show 18+20*(n+1)=18+20*n+20 by omega,
        show 17+20*(n+1)=17+20*n+20 by omega]
    refine ⟨s,hs,by omega,?_⟩
    intro q hq
    obtain ⟨u,rfl,hu⟩ := back q hq
    rw [return_iff,return_iff]
    exact tail _ hu

theorem hit_iff {k v w : ℕ} (hk : 0<k) (addr : terminal v=1+4^k*w) (t : ℕ) :
    shortcutStep^[33+2*k+t] (buyer v) = shortcutStep^[33+2*k+t] (9*buyer v-1) ↔
      Hit t (3^k*w) := by
  obtain ⟨lo,hi⟩ := deep_endpoints hk addr
  unfold Hit
  rw [Nat.add_comm (33+2*k) t,iterate_add_apply shortcutStep t (33+2*k) (buyer v),
      iterate_add_apply shortcutStep t (33+2*k) (9*buyer v-1),lo,hi,
      pow_succ' (3:ℕ) k,Nat.mul_assoc]

theorem merged {k v w : ℕ} (hk : 0<k) (addr : terminal v=1+4^k*w)
    (res : (3^k*w)%262144=153601) :
    shortcutStep^[33+2*k+18] (buyer v) = shortcutStep^[33+2*k+18] (9*buyer v-1) ∧
    Merged (buyer v) ∧ Supports old (c v) (c v) ∧ NewPurchase (buyer v) := by
  have eq : 3^k*w = 153601+262144*((3^k*w)/262144) := by
    simpa only [res] using (Nat.mod_add_div (3^k*w) 262144).symm
  have meet : shortcutStep^[18] (1+3^k*w) = shortcutStep^[18] (2+3*(3^k*w)) := by
    obtain ⟨a,b⟩ := eighteen_tails ((3^k*w)/262144)
    rw [show 1+3^k*w=153602+262144*((3^k*w)/262144) by omega,
        show 2+3*(3^k*w)=460805+786432*((3^k*w)/262144) by omega,a,b]
  have hit := (hit_iff hk addr 18).mpr meet
  have m : Merged (buyer v) := ⟨_,hit⟩
  exact ⟨hit,m,(certificates m).2⟩

theorem cofinal {k : ℕ} (hk : 0<k) (N : ℕ) :
    ∃ v w : ℕ, N≤v ∧ N≤w ∧ 0<w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧
    (3^k*w)%262144=153601 ∧ Merged (buyer v) ∧
    Supports old (c v) (c v) ∧ NewPurchase (buyer v) := by
  obtain ⟨v,w,vn,wn,wp,addr,wo,res⟩ :=
    cofinal_chart (d:=18) (r:=153601) (by decide) (by decide) (by decide) k N
  exact ⟨v,w,vn,wn,wp,addr,wo,res,(merged hk addr res).2⟩

theorem cofinal_sharp {k : ℕ} (hk : 0<k) (n N : ℕ) :
    ∃ v w : ℕ, N≤v ∧ N≤w ∧ 0<w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧
      (3^k*w)%131072=22529 ∧
      shortcutStep^[33+2*k+(17+20*n)] (buyer v) ≠
        shortcutStep^[33+2*k+(17+20*n)] (9*buyer v-1) ∧
      shortcutStep^[33+2*k+(18+20*n)] (buyer v) =
        shortcutStep^[33+2*k+(18+20*n)] (9*buyer v-1) ∧
      Merged (buyer v) ∧ Supports old (c v) (c v) ∧ NewPurchase (buyer v) := by
  obtain ⟨r,lt,lo,tail⟩ := sharp_phase n
  obtain ⟨v,w,vn,wn,wp,addr,wo,res⟩ :=
    cofinal_chart (d:=18+20*n) (r:=r) (by omega) (by omega) lt k N
  have div : 131072 ∣ (2:ℕ)^(18+20*n) :=
    Nat.pow_dvd_pow 2 (show 17≤18+20*n by omega)
  have same : Nat.ModEq (2^(18+20*n)) (3^k*w) r :=
    Eq.trans res (Nat.mod_eq_of_lt lt).symm
  have parent : (3^k*w)%131072=22529 := Eq.trans (show (3^k*w)%131072=r%131072 from same.of_dvd div) lo
  obtain ⟨miss,hit⟩ := tail _ res
  have equal := (hit_iff hk addr _).mpr hit
  have m : Merged (buyer v) := ⟨_,equal⟩
  exact ⟨v,w,vn,wn,wp,addr,wo,parent,mt (hit_iff hk addr _).mp miss,equal,m,(certificates m).2⟩

#print axioms parent_pair
#print axioms split_parent
#print axioms return_twenty
#print axioms return_iff
#print axioms pull
#print axioms sharp_phase
#print axioms hit_iff
#print axioms cofinal_sharp
#print axioms cofinal_chart
#print axioms certificates
#print axioms eighteen_tails
#print axioms merged
#print axioms cofinal
end CollatzConjecture.Ray40EighteenMerger
