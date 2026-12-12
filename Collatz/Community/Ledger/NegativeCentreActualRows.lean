import Collatz.Community.Ledger.NegativeCentreTwoRows
import Collatz.Community.Ledger.EvenCoverParentDensity

namespace CollatzConjecture.NegativeCentreActualRows
open Function NegativeCentreTwoRows EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree CommonRankParentTail

/-- The common-rank finite classifier accepts both full arithmetic progressions. -/
private theorem contact_of_exact {m B : ℕ} (small : m ≤ 768) (e : Exact m B) :
    Accepted B=true := by
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.any_eq_true.mpr
  refine ⟨m,List.mem_range.mpr (by omega),decide_eq_true (Or.inl e.1)⟩

theorem accepted303 {i : ℕ} (index : i%64=11) : Accepted (91+144*i)=true :=
  contact_of_exact (by decide : 10 ≤ 768) (index303 index).2.2

theorem accepted314 {i : ℕ} (index : i%131072=58246) : Accepted (82+288*i)=true :=
  contact_of_exact (by decide : 22 ≤ 768) (index314 index).2.2.2.2

structure Observation (B : ℕ) : Prop where
  ready : Ready B=false
  accepted : Accepted B=true
  actual_helper : ∀ j ≤ max 768 B.log2,
    let x:=shortcutStep^[j] B
    let c:=10+288*x
    0<c ∧ c%9=1 ∧ c<196609*x ∧ W B<W c

private theorem observe {B a : ℕ} (large : 768≤a) (less : B<2^a) (bp : 0<B)
    (bot : Bottom B) (hit : Accepted B=true)
    (wall : ∀ j ≤ a, B < 4096*shortcutStep^[j] B) : Observation B := by
  have log : B.log2<a := (Nat.log2_lt bp.ne').mpr less
  have bound : max 768 B.log2 ≤ a := max_le large log.le
  refine ⟨?_,hit,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro paid
    obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp paid
    have limit := List.mem_range.mp mem
    have floor:=wall j (by omega)
    have h:=of_decide_eq_true ok
    have price := Nat.mul_le_mul_right (shortcutStep^[j] B) (by decide +kernel : 4096 ≤ budget)
    exact (Nat.not_lt_of_ge (floor.le.trans price)) h.2.2.1
  · intro j le
    let x:=shortcutStep^[j] B
    have floor : B < 4096*x := wall j (le.trans bound)
    have px : 0<x := by omega
    exact EvenCoverStrictPrice.blocked_helper bot px (by change B ≤ 268435456*x;omega)

theorem original303 {a : ℕ} (large : 768≤a) (res : 2^a%9=5) :
    let B:=source 373 a
    ∃ i, B=91+144*i ∧ i%64=11 ∧ Observation B := by
  obtain ⟨i,eq,mod⟩:=placement303 (by omega : 10≤a) res
  dsimp only
  refine ⟨i,eq,mod,observe large ?_ (by omega) (Or.inr (Or.inl (by omega)))
    (eq ▸ accepted303 mod) (survives303 (by omega))⟩
  unfold source
  have p:=Nat.two_pow_pos a
  omega

theorem original314 {a : ℕ} (large : 768≤a) (res : 2^a%9=1) :
    let B:=source 2286 a
    ∃ i, B=82+288*i ∧ i%131072=58246 ∧ Observation B := by
  obtain ⟨i,eq,mod⟩:=placement314 (by omega : 22≤a) res
  dsimp only
  refine ⟨i,eq,mod,observe large ?_ (by omega) (Or.inr (Or.inr (by omega)))
    (eq ▸ accepted314 mod) (survives314 (by omega))⟩
  unfold source
  have p:=Nat.two_pow_pos a
  omega

private theorem period (r t : ℕ) : 2^(r+6*t)%9=2^r%9 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r+6*(t+1)=(r+6*t)+6 by omega,pow_add,Nat.mul_mod,ih]
    change ((2^r%9)*1)%9=2^r%9
    simp

/-- Both genuinely low-row families occur above every parent bound. -/
theorem cofinal (N : ℕ) :
    (∃ i, N<91+144*i ∧ i%64=11 ∧ Observation (91+144*i)) ∧
    (∃ i, N<82+288*i ∧ i%131072=58246 ∧ Observation (82+288*i)) := by
  let t:=N+2287
  have m3 : 2^(773+6*t)%9=5 := (period 773 t).trans (by decide +kernel)
  have m4 : 2^(768+6*t)%9=1 := (period 768 t).trans (by decide +kernel)
  obtain ⟨i,h,mi,good⟩:=original303 (by omega : 768 ≤ 773+6*t) m3
  obtain ⟨j,k,mj,go⟩:=original314 (by omega : 768 ≤ 768+6*t) m4
  have hi : N<source 373 (773+6*t) := by
    have e:=Nat.lt_two_pow_self (n:=773+6*t)
    dsimp [t,source] at e ⊢
    omega
  have hj : N<source 2286 (768+6*t) := by
    have e:=Nat.lt_two_pow_self (n:=768+6*t)
    dsimp [t,source] at e ⊢
    omega
  exact ⟨⟨i,h ▸ hi,mi,h ▸ good⟩,⟨j,k ▸ hj,mj,k ▸ go⟩⟩

open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive in
private theorem tail_value {B a h m p k : ℕ} (size : h+k ≤ a) (offset : m ≤ h) (pp : 0<p)
    (hit : Exact m B) (start : shortcutStep^[h] B=p*2^(a-h)-1) :
    let y:=3^k*p*2^(a-h-k)-1
    shortcutStep^[h+k] B=y ∧ shortcutStep^[h+k] (9*B-1)=y := by
  let u:=p*2^(a-h-k)
  have pu : 0<u := Nat.mul_pos pp (Nat.two_pow_pos _)
  have pow : (2:ℕ)^k*2^(a-h-k)=2^(a-h) := by rw [←pow_add,Nat.add_sub_of_le (by omega : k≤a-h)]
  have split : p*2^(a-h)=2^k*u := by dsimp [u];rw [←pow];ring
  have val : shortcutStep^[h+k] B=3^k*p*2^(a-h-k)-1 := by
    rw [show h+k=k+h by omega,iterate_add_apply,start,split,signedFive_adaptive_odd_run _ _ pu]
    dsimp [u];rw [Nat.mul_assoc]
  have same : shortcutStep^[h+k] (9*B-1)=shortcutStep^[h+k] B := by
    have eq : h+k=(h+k-m)+m := by omega
    rw [eq,iterate_add_apply,iterate_add_apply,hit.1]
  exact ⟨val,same.trans val⟩

theorem lifts303 {a k : ℕ} (size : 18+k≤a) (res : 2^a%9=5) :
    let B:=source 373 a
    let y:=3^k*729*2^(a-18-k)-1
    shortcutStep^[18+k] B=y ∧ shortcutStep^[18+k] (9*B-1)=y := by
  obtain ⟨i,eq,mod⟩:=placement303 (by omega : 10≤a) res
  exact tail_value size (by decide : 10≤18) (by decide : 0<729)
    (eq ▸ (index303 mod).2.2) (prefix303 (by omega))

theorem lifts314 {a k : ℕ} (size : 46+k≤a) (res : 2^a%9=1) :
    let B:=source 2286 a
    let y:=3^k*31381059609*2^(a-46-k)-1
    shortcutStep^[46+k] B=y ∧ shortcutStep^[46+k] (9*B-1)=y := by
  obtain ⟨i,eq,mod⟩:=placement314 (by omega : 22≤a) res
  exact tail_value size (by decide : 22≤46) (by decide : 0<31381059609)
    (eq ▸ (index314 mod).2.2.2.2) (prefix314 (by omega))

end CollatzConjecture.NegativeCentreActualRows
