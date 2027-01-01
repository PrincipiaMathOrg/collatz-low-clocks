import Collatz.Community.Ledger.PairedSignedOddMinima
import Collatz.Community.Ledger.PairedTernaryVisits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Determine the minimum joint odd count at two exact signed endpoints.
Every fixed binary phase visits the unique attaining class once per
177147 repetitions. No assumption bounds the two visitor lengths. -/

namespace CollatzConjecture.NegBarrier.Joint
open Function PairedInitialClocks PairedSuffix

private def Small (d : ℕ) : Prop := d<17 ∨ d=19 ∨ d=22 ∨ d=28

private theorem step_small {d : ℕ} (hs : Small d) : Small (F d) := by
  unfold Small at *
  unfold F
  split <;> omega

private theorem outside {i : ℕ} (hi : i<11) : ¬Small (d i) := by
  have table : ∀ i : Fin 11, ¬ (d i.val<17 ∨ d i.val=19 ∨ d i.val=22 ∨ d i.val=28) := by
    decide +kernel
  exact table ⟨i,hi⟩

private theorem potential {L D : ℕ} (ok : ¬Small (F^[L] D)) :
    ¬Small D ∧ W D + 11*odds F L D ≤ W (F^[L] D)+7*L := by
  induction L generalizing D with
  | zero => exact ⟨ok,by simp [odds]⟩
  | succ j ih =>
    rw [iterate_succ_apply] at ok
    obtain ⟨nxt,rest⟩ := ih ok
    have bad : ¬Small D := fun h => nxt (step_small h)
    have step := gain (by unfold Small at bad; omega : 17 ≤ D)
    rw [iterate_succ_apply,odds]
    exact ⟨bad,by omega⟩

private theorem odds_le (f : ℕ → ℕ) (L y : ℕ) : odds f L y ≤ L := by
  induction L generalizing y with
  | zero => simp [odds]
  | succ j ih =>
    rw [odds]
    have := ih (f y)
    omega

private theorem walk_eq (j x : ℕ) : walk j x = (F^[j] x, odds F j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [walk, iterate_succ_apply, odds]
    by_cases ev : x%2=0
    · have hx : F x = x/2 := by rw [F, ite_eq_left ev]
      rw [ite_eq_left ev, hx, ev, Nat.add_zero, ih]
    · have hx : F x = (3*x-1)/2 := by rw [F, ite_eq_right ev]
      rw [ite_eq_right ev, hx, show x%2=1 by omega, ih]

private theorem odds_append (j r x : ℕ) :
    odds F (j+r) x = odds F j (F^[r] x) + odds F r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, odds, ih, iterate_succ_apply, odds, add_assoc]

private theorem period_to_one {x n : ℕ} (loop : F^[33] x=x)
    (last : F^[n] x=1) : x=1 := by
  have repeats (t : ℕ) : F^[33*t] x=x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, iterate_add_apply, loop, ih]
  have ones (t : ℕ) : F^[t] 1=1 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply, show F 1=1 by rfl, ih]
  have h := repeats n
  rw [show 33*n=32*n+n by omega, iterate_add_apply, last, ones] at h
  exact h.symm

private theorem ones_odds (t : ℕ) : odds F t 1=t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [odds, show F 1=1 by rfl, ih]

private theorem prefix_rate (r y a : ℕ) (p : odds shortcutStep r y ≤ a) :
    2^(max r a)*(shortcutStep^[r] y+1) ≤ 3^a*(y+2^(r-a)) := by
  induction r generalizing y a with
  | zero =>
    simp only [zero_le, max_eq_right, Nat.zero_sub, pow_zero, iterate_zero_apply]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  | succ r ih =>
    rw [odds] at p
    rw [iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · rw [h, Nat.add_zero, shortcutStep_of_mod_two_eq_zero h] at p
      rw [shortcutStep_of_mod_two_eq_zero h]
      have prev := ih _ _ p
      by_cases long : a ≤ r
      · rw [show max (r+1) a = max r a + 1 by omega, pow_succ', mul_assoc]
        refine (Nat.mul_le_mul_left 2 prev).trans ?_
        rw [mul_left_comm 2]
        apply Nat.mul_le_mul_left
        rw [show r+1-a=r-a+1 by omega, pow_succ']
        omega
      · rw [show max (r+1) a = max r a by omega, show r+1-a=r-a by omega]
        exact prev.trans (Nat.mul_le_mul_left _ (by omega))
    · rw [h, shortcutStep_of_mod_two_eq_one h] at p
      rw [shortcutStep_of_mod_two_eq_one h]
      cases a with
      | zero => omega
      | succ a =>
        have prev := ih _ a (Nat.le_of_succ_le_succ p)
        rw [show max (r+1) (a+1) = max r a + 1 by omega, pow_succ', mul_assoc,
          Nat.succ_sub_succ_eq_sub, pow_succ' 3, mul_assoc]
        refine (Nat.mul_le_mul_left 2 prev).trans ?_
        rw [mul_left_comm 2 (3^a), mul_left_comm 3 (3^a)]
        apply Nat.mul_le_mul_left
        have := Nat.two_pow_pos (r-a)
        omega

private theorem wide_ineq {q r b y z D a l c : ℕ} (p : odds shortcutStep r y ≤ a)
    (hit : shortcutStep^[r] y=z) (eq : z+D=2^b*(44486+3^13*q))
    (offset : 32*D ≤ 2^b*(44486+3^13*q)) (low : l ≤ b) (high : c ≤ r-a+b) :
    ∃ T N V : ℕ, 2^a*(V+N) ≤ 3^a*(y+N) ∧ 31*T ≤ 32*V ∧
      2^l*44486*N ≤ T ∧ 2^c*(44486+3^13*q) ≤ T := by
  let j := r-a
  let x := 44486+3^13*q
  refine ⟨2^(j+b)*x, 2^j, 2^j*z, ?_, ?_, ?_, ?_⟩
  · have rate := prefix_rate r y a p
    rw [hit, show max r a = a+j by unfold j; omega, pow_add, mul_assoc,
      Nat.mul_add (2^j), mul_one] at rate
    exact rate
  · have lo : 31*(2^b*x) ≤ 32*z := by unfold x; omega
    have h := Nat.mul_le_mul_left (2^j) lo
    rw [mul_left_comm (2^j) 31, ← mul_assoc (2^j), ← pow_add, mul_left_comm (2^j) 32] at h
    exact h
  · rw [Nat.mul_comm _ (2^j), ← Nat.mul_assoc, ← Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by unfold x; omega)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) high)

private theorem wide_digit {C D q : ℕ} (div : D%3 ≠ 0) (res : (C+D*q)%3 = 2) :
    q%3 = if C%3 = 2 then 0 else if (C+D)%3 = 2 then 1 else 2 := by
  rw [Nat.add_mod, Nat.mul_mod] at res
  rcases (show q%3 = 0 ∨ q%3 = 1 ∨ q%3 = 2 by omega) with h | h | h <;>
    rw [h] at res <;> split_ifs <;> omega

private theorem wide_odds (r y : ℕ) : odds shortcutStep r y ≤ r := by
  induction r generalizing y with
  | zero => simp [odds]
  | succ r ih =>
    rw [odds]
    exact Nat.add_le_add (ih _) (by omega)

private theorem wide_growth {r y z : ℕ} (cost : odds shortcutStep r y ≤ z) :
    2^z * (shortcutStep^[r] y + 1) ≤ 3^z * (y+1) := by
  induction r generalizing y z with
  | zero => exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) z)
  | succ r ih =>
    rw [odds] at cost
    rw [iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one y with ev | od
    · refine (ih (z := z) (y := shortcutStep y) (by omega)).trans
        (Nat.mul_le_mul_left _ ?_)
      rw [shortcutStep_of_mod_two_eq_zero ev]
      omega
    · cases z with
      | zero => omega
      | succ z =>
        have step : 2*(shortcutStep y+1) = 3*(y+1) := by
          rw [shortcutStep_of_mod_two_eq_one od]
          omega
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
        refine (Nat.mul_le_mul_left 2 (ih (z := z) (y := shortcutStep y) (by omega))).trans ?_
        rw [Nat.mul_left_comm 2, step, Nat.mul_left_comm (3^z) 3]

private theorem wide_cut {r y z A S C D q : ℕ}
    (cut : 3^z*A < 2^z*C ∧ 3^z*S ≤ 2^z*D) (cost : odds shortcutStep r y ≤ z)
    (hit : shortcutStep^[r] y = C+D*q) : A + S*q ≤ y := by
  by_contra! small
  have growth := wide_growth cost
  rw [hit] at growth
  have below : 3^z*(A+S*q) < 2^z*(C+D*q) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc _ S, ← Nat.mul_assoc _ D]
    exact Nat.add_lt_add_of_lt_of_le cut.1 (Nat.mul_le_mul_right q cut.2)
  have le := growth.trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt small))
  exact below.not_ge ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans le)

private theorem offset_bound {H b n q e D d : ℕ}
    (big : 40 ≤ e) (pn : 0 < n) (hd : d≤136)
    (eq : 2^H*n=44486+3^13*q) (cost' : 2^(e+4)*D ≤ 2^(H+b)*d) :
    32*D ≤ 2^b*(44486+3^13*q) := by
  have est := tiny_offset cost' hd big (le_refl _) pn
  rw [Nat.sub_self,pow_zero,one_mul,pow_add,mul_right_comm,eq,mul_comm _ (2^b)] at est
  exact est

private theorem sharp_odds (j z b : ℕ) :
    odds shortcutStep j (2^j*z+b) = odds shortcutStep j b := by
  induction j generalizing z b with
  | zero => rfl
  | succ j ih =>
    have splitAt : 2^(j+1)*z+b = 2^1*(2^j*z)+b := by ring
    have step : shortcutStep (2^(j+1)*z+b) =
        2^j*(oddFactor 1 b*z)+shortcutStep b := by
      rw [splitAt]
      change shortcutStep^[1] (2^1*(2^j*z)+b) = _
      rw [affine, mul_left_comm (oddFactor 1 b)]
      rfl
    rw [odds, odds, step, ih, splitAt]
    omega

private theorem sharp_add (j r x : ℕ) :
    odds shortcutStep (j+r) x =
      odds shortcutStep j (shortcutStep^[r] x) + odds shortcutStep r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, odds, ih, iterate_succ_apply, odds, add_assoc]

private theorem sharp_slope (j x : ℕ) :
    oddFactor j x = 3^(odds shortcutStep j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [oddFactor, odds, ih, pow_add]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]

private theorem sharp_phase {l i x U : ℕ} (hi : i<11) (pos : 0 < U)
    (start : x+41=3*2^(11*l+i)*U) :
    odds shortcutStep (11*l+i) x = 7*l+k i := by
  have a := phase hi pos start
  have b := phase (l:=l) (x:=2^(11*l+i)*3+x) hi (show 0 < U+1 by omega)
    (by rw [add_assoc, start]; ring)
  rw [affine, sharp_slope, mul_add (3^_) U 1, mul_one] at b
  rw [pow_succ] at a b
  apply (Nat.pow_right_inj (by decide : 1 < (3:ℕ))).mp
  omega

private theorem special32 {x z : ℕ} (hx : x+165 = 2^32*z) :
    shortcutStep^[32] x + 41 = 3^19*z ∧ odds shortcutStep 32 x=19 := by
  norm_num at hx
  rw [show x = 2^32*(z-1)+4294967131 by norm_num; omega, affine, sharp_odds,
    show oddFactor 32 4294967131 = 1162261467 by decide +kernel,
    show shortcutStep^[32] 4294967131 = 1162261426 by decide +kernel]
  exact ⟨by omega, by decide +kernel⟩

end CollatzConjecture.NegBarrier.Joint


namespace CollatzConjecture.NegBarrier.Joint
open Function PairedInitialClocks

theorem joint_bound_t {q r b y z D : ℕ} (p : odds shortcutStep r y ≤ 20)
    (hit : shortcutStep^[r] y=z) (small : y < t q) (eq : z+D=2^b*(44486+3^13*q))
    (offset : 32*D ≤ 2^b*(44486+3^13*q)) (low : 4 ≤ b) : b≤14 ∧ r+b≤34 := by
  by_contra bad
  obtain ⟨T,N,V,rate,lo,err,lead⟩ :=
    wide_ineq p hit eq offset low (by omega : 15 ≤ r-20+b)
  unfold t at small
  omega

theorem joint_bound_m {q r b y z D : ℕ} (p : odds shortcutStep r y ≤ 24)
    (hit : shortcutStep^[r] y=z) (small : y < m q) (eq : z+D=2^b*(44486+3^13*q))
    (offset : 32*D ≤ 2^b*(44486+3^13*q)) (low : 7 ≤ b) : b≤20 ∧ r+b≤44 := by
  by_contra bad
  obtain ⟨T,N,V,rate,lo,err,lead⟩ :=
    wide_ineq p hit eq offset low (by omega : 21 ≤ r-24+b)
  unfold m at small
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem joint_settled : ∀ d : Fin 1025, (walk 133 d.val).1 = (walk 100 d.val).1 := by
  decide +kernel

theorem joint_stable {d : ℕ} (hd : d≤1024) : F^[133] d = F^[100] d := by
  have h : (walk 133 d).1 = (walk 100 d).1 := joint_settled ⟨d, by omega⟩
  simpa only [walk_eq] using h

end CollatzConjecture.NegBarrier.Joint

namespace CollatzConjecture.NegBarrier.Joint
open Function PairedInitialClocks PairedSuffix

theorem cutT_ok {H b D : ℕ} (big : 16384 ≤ H) (small : D≤1024)
    (endpt : F^[H+b] D=1) (odd : odds F (H+b) D=H+4) : cutT b D=true := by
  have loop : F^[33] (F^[100] D) = F^[100] D := by
    rw [← iterate_add_apply]
    exact joint_stable small
  have splitAt : H+b=H+b-100+100 := by omega
  rw [splitAt, iterate_add_apply] at endpt
  have hit := period_to_one loop endpt
  rw [splitAt, odds_append, hit, ones_odds] at odd
  simp only [cutT, walk_eq, decide_eq_true_eq]
  exact ⟨hit, by omega⟩


def A0 (right : Bool) : ℕ := if right then 3374331 else 394983
def S0 (right : Bool) : ℕ := if right then 120932352 else 14155776

def Good (right : Bool) (q : ℕ) : Prop :=
  if right then ¬ (q%81 = 74 ∨ q%81 = 73 ∨ q%81 = 32 ∨ q%81 = 11 ∨ q%81 = 20 ∨ q%81 = 72)
  else q%81 = 74 ∨ q%81 = 73 ∨ q%81 = 32 ∨ q%81 = 11 ∨ q%81 = 20 ∨ q%81 = 72

instance instDecidableGood (right : Bool) (q : ℕ) : Decidable (Good right q) := by
  unfold Good
  split <;> infer_instance

def Suitable (right : Bool) (x : ℕ) : Prop :=
  ∃ q, x = A0 right + S0 right*q ∧ Good right q

def jointAllowed (right : Bool) (A S : ℕ) : Bool :=
  decide (S % (81*S0 right) = 0 ∧ A0 right ≤ A ∧ (A-A0 right) % S0 right = 0 ∧
    Good right ((A-A0 right)/S0 right))

/-- Every point of an accepted affine ray belongs to the chosen classes. -/
private theorem jointAllowed_spec {right : Bool} {A S : ℕ}
    (ok : jointAllowed right A S = true) (q : ℕ) : Suitable right (A + S*q) := by
  unfold jointAllowed at ok
  obtain ⟨stride,lo,res,good⟩ := of_decide_eq_true ok
  obtain ⟨t,st⟩ := Nat.dvd_of_mod_eq_zero stride
  let w := (A-A0 right)/S0 right
  have base : A = A0 right + S0 right*w := by
    have h := Nat.mod_add_div (A-A0 right) (S0 right)
    rw [res,zero_add] at h
    unfold w
    rw [h,Nat.add_sub_of_le lo]
  refine ⟨w + 81*(t*q), ?_, ?_⟩
  · rw [st,base]
    ring
  · change Good right w at good
    unfold Good at good ⊢
    simpa only [Nat.add_mul_mod_self_left] using good

def exceptional (right : Bool) (A S : ℕ) : Bool :=
  decide (right = true ∧ (A = 16543549127931 ∨ A = 17973936987387) ∧ S = 21422803359744)

def Exact (right : Bool) (x : ℕ) : Prop :=
  right = true ∧ ∃ u, x = 16543549127931 + 21422803359744*u ∨
    x = 17973936987387 + 21422803359744*u

private theorem exceptional_spec {right : Bool} {A S : ℕ}
    (ok : exceptional right A S = true) (q : ℕ) : Exact right (A + S*q) := by
  unfold exceptional at ok
  obtain ⟨rfl,h,rfl⟩ := of_decide_eq_true ok
  exact ⟨rfl,q,by rcases h with rfl|rfl <;> simp⟩

def jointRay (right : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | A, S, 0, b, C, D =>
    (decide (1146617856 ≤ S) && (jointAllowed right A S ||
      (decide (b = 0) && exceptional right A S))) || decide (A ≤ C ∧ S ≤ D)
  | A, S, f+1, b, C, D =>
    (decide (1146617856 ≤ S) && (jointAllowed right A S ||
      (decide (b = 0) && exceptional right A S))) ||
      (let z := min (f+1) b
       if 3^z*A < 2^z*C ∧ 3^z*S ≤ 2^z*D then true else
         decide (A ≤ C ∧ S ≤ D) && jointRay right A S f b (2*C) (2*D) &&
           (if b = 0 then true else if D%3 = 0 then
              if C%3 = 2 then jointRay right A S f (b-1) ((2*C-1)/3) (2*D/3) else true
            else
              let e := if C%3 = 2 then 0 else if (C+D)%3 = 2 then 1 else 2
              jointRay right (A+S*e) (3*S) f (b-1) ((2*(C+D*e)-1)/3) (2*D)))

theorem joint_sound {right : Bool} {A S budget fuel C D r y q : ℕ}
    (ok : jointRay right A S fuel budget C D = true)
    (steps : r ≤ fuel) (cost : odds shortcutStep r y ≤ budget)
    (hit : shortcutStep^[r] y = C+D*q) :
    A + S*q ≤ y ∨ Suitable right (A + S*q) ∨
      odds shortcutStep r y = budget ∧ Exact right (A + S*q) := by
  induction fuel generalizing A S budget C D r q with
  | zero =>
    simp only [jointRay, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at ok
    rcases ok with ⟨_,allow | ⟨zero,exc⟩⟩ | ok
    · exact Or.inr (Or.inl (jointAllowed_spec allow q))
    · exact Or.inr (Or.inr ⟨by omega,exceptional_spec exc q⟩)
    obtain rfl : r = 0 := by omega
    change y = C+D*q at hit
    exact Or.inl (hit.symm ▸ Nat.add_le_add ok.1 (Nat.mul_le_mul_right q ok.2))
  | succ f ih =>
    simp only [jointRay, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at ok
    rcases ok with ⟨_,allow | ⟨zero,exc⟩⟩ | ok
    · exact Or.inr (Or.inl (jointAllowed_spec allow q))
    · exact Or.inr (Or.inr ⟨by omega,exceptional_spec exc q⟩)
    split at ok
    · exact Or.inl (wide_cut ‹_› (le_min ((wide_odds r y).trans steps) cost) hit)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨root,even⟩,odd⟩ := ok
    cases r with
    | zero =>
      change y = C+D*q at hit
      exact Or.inl (hit.symm ▸ Nat.add_le_add root.1 (Nat.mul_le_mul_right q root.2))
    | succ r =>
      rw [odds_succ_end] at cost ⊢
      rw [iterate_succ_apply'] at hit
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[r] y) with ev | od
      · rw [shortcutStep_of_mod_two_eq_zero ev] at hit
        rw [ev,Nat.add_zero]
        refine ih (r := r) even (by omega) (by omega) ?_
        rw [mul_assoc]
        omega
      · rw [shortcutStep_of_mod_two_eq_one od] at hit
        rw [od, show (odds shortcutStep r y + 1 = budget) ↔
          (odds shortcutStep r y = budget-1) by omega]
        rw [ite_eq_right (by omega : budget ≠ 0)] at odd
        split at odd
        next div =>
          have scale : 2*D/3*q*3 = 2*(D*q) := by
            rw [Nat.mul_right_comm, Nat.div_mul_cancel
              (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero div) 2), mul_assoc]
          have residue : C%3 = 2 := by omega
          rw [ite_eq_left residue] at odd
          exact ih (r := r) odd (by omega) (by omega) (by omega)
        next div =>
          let e := if C%3 = 2 then 0 else if (C+D)%3 = 2 then 1 else 2
          have digit : q%3 = e := wide_digit div (by omega : (C+D*q)%3 = 2)
          have rep : q = e + 3*(q/3) := by rw [← digit, Nat.mod_add_div]
          have refine_ray (T U : ℕ) : T+U*q = T+U*e + 3*(U*(q/3)) := by
            calc
              T+U*q = T+U*(e + 3*(q/3)) := congrArg (fun k => T+U*k) rep
              _ = T+U*e + 3*(U*(q/3)) := by ring
          rw [refine_ray A S, ← Nat.mul_assoc 3 S]
          refine ih (r := r) odd (by omega) (by omega) ?_
          change shortcutStep^[r] y = (2*(C+D*e)-1)/3 + 2*D*(q/3)
          rw [refine_ray C D] at hit
          rw [Nat.mul_assoc 2 D]
          omega

def prune (x : ℕ) (ok ray : Bool) : Bool :=
  if x ≤ 200 then !ok || ray else ray || !ok

private theorem prune_true (x : ℕ) (ray : Bool) : prune x true ray = ray := by
  unfold prune
  split <;> simp

def jointSweep (valid : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, C, S, _, n, hi, _ =>
    if n=0 then prune hi (valid hi) (jointRay true 3374331 120932352 0 k C S)
    else decide (3374331 ≤ C ∧ 120932352 ≤ S)
  | f+1, k, C, S, P, n, hi, J =>
    if n=0 then prune hi (valid hi) (jointRay true 3374331 120932352 (f+1) k C S)
    else
      let z := min (f+1) k
      if 3^z*3374331 < 2^z*C ∧ 3^z*120932352 ≤ 2^z*S then true else
        decide (3374331 ≤ C ∧ 120932352 ≤ S) &&
        jointSweep valid f k (2*C) (2*S) (2*P) n hi J &&
        (if k=0 then true else
          let e := if C%3=2 then 0 else if (C+P)%3=2 then 1 else 2
          decide (P%3≠0 ∧ S%3=0) &&
            (if e ≤ n then jointSweep valid f (k-1) ((2*(C+P*e)-1)/3)
              (2*S/3) (2*P) ((n-e)/3) (hi-J*e) (3*J) else true))

/-- The grouped search checks the lower bound at every valid index,
unless the bound lies in one of the chosen parameter classes. -/
theorem jointSweep_sound {valid : ℕ → Bool} {f k C S P n hi J r y q x : ℕ}
    (ok : jointSweep valid f k C S P n hi J = true) (bd : x ≤ n)
    (good : valid (hi-J*x) = true) (steps : r ≤ f) (paid : odds shortcutStep r y ≤ k)
    (hit : shortcutStep^[r] y = C+P*x+S*q) :
    3374331 + 120932352*q ≤ y ∨
      Suitable true (3374331 + 120932352*q) ∨
      odds shortcutStep r y = k ∧ Exact true (3374331 + 120932352*q) := by
  induction f generalizing k C S P n hi J r x
  all_goals
    by_cases hn : n = 0
    · obtain rfl : x = 0 := by omega
      simp only [Nat.mul_zero, Nat.sub_zero] at good
      simp only [Nat.mul_zero, Nat.add_zero] at hit
      simp only [jointSweep, ite_eq_left hn, good, prune_true] at ok
      exact joint_sound ok steps paid hit
    simp only [jointSweep, ite_eq_right hn] at ok
  · obtain rfl : r = 0 := by omega
    simp only [decide_eq_true_eq] at ok
    change y = C+P*x+S*q at hit
    exact Or.inl (hit.symm ▸ Nat.add_le_add (ok.1.trans (Nat.le_add_right _ _))
      (Nat.mul_le_mul_right q ok.2))
  · rename_i f ih
    split at ok
    next cut =>
      have grow := cut.1.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right C (P*x)))
      exact Or.inl (wide_cut ⟨grow,cut.2⟩ (le_min ((wide_odds r y).trans steps) paid) hit)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨root,even⟩,odd⟩ := ok
    cases r with
    | zero =>
      change y = C+P*x+S*q at hit
      exact Or.inl (hit.symm ▸ Nat.add_le_add (root.1.trans (Nat.le_add_right _ _))
        (Nat.mul_le_mul_right q root.2))
    | succ r =>
      rw [odds_succ_end] at paid ⊢
      rw [iterate_succ_apply'] at hit
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[r] y) with ev | od
      · rw [shortcutStep_of_mod_two_eq_zero ev] at hit
        rw [ev,Nat.add_zero]
        refine ih (r := r) even bd good (by omega) (by omega) ?_
        rw [Nat.mul_assoc 2 P, Nat.mul_assoc 2 S]
        omega
      · rw [od, show (odds shortcutStep r y + 1 = k) ↔
          (odds shortcutStep r y = k-1) by omega]
        rw [ite_eq_right (by omega : k ≠ 0)] at odd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at odd
        obtain ⟨⟨pp,ss⟩,branch⟩ := odd
        obtain ⟨he,bd',off,nextHit⟩ := group_odd (hi := hi) (J := J) pp ss bd od hit
        rw [ite_eq_left he] at branch
        rw [off] at good
        exact ih (r := r) branch bd' good (by omega) (by omega) nextHit

end CollatzConjecture.NegBarrier.Joint

namespace CollatzConjecture.NegBarrier.Joint
open Function PairedInitialClocks PairedSuffix

def groupCheck (b N n : ℕ) : Bool :=
  jointSweep (validM b) (44-b) 24 (2^b*44486-N) (2^b*3^13) 1 n N 1

def rowT (b D : ℕ) : Bool :=
  !cutT b D || jointRay false 394983 14155776 (34-b) 20 (2^b*44486-D) (2^b*3^13)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
private theorem boundedM : ∀ j : Fin 25, groupCheck 7 (j.val+1) 0=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group0 : groupCheck 8 50 49=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group1 : groupCheck 9 100 99=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group2 : groupCheck 10 200 199=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group3 : groupCheck 11 400 399=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group4 : groupCheck 12 800 799=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group5 : groupCheck 13 1600 1599=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group6 : groupCheck 14 3200 3199=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group7 : groupCheck 15 6400 6399=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group8 : groupCheck 16 12800 12799=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group9 : groupCheck 17 25600 25599=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group10 : groupCheck 18 51200 51199=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group11 : groupCheck 19 102400 102399=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem group12 : groupCheck 20 204800 204799=true := by
  decide +kernel

private theorem largeM : ∀ j : Fin 13,
    groupCheck (8+j.val) (50*2^j.val) (50*2^j.val-1)=true := by
  rintro ⟨j,h⟩
  have casesJ : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases casesJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10
  · exact group11
  · exact group12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem allT : ∀ j : Fin 11, ∀ u : Fin (2^j.val),
    rowT (4+j.val) (u.val+1)=true := by
  decide +kernel

private theorem scan_m {b D r q y : ℕ} (lo : 7 ≤ b) (hi : b≤20) (pd : 0 < D)
    (bd : D≤25*2^(b-7)) (ok : validM b D=true) (steps : r+b≤44)
    (paid : odds shortcutStep r y≤24)
    (hit : shortcutStep^[r] y=2^b*44486-D+(2^b*3^13)*q) (sm : y < m q) :
    Good true q ∨ odds shortcutStep r y = 24 ∧ (q%177147=136800 ∨ q%177147=148628) := by
  have run {N n : ℕ} (pass : groupCheck b N n=true) (dn : D ≤ N) (diff : N-D ≤ n)
      (upper : N≤204800) :
      3374331+120932352*q ≤ y ∨ Suitable true (3374331+120932352*q) ∨
        odds shortcutStep r y = 24 ∧ Exact true (3374331+120932352*q) := by
    have offset : N-1*(N-D)=D := by omega
    have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) lo
    unfold groupCheck at pass
    refine jointSweep_sound pass diff (by rw [offset];exact ok) (by omega) paid ?_
    omega
  have result : 3374331+120932352*q ≤ y ∨
      Suitable true (3374331+120932352*q) ∨
        odds shortcutStep r y = 24 ∧ Exact true (3374331+120932352*q) := by
    by_cases h : b=7
    · subst b
      norm_num at bd
      have pass := boundedM ⟨D-1, by omega⟩
      dsimp only at pass
      rw [Nat.sub_add_cancel pd] at pass
      exact run pass le_rfl (by omega) (by omega)
    · have h8 : 8 ≤ b := by omega
      have pass := largeM ⟨b-8,by omega⟩
      dsimp only at pass
      rw [Nat.add_sub_of_le h8] at pass
      rw [show b-7=b-8+1 by omega,pow_succ] at bd
      have ub := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : b-8≤12)
      exact run pass (by omega) (by omega) (by omega)
  rcases result with h | ⟨u,hu,cls⟩ | ⟨od,_,u,h⟩
  · exact (sm.not_ge h).elim
  · change 3374331+120932352*q=3374331+120932352*u at hu
    exact Or.inl ((show u=q by omega) ▸ cls)
  · exact Or.inr ⟨od,by omega⟩

private theorem scan_t {b D r q y : ℕ} (lo : 4 ≤ b) (hi : b≤14) (pd : 0 < D)
    (bd : D≤2^(b-4)) (ok : cutT b D=true) (steps : r+b≤34)
    (paid : odds shortcutStep r y≤20)
    (hit : shortcutStep^[r] y=2^b*44486-D+(2^b*3^13)*q) (sm : y < t q) :
    Good false q := by
  have pass := allT ⟨b-4,by omega⟩ ⟨D-1,(show D-1<2^(b-4) by omega)⟩
  dsimp only at pass
  rw [Nat.add_sub_of_le lo,Nat.sub_add_cancel pd] at pass
  simp only [rowT,ok,Bool.not_true,Bool.false_or] at pass
  rcases joint_sound pass (by omega) paid hit with h | ⟨u,hu,cls⟩ | ⟨_,he,_⟩
  · exact (sm.not_ge h).elim
  · change 394983+14155776*q=394983+14155776*u at hu
    exact (show u=q by omega) ▸ cls
  · contradiction

private theorem range_m {b D : ℕ} (lo : 7 ≤ b) (hi : b≤20) (wd : W D+16≤7*b) :
    D≤25*2^(b-7) := by
  by_contra! gt
  have finite : ∀ j : Fin 14, 2^(7*(7+j.val)-15) ≤ 3*(25*2^j.val+1)^7 := by
    decide +kernel
  have bound := finite ⟨b-7,by omega⟩
  dsimp only at bound
  rw [Nat.add_sub_of_le lo] at bound
  have pos : 0 < D := by omega
  have large : 7*b-15 ≤ W D := (Nat.le_log2 (show 3*D^7 ≠ 0 by positivity)).mpr
    (bound.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left gt 7)))
  omega

private theorem root_eq {H n q b D z : ℕ} (eq : 2^H*n=44486+3^13*q)
    (ys : z+D=2^(H+b)*n) (bd : D≤204800) (low : 4 ≤ b) :
    z=2^b*44486-D+(2^b*3^13)*q := by
  rw [pow_add,mul_right_comm,eq,mul_comm _ (2^b),mul_add,← mul_assoc (2^b)] at ys
  have pos := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) low
  omega

/-- The second endpoint needs at least three extra odd steps on
the six classes of the first endpoint. -/
theorem second_classes {H n q l i L y : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i)
    (small : y < m q) (hit : shortcutStep^[L] y=shortcutStep^[H+11] (m q))
    (cheap : odds shortcutStep L y ≤ 7*l+k i+29) :
    Good true q ∨ odds shortcutStep L y = 7*l+k i+29 ∧
      (q%177147=136800 ∨ q%177147=148628) := by
  have prev := right_barrier big pn eq hi align small hit
  obtain ⟨r,j,len,oj,total⟩ := split_at prev.le
  have cap : odds shortcutStep r y≤24 := by omega
  obtain ⟨pd,hd,_⟩ := phase_bounds hi
  have st : shortcutStep^[11] (m q)+41 = 3*2^(11*l+i)*(81*n) := by
    rw [start_m,← align,mul_assoc,mul_left_comm (2^H),eq]
    unfold X
    ring
  have first := phase hi (by omega : 0<81*n) st
  rw [← align,← iterate_add_apply,← hit,len,Nat.add_comm r j,iterate_add_apply] at first
  let z := shortcutStep^[r] y
  have endpt : shortcutStep^[j] z+d i=3^(odds shortcutStep j z)*n := by
    unfold z
    rw [first,oj,show 7*l+k i+5=7*l+k i+1+4 by omega, pow_add (3:ℕ) _ 4,mul_assoc]
    rfl
  obtain ⟨D,pD,ys,last,odd⟩ := shadow pd endpt
  change odds shortcutStep j z=_ at oj
  rw [oj] at odd
  have bound := length_bound hi last
  rw [odd] at bound
  obtain ⟨b,jb⟩ := Nat.exists_eq_add_of_le (by omega : H ≤ j)
  subst j
  have lo : 7 ≤ b := by omega
  have cost' := cost (H+b) D
  rw [last,odd] at cost'
  have offset := offset_bound (e:=7*l+k i+1) (by omega) pn hd eq cost'
  have zval : z+D=2^b*(44486+3^13*q) := by
    rw [ys,pow_add,mul_right_comm,eq,mul_comm]
  obtain ⟨high,clock⟩ := joint_bound_m cap rfl small zval offset lo
  obtain ⟨_,pot⟩ := potential (L:=H+b) (D:=D) (by rw [last]; exact outside hi)
  rw [last,odd] at pot
  have pw := phase_w hi
  have wd : W D+16≤7*b := by omega
  have bd := range_m lo high wd
  have ub : D≤204800 := bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0<(2:ℕ)) (by omega : b-7≤13)))
  have admit : validM b D=true := by
    rw [align] at last odd
    have temp := cut_ok (by omega) hi last odd
    simp only [cut,decide_eq_true_eq] at temp
    simp only [validM,decide_eq_true_eq]
    refine ⟨temp.1,temp.2.1,temp.2.2.1,temp.2.2.2.1,temp.2.2.2.2.1,?_⟩
    simp only [walk_eq]
    exact fun loop => by
      have hh := rare_loop (by omega) hi last odd
      simp only [walk_eq] at hh
      exact hh loop
  rcases scan_m lo high pD bd admit clock cap (root_eq eq ys ub (by omega)) small with h|⟨od,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨by omega,h⟩

/-- The first endpoint obeys the corresponding strengthened bound. -/
theorem first_classes {H n q L y : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q)
    (small : y < t q) (hit : shortcutStep^[L] y=shortcutStep^[H+19] (t q))
    (cheap : odds shortcutStep L y ≤ H+24) : Good false q := by
  have prev := left_barrier big pn eq small hit
  obtain ⟨r,j,len,oj,total⟩ := split_at prev.le
  have cap : odds shortcutStep r y≤20 := by omega
  have start : shortcutStep^[19] (t q) + 1 = 2^H*(81*n) := by
    rw [start_t,mul_left_comm,eq]
    unfold X
    ring
  let z := shortcutStep^[r] y
  have endpt : shortcutStep^[j] z+1=3^(odds shortcutStep j z)*n := by
    unfold z
    rw [oj,← iterate_add_apply, Nat.add_comm j r,← len,hit,iterate_add_apply,
      show shortcutStep^[19] (t q) = 2^H*(81*n)-1 by omega,pow_add,mul_assoc]
    exact shortcutIterate_two_pow_mul_sub_one_add_one H (by omega : 0<81*n)
  obtain ⟨D,pD,ys,last,odd⟩ := shadow (by decide : 0<1) endpt
  change odds shortcutStep j z=_ at oj
  rw [oj] at odd
  have bound := odds_le F j D
  obtain ⟨b,jb⟩ := Nat.exists_eq_add_of_le (by omega : H ≤ j)
  subst j
  have lo : 4 ≤ b := by omega
  have cost' := cost (H+b) D
  rw [last,odd] at cost'
  have offset := offset_bound (e:=H) (by omega) pn (by decide : 1≤136) eq cost'
  have zval : z+D=2^b*(44486+3^13*q) := by
    rw [ys,pow_add,mul_right_comm,eq,mul_comm]
  obtain ⟨high,clock⟩ := joint_bound_t cap rfl small zval offset lo
  have bd : D≤2^(b-4) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0<2^(H+4))).mp
    rwa [← pow_add, show H+4+(b-4)=H+b by omega, ← Nat.mul_one (2^(H+b))]
  have ub : D≤1024 := bd.trans (Nat.pow_le_pow_right
    (by decide : 0<(2:ℕ)) (by omega : b-4≤10))
  have admit := cutT_ok big ub last odd
  exact scan_t lo high pD bd admit clock cap (root_eq eq ys (by omega) lo) small


end CollatzConjecture.NegBarrier.Joint


namespace CollatzConjecture.NegBarrier.Joint
open Function PairedInitialClocks PairedSuffix

private theorem joint34 {q : ℕ} (hq : q%177147=148628) :
    ∃ z : ℕ, 0 < z ∧ z < m q ∧ shortcutStep^[34] z + 165 = 2^10*(44486+3^13*q) ∧
      odds shortcutStep 34 z=24 := by
  refine ⟨14760012409343+17592186044416*(q/177147), by omega, by unfold m; omega, ?_⟩
  rw [show 14760012409343+17592186044416*(q/177147) =
        2^34*(1024*(q/177147))+14760012409343 by norm_num; omega, affine, sharp_odds,
    show oddFactor 34 14760012409343 = 282429536481 by decide +kernel,
    show shortcutStep^[34] 14760012409343 = 242648149329755 by decide +kernel]
  exact ⟨by omega, by decide +kernel⟩

theorem joint_top {H n q l i : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i) (hq : q%177147=148628) :
    ∃ y z j r : ℕ, 0 < y ∧ y < t q ∧ 0 < z ∧ z < m q ∧
      shortcutStep^[j] y = shortcutStep^[H+19] (t q) ∧
      shortcutStep^[r] z = shortcutStep^[H+11] (m q) ∧
      odds shortcutStep j y+odds shortcutStep r z=H+7*l+k i+50 := by
  obtain ⟨y,j,py,ty,meet,count⟩ := attained_t pn eq (by omega)
  obtain ⟨z,pz,mz,hit34,num34⟩ := joint34 hq
  have start34 : shortcutStep^[34] z+165=2^32*(2^(11*(l-2)+i)*n) := by
    rw [hit34, ← eq, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
      show 10+H=32+(11*(l-2)+i) by omega]
  obtain ⟨hit32,num32⟩ := special32 start34
  have start66 : shortcutStep^[66] z+41 = 3*2^(11*(l-2)+i)*(3^18*n) := by
    rw [show 66=32+34 by rfl, iterate_add_apply, hit32]
    ring
  have start11 : shortcutStep^[11] (m q)+41 = 3*2^(11*l+i)*(81*n) := by
    rw [start_m, ← align, mul_assoc, mul_left_comm (2^H), eq]
    unfold X
    ring
  refine ⟨y,z,j,11*(l-2)+i+66,py,ty,pz,mz,meet,?_,?_⟩
  · rw [iterate_add_apply, iterate_add_apply shortcutStep H 11, align]
    apply Nat.add_right_cancel (m := d i)
    rw [phase hi (by positivity) start66, phase hi (by positivity) start11,
      show 7*l+k i+1=7*(l-2)+k i+1+14 by omega, pow_add (3:ℕ) _ 14]
    ring
  · rw [count, sharp_add, sharp_phase hi (by positivity) start66,
      show 66=32+34 by rfl, sharp_add, num32, num34]
    omega

end CollatzConjecture.NegBarrier.Joint

namespace CollatzConjecture.NegBarrier.Joint
open Function PairedInitialClocks PairedSuffix

/-- The individual lower bounds alone give +47. The six classes force
at least three extra odd departures in the joint comparison. -/
theorem budget_class {H n q l i j b y z : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i)
    (yt : y < t q) (zm : z < m q)
    (one : shortcutStep^[j] y=shortcutStep^[H+19] (t q))
    (two : shortcutStep^[b] z=shortcutStep^[H+11] (m q))
    (cheap : odds shortcutStep j y + odds shortcutStep b z ≤ H+7*l+k i+50) :
    odds shortcutStep j y = H+21 ∧ odds shortcutStep b z = 7*l+k i+29 ∧
    q%177147=148628 := by
  obtain ⟨low,tc⟩ := left_classify big pn eq yt one
  have high := (right_classify big pn eq hi align zm two).1
  have a := first_classes big pn eq yt one (by omega)
  rcases second_classes big pn eq hi align zm two (by omega) with neg | ⟨count,hq⟩
  · exact ((show ¬Good false q from neg) a).elim
  have od : odds shortcutStep j y = H+21 := by omega
  have qt := tc od
  exact ⟨od,count,by omega⟩

theorem lower_joint {H n q l i j b y z : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i)
    (yt : y < t q) (zm : z < m q)
    (one : shortcutStep^[j] y=shortcutStep^[H+19] (t q))
    (two : shortcutStep^[b] z=shortcutStep^[H+11] (m q)) :
    H+7*l+k i+50 ≤ odds shortcutStep j y + odds shortcutStep b z := by
  by_contra! bad
  have hit := budget_class big pn eq hi align yt zm one two (by omega)
  omega

theorem joint_iff {H n q l i : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (align : H=11*l+i) :
    (∃ y z j r : ℕ, 0 < y ∧ y < t q ∧ 0 < z ∧ z < m q ∧
      shortcutStep^[j] y = shortcutStep^[H+19] (t q) ∧
      shortcutStep^[r] z = shortcutStep^[H+11] (m q) ∧
      odds shortcutStep j y+odds shortcutStep r z=H+7*l+k i+50) ↔ q%177147=148628 := by
  constructor
  · rintro ⟨y,z,j,r,_,yt,_,zm,one,two,e⟩
    exact (budget_class big pn eq hi align yt zm one two e.le).2.2
  · exact joint_top big pn eq hi align

#print axioms first_classes
#print axioms second_classes
#print axioms lower_joint
#print axioms joint_iff
end CollatzConjecture.NegBarrier.Joint

namespace CollatzConjecture.NegBarrier.Joint
open Function PairedInitialClocks PairedSuffix

def JointAttained (H n : ℕ) : Prop :=
  ∃ Q y z j r : ℕ, 2^H*n=44486+3^13*Q ∧
    0 < y ∧ y < t Q ∧ 0 < z ∧ z < m Q ∧
    shortcutStep^[j] y = shortcutStep^[H+19] (t Q) ∧
    shortcutStep^[r] z = shortcutStep^[H+11] (m Q) ∧
    odds shortcutStep j y+odds shortcutStep r z=H+7*(H/11)+k (H%11)+50

/-- Exactly one simultaneous attainment in each 177147 consecutive visits
to any fixed binary phase, without restricting the visitor lengths. -/
theorem exact_frequency {H n q : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) :
    ∃! j : ℕ, j < 177147 ∧ JointAttained (H+1532454764544*j) n := by
  have aux {K : ℕ} (hk : 16384 ≤ K) : JointAttained K n ↔
      ∃ Q, 2^K*n = 44486+3^13*Q ∧ Q%177147=148628 := by
    have hi : K%11 < 11 := Nat.mod_lt _ (by decide)
    have align : K=11*(K/11)+K%11 := by omega
    constructor
    · rintro ⟨Q,y,z,j,r,e,pr⟩
      exact ⟨Q,e,(joint_iff hk pn e hi align).mp ⟨y,z,j,r,pr⟩⟩
    · rintro ⟨Q,e,hr⟩
      obtain ⟨y,z,j,r,pr⟩ := (joint_iff hk pn e hi align).mpr hr
      exact ⟨Q,y,z,j,r,e,pr⟩
  obtain ⟨j,⟨hj,p⟩,un⟩ := PairedMix.unique_residue 11 eq (by decide : 148628 < 3^11)
  refine ⟨j,⟨hj,(aux (by omega)).mpr p⟩,?_⟩
  rintro i ⟨hi,h⟩
  exact un i ⟨hi,(aux (by omega)).mp h⟩

#print axioms exact_frequency
end CollatzConjecture.NegBarrier.Joint
