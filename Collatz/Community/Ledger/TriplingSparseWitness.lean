import Collatz.Ledger.OddMergerObstruction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace CollatzConjecture.TriplingSparseWitness
open Function

theorem crt (H : ℕ) :
    let L := 4*H+100
    ∃ r : ℕ, let t := 17+3^(H+5)*r
             2^L ∣ t ∧ 2^L ≤ t ∧ t < 2*2^L*3^(H+5) := by
  let L := 4*H+100
  let p := 2^L
  let d := 3^(H+5)
  have cp : p.Coprime d := ((by decide : Nat.Coprime 2 3).pow_left L).pow_right _
  let a := Nat.chineseRemainder cp 0 17
  have ap : p ∣ a.val := Nat.modEq_zero_iff_dvd.mp a.property.1
  have ad := a.property.2
  have hlt : a.val < p*d := Nat.chineseRemainder_lt_mul cp 0 17 (by dsimp [p]; positivity) (by dsimp [d]; positivity)
  have hd : 17 < d := by
    dsimp [d]; rw [pow_add]; have hh : 0<3^H := by positivity
    norm_num; omega
  have hmod : a.val%d=17 := (show a.val%d=17%d from ad).trans (Nat.mod_eq_of_lt hd)
  have aa := Nat.mod_add_div a.val d
  refine ⟨a.val/d+p,?_⟩
  have ee : 17+3^(H+5)*(a.val/d+p)=a.val+p*d := by
    change 17+d*(a.val/d+p)=_; rw [mul_add,mul_comm d p]; omega
  dsimp only
  rw [ee]
  change p ∣ a.val+p*d ∧ p ≤ a.val+p*d ∧ a.val+p*d<2*p*d
  exact ⟨dvd_add ap (dvd_mul_right _ _),by nlinarith [Nat.zero_le a.val],by nlinarith⟩

theorem tower (j u : ℕ) (hu : 0<u) :
    shortcutStep^[j] (2^j*u-1)=3^j*u-1 := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply,pow_succ]
    have h : shortcutStep (2^j*2*u-1)=2^j*(3*u)-1 := by
      have pos : 0<2^j*u := by positivity
      have eq : 2^j*2*u=2*(2^j*u) := by ring
      rw [eq,shortcutStep,if_neg (by rw [Nat.even_iff]; omega)]
      rw [show 2^j*(3*u)=3*(2^j*u) by ring]; omega
    rw [h,ih _ (by omega),pow_succ]; ring_nf

theorem half_bound (j x : ℕ) : x ≤ 2^j*shortcutStep^[j] x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h : x ≤ 2*shortcutStep x := by unfold shortcutStep; split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
    rw [iterate_succ_apply,pow_succ,mul_assoc]
    calc
      x ≤ 2*shortcutStep x := h
      _ ≤ 2*(2^j*shortcutStep^[j] (shortcutStep x)) := Nat.mul_le_mul_left 2 (ih _)
      _ = _ := by ring

theorem tower_prefix (j L u : ℕ) (hj : j ≤ L) (hu : 0<u) :
    shortcutStep^[j] (2^L*u-1)=3^j*(2^(L-j)*u)-1 := by
  have eq : 2^L*u=2^j*(2^(L-j)*u) := by rw [←mul_assoc,←pow_add]; congr 2; omega
  rw [eq,tower _ _ (by positivity)]

theorem growth (H : ℕ) :
    2^(2*H+50)*2^(4*H+100) ≤ 3^(4*H+100) := by
  have base : (2^6:ℕ)^(H+25) ≤ (3^4:ℕ)^(H+25) := Nat.pow_le_pow_left (by decide) _
  rw [←pow_mul,←pow_mul] at base
  rw [←pow_add]
  convert base using 2 <;> omega

theorem survives (H k t : ℕ) (ht : t=17+243*k)
    (div : 2^(4*H+100) ∣ t) (ub : t<2*2^(4*H+100)*3^(H+5)) :
    let n := 39+576*k
    ∀ j ≤ n.size, n ≤ shortcutStep^[j] n := by
  let L := 4*H+100
  let n := 39+576*k
  change ∀ j ≤ n.size, n ≤ shortcutStep^[j] n
  obtain ⟨u,eu⟩ := div
  change t=2^L*u at eu
  have hu : 0<u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at eu
    omega
  have n4 : shortcutStep^[4] n=2^L*(4*u)-1 := by
    have eq := shortcutIterate_add_pow 4 39 (36*k)
    have f : n=39+2^4*(36*k) := by dsimp [n]; ring
    rw [f,eq,show shortcutStep^[4] 39=67 by decide,show shortcutSlope 4 39=27 by decide]
    rw [show 2^L*(4*u)=4*t by rw [eu]; ring]; omega
  have start : n ≤ 2^L*(4*u)-1 := by
    rw [show 2^L*(4*u)=4*t by rw [eu]; ring]; dsimp [n]; omega
  have size : n.size ≤ L+2*H+13 := by
    apply Nat.size_le.mpr
    have c := Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) (H+5)
    rw [←pow_mul] at c
    have cc := Nat.mul_le_mul_left (2*2^L) c
    change t<2*2^L*3^(H+5) at ub
    have nn : n<4*t := by dsimp [n]; omega
    have ee : 4*(2*2^L*2^(2*(H+5)))=2^(L+2*H+13) := by
      rw [show L+2*H+13=(L+2*(H+5))+3 by omega,pow_add,pow_add]; ring
    omega
  intro j hj
  by_cases first : j<4
  · have early (m : ℕ) (hm : m ≤ 3) :
        n ≤ shortcutStep^[m] n := by
      have form : n=2^3*(5+72*k)-1 := by dsimp [n]; omega
      rw [form,tower_prefix m 3 _ hm (by omega)]
      have cmp := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) m
      have c := Nat.mul_le_mul_right (2^(3-m)*(5+72*k)) cmp
      rw [←mul_assoc,←pow_add,show m+(3-m)=3 by omega] at c
      omega
    exact early j (by omega)
  let a := j-4
  have ja : j=a+4 := by dsimp [a]; omega
  rw [ja,iterate_add_apply,n4]
  by_cases middle : a ≤ L
  · rw [tower_prefix _ _ _ middle (by omega)]
    have cmp := Nat.mul_le_mul_right (2^(L-a)*(4*u)) (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) a)
    rw [←mul_assoc,←pow_add,show a+(L-a)=L by omega] at cmp
    omega
  let d := a-L
  have ad : a=d+L := by dsimp [d]; omega
  rw [ad,iterate_add_apply,tower _ _ (by omega)]
  have time : d ≤ 2*H+50 := by omega
  have grow := growth H
  change 2^(2*H+50)*2^L ≤ 3^L at grow
  have gd := Nat.mul_le_mul_right (2^L) (Nat.pow_le_pow_right (by decide : 0<2) time)
  have gs := Nat.mul_le_mul_right (4*u) (gd.trans grow)
  rw [mul_assoc] at gs
  have loss := half_bound d (3^L*(4*u)-1)
  have strict : n<2^L*(4*u) := by
    rw [show 2^L*(4*u)=4*t by rw [eu]; ring]; dsimp [n]; omega
  have target : 2^d*n<2^d*(2^L*(4*u)) := Nat.mul_lt_mul_of_pos_left strict (by positivity)
  have scaled : 2^d*n ≤ 2^d*shortcutStep^[d] (3^L*(4*u)-1) := by omega
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

end CollatzConjecture.TriplingSparseWitness
