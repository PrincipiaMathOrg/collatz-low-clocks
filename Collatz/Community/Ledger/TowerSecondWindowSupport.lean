import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.TriplingProfile214ThickOriginalS
import Mathlib.Data.Nat.ModEq

/-!
# Short second-window cofactors in the paper sparse set

On paper request 13203, the source begins with an odd tower. The second-window
congruence then fixes 64 more shortcut steps, 31 of them odd. Their growth
covers all remaining possible halvings through the inclusive binary-length
horizon for the short representatives below. The CRT theorem supplies an
actual sparse parent for each eligible pair of clocks.
-/

namespace CollatzConjecture.TowerSecondWindowSupport

open Function TriplingProfile214ThickOriginalS

private abbrev center : ℕ := 3188326136196712624

private theorem center_gain (y : ℕ) (hy : 81 * (y+1) ≡ 1 [MOD 2^64]) :
    3^31*y ≤ 2^64*shortcutStep^[64] y := by
  have c : 81 * (center+1) ≡ 1 [MOD 2^64] := by decide +kernel
  have e : y+1 ≡ center+1 [MOD 2^64] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd (2^64) 81=1) (hy.trans c.symm)
  have ey : y ≡ center [MOD 2^64] := Nat.ModEq.add_right_cancel' 1 e
  change y % 2^64 = center % 2^64 at ey
  have rem : y % 2^64 = center := ey.trans (by decide : center%2^64=center)
  have form : y = center+2^64*(y/2^64) := by
    conv_lhs => rw [← Nat.mod_add_div y (2^64),rem]
  have base : 3^31*center ≤ 2^64*shortcutStep^[64] center := by decide +kernel
  have slope : shortcutSlope 64 center=3^31 := by decide +kernel
  let z:=y/2^64
  change y=center+2^64*z at form
  rw [form, shortcutIterate_add_pow, slope]
  nlinarith only [base]

private theorem reserve {r : ℕ} (hr : 128≤r) : 2^65*2^r ≤ 3^r := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add,pow_add]
  have p : (2:ℕ)^v≤3^v := Nat.pow_le_pow_left (by decide) _
  calc
    _ = (2^65*2^128)*2^v := by ring
    _ ≤ 3^128*3^v := Nat.mul_le_mul (by decide) p

/-- A source with the indicated first odd tower and the second-window congruence
survives the full binary-length horizon, including the bounded CRT overshoot. -/
theorem full_horizon {r J w : ℕ} (hr : 128≤r) (hJ : 64≤J) (hw : 0<w)
    (bound : w≤243*2^J) (scale : 2^(r+J)≤2^32*3^r)
    (window : 3^(r+4)*w ≡ 1 [MOD 2^J]) :
    PaperE (2^r*w-1) := by
  let s := 2^r*w-1
  let y := 3^r*w-1
  have sy : 0<2^r*w := by positivity
  have yy : 1<3^r*w :=
    calc 1 < 3^r := Nat.one_lt_pow (by omega) (by decide)
         _ ≤ 3^r*w := Nat.le_mul_of_pos_right _ hw
  have sy₁ : s ≤ 2^r*w := Nat.sub_le _ _
  have yy₂ : 3^r*w ≤ 2*y := by dsimp [y]; omega
  have yr : y+1=3^r*w := by dsimp [y]; omega
  have win : 81*(y+1) ≡ 1 [MOD 2^64] := by
    have eq : 81*(y+1) = 3^(r+4)*w := by rw [yr,pow_add]; ring
    rw [eq]; exact window.of_dvd (pow_dvd_pow 2 hJ)
  have bits : Nat.size s ≤ r+J+8 := by
    apply Nat.size_le.mpr
    calc
      s ≤ 2^r*(243*2^J) := sy₁.trans (Nat.mul_le_mul_left _ bound)
      _ < 2^r*(256*2^J) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)) (by positivity)
      _ = 2^(r+J+8) := by rw [pow_add,pow_add]; ring
  intro i hi
  change s ≤ shortcutStep^[i] s
  by_cases first : i≤r
  · exact odd_run_survives r w hw i first
  let j:=i-r
  have split : i=j+r := by dsimp [j]; omega
  have cap : j≤J+8 := by change i ≤ Nat.size s at hi; omega
  have head : shortcutStep^[r] s = y := odd_run_endpoint r w hw
  rw [split,iterate_add_apply,head]
  by_cases early : j≤64
  · have factor : 2* (2^j*s) ≤ 2^65*(2^r*w) := by
      calc _ ≤ 2*(2^64*(2^r*w)) := Nat.mul_le_mul_left _
             (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) early) sy₁)
           _ = _ := by ring
    have hs : 2^j*s ≤ y := by
      have h := Nat.mul_le_mul_right w (reserve hr)
      rw [Nat.mul_assoc] at h
      omega
    exact Nat.le_of_mul_le_mul_left (hs.trans (worst_halvings y j)) (by positivity)
  · have pay : 2^j*s ≤ 3^31*y := by
      calc
        2^j*s ≤ 2^(J+8)*(2^r*w) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) cap) sy₁
        _ = 256*(2^(r+J)*w) := by rw [pow_add,pow_add]; ring
        _ ≤ 256*((2^32*3^r)*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ scale)
        _ = (256*2^32)*(3^r*w) := by ring
        _ ≤ (256*2^32)*(2*y) := Nat.mul_le_mul_left _ yy₂
        _ ≤ 3^31*y := by nlinarith only [show (256:ℕ)*2^32*2 ≤ 3^31 by decide]
    let v := j-64
    have je : j=v+64 := by dsimp [v]; omega
    have h := Nat.mul_le_mul_left (2^64) (worst_halvings (shortcutStep^[64] y) v)
    have stop : 2^64*shortcutStep^[64] y ≤ 2^j*shortcutStep^[j] y := by
      rw [je,pow_add,iterate_add_apply]
      simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h
    exact Nat.le_of_mul_le_mul_left ((pay.trans (center_gain y win)).trans stop) (by positivity)


open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

private def row13203 : RequestRay := ⟨561151,497664,1330138,1179648⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem row_mem : row13203 ∈ paperRequests := by
  let decode := fun r : ℕ × ℕ × String => readRows r.1 r.2.1 (unpack r.2.2)
  let chunk := chunks[206]!
  have i : 206 < chunks.length := by decide +kernel
  have cm : chunk ∈ chunks := by
    dsimp only [chunk]; rw [getElem!_pos chunks 206 i]; exact List.getElem_mem i
  have row : (decode chunk)[17]? = some row13203 := by decide +kernel
  change row13203 ∈ initialRequests ++ chunks.flatMap decode
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨chunk,cm,List.mem_of_getElem? row⟩))

private theorem survives_of_prefix {n x f : ℕ}
    (h : ∀ i ≤ f, n ≤ shortcutStep^[i] x) : drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have h0 : n≤x := h 0 (by omega)
    simp [drops,show ¬(0<x ∧ x<n) by omega]
  | succ f ih =>
    have h0 : n≤x := h 0 (by omega)
    have tail : drops n f (shortcutStep x)=false := ih (by
      intro i hi
      simpa only [iterate_succ_apply] using h (i+1) (by omega))
    simp [drops,show ¬(0<x ∧ x<n) by omega,tail]

/-- Every sufficiently deep short representative of the second window is an actual
paper sparse parent. The scale includes the dyadic brackets for the original fee. -/
theorem short_second_window_sparse {d J k w : ℕ} (hd : 130≤d) (hJ : 64≤J) (hw : 0<w)
    (small : w≤243*2^J) (scale : 2^(d+J)≤8*196609*3^(d+2))
    (tower : 243*k+17=2^d*w) (window : 3^(d+2)*w ≡ 1 [MOD 2^J]) :
    S (10+144*k) := by
  obtain ⟨r,rfl⟩ : ∃ r, d=r+2 := ⟨d-2,by omega⟩
  have hr : 128≤r := by omega
  have hlow : 2^130 ≤ 2^(r+2)*w :=
    (Nat.pow_le_pow_right (by decide) hd).trans (Nat.le_mul_of_pos_right _ hw)
  have hk : 9237≤k := by omega
  have div : 8192 ∣ 2^(r+2)*w := by
    have h : (2:ℕ)^13 ∣ 2^(r+2) := pow_dvd_pow 2 (by omega)
    exact h.trans (dvd_mul_right _ _)
  have eq : 243*k+17 ≡ 243*9237+17 [MOD 8192] := by
    rw [tower]; exact div.modEq_zero_nat.trans (by decide)
  have ek : k ≡ 9237 [MOD 8192] := Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.gcd 8192 243=1) (Nat.ModEq.add_right_cancel' 17 eq)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hk).mp ek.symm
  have parent_eq : parent row13203 t = 10+144*k := by
    change 1330138+1179648*t=10+144*k; omega
  have source_eq : source row13203 t=2^r*w-1 := by
    change 561151+497664*t=2^r*w-1
    rw [pow_add] at tower
    have split : 2^r*2^2*w = 4*(2^r*w) := by ring
    rw [split] at tower; omega
  have sm : 2^(r+J) ≤ 2^32*3^r := by
    rw [show r+2+J=(r+J)+2 by omega,pow_add,
      show r+2+2=r+4 by omega,pow_add 3 r 4] at scale
    omega
  have survive := full_horizon hr hJ hw small sm window
  rw [←parent_eq]
  exact sparse_of_request row_mem (by decide) (by rw [parent_eq];omega)
    (by rw [source_eq]; exact survives_of_prefix survive)

private theorem solve_mul {e m : ℕ} (co : e.Coprime m) (b : ℕ) :
    ∃ x : ℕ, e*x ≡ b [MOD m] := by
  let z := Nat.chineseRemainder co 0 b
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp z.prop.1
  exact ⟨x,hx ▸ z.prop.2⟩

/-- The simultaneous cofactor conditions have a positive representative in their
first period. Every such representative belongs to the paper when the scale fits. -/
theorem short_second_window_exists {d J : ℕ} (hd : 130≤d) (hJ : 64≤J)
    (scale : 2^(d+J)≤8*196609*3^(d+2)) :
    ∃ k w : ℕ, 0<w ∧ w<243*2^J ∧ 243*k+17=2^d*w ∧
      3^(d+2)*w ≡ 1 [MOD 2^J] ∧ S (10+144*k) := by
  let A : ℕ := 2^J
  have hA : 1<A := Nat.one_lt_pow (by omega) (by decide)
  have co : A.Coprime 243 := (by decide : Nat.Coprime 2 243).pow_left _
  obtain ⟨x,hx⟩ := solve_mul ((by decide : Nat.Coprime 3 2).pow (d+2) J) 1
  obtain ⟨y,hy⟩ := solve_mul ((by decide : Nat.Coprime 2 243).pow_left d) 17
  let z := Nat.chineseRemainder co x y
  let w := z.val
  have win : 3^(d+2)*w ≡ 1 [MOD A] := (z.prop.1.mul_left _).trans hx
  have res : 2^d*w ≡ 17 [MOD 243] := (z.prop.2.mul_left _).trans hy
  have pos : 0<w := by
    by_contra! h
    have eq : w=0 := by omega
    rw [eq,Nat.mul_zero] at res; exact (by decide : ¬(0 ≡ 17 [MOD 243])) res
  have big : 17≤2^d*w :=
    (show 17≤2^d from (by decide : 17≤(2:ℕ)^130).trans
      (Nat.pow_le_pow_right (by decide) hd)).trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add big).mp res.symm
  have tower : 243*k+17=2^d*w := by omega
  have small : w<243*A := by
    rw [mul_comm]; exact Nat.chineseRemainder_lt_mul co x y (by omega) (by decide)
  exact ⟨k,w,pos,small,tower,win,short_second_window_sparse hd hJ pos small.le scale tower win⟩


#print axioms full_horizon
#print axioms short_second_window_sparse
#print axioms short_second_window_exists

end CollatzConjecture.TowerSecondWindowSupport
