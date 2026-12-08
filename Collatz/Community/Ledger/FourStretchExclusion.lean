import Collatz.Community.Ledger.FourStretchArithmetic
import Collatz.Community.Ledger.FourStretchEndgame
import Collatz.Community.Ledger.CycleFrontierMillion
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.FourStretchTenMillion

def hop (y : Nat) := if y % 2 = 0 then y/2 else (3*y+1)/2
def gain (y : Nat) := if y % 2 = 0 then 1 else 3

/-- Low-byte lookup. Each entry encodes the slope and constant of 8 shortcut steps. -/
def packed : Nat := 0xcd0e68111688a16c8b605b22d816c8b3c1e60f207983b81e60f207983b01e60ec02881400a205007983a41e60e900d80680a2050445a00c0a204c02881300a204c16c8a8803601a16c8a7003601a16c8a540a204a02881280a204a004802001200816c8a1c03601a16c89f85b227e028811c0a204707983440a204700d805c0a204707983381e60ce004802001200807983281e60ca028810c01200816c89445b225100d80580360160288104036016028810003601607982f8012007004801c01200707982f01e60bc02880f801200844599a01e60b607982d81e60b607982cc03601402880ec03601407982bc1e60af00d805003601400d804c03601300d804c036014079829c0a203802880e00a2038079829000600244596c400600216c877c1e60a107982841e60a102880d40a2035079826c006002445955c1e609807982601e609816c86f403601102880c403601100d804003601000d804403601102880bc0a202f02880bc03601107982241e60890048014012005079821801200516c862c01200502880ac0a202c02880b00a202c00d803803600e07981f400600244591145b216c07981e41e607907981d80a202816c85780a202802880980a202600d803403600d02880940a2025004801003600d16c84fc1e606b07981ac1e606b079819c01200407981940120044458de803600b00d802c03600b00d802c03600b0798178012004079816c1e605b00d802803600a16c841c03600a028807403600a02880700a201c001800400600116c83c85b20f2079814000600107981301e604c02880680a201a00d80200a201a079811c0a201a16c833803600800d802003600802880580a201600d801c00600116c82d85b20b602880500a2014028804c0a201407980e00a201416c82845b20a1004800801200202880440a2011028804401200216c822403600500d8014036005028803801200216c81e401200207980980a200d02880340a200d00d8010036004028802c01200216c816c0a200a02880280a200a44583c8012001079806801200102880200a2008004800401200107980501e601400d800801200102880140a200500d800803600202880100360020798028036002079802003600100d800403600102880080a20020288004002000

def model : Nat → Nat → Nat × Nat
  | 0,y => (1,y)
  | h+1,y => let z := model h (hop y); (gain y*z.1,z.2)

def byteRow (r : Nat) := (packed >>> (26*r)) % 67108864
def byteJump (y : Nat) :=
  let row := byteRow (y%256)
  row%8192 + (row/8192)*(y/256)

theorem byte_table_checked :
    (List.range 256).all (fun r => (byteRow r / 8192 == (model 8 r).1) &&
      (byteRow r % 8192 == (model 8 r).2)) = true := by decide +kernel

def tail : Nat → Nat → Nat → Bool
  | 0, x, y => decide (0 < y ∧ y < x)
  | h+1, x, y => decide (0 < y ∧ y < x) || tail h x (byteJump y)

def check (U : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, x, a, y, b =>
    if x > U then true else
    (List.range ((U-x)/a+1)).all (fun t => tail 30 (x+a*t) (y+b*t))
  | d+1, x, a, y, b =>
    if x > U ∨ (0 < y ∧ y < x ∧ b ≤ a) then true else
    check U d x (2*a) (hop y) (gain y*b) &&
      check U d (x+a) (2*a) (hop (y+b)) (gain (y+b)*b)

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem check_block_1 : check 3999999 18 1000000 1 1000000 1 = true := by decide +kernel
theorem check_block_2 : check 6999999 18 4000000 1 4000000 1 = true := by decide +kernel
theorem check_block_3 : check 9999999 18 7000000 1 7000000 1 = true := by decide +kernel

end CollatzConjecture.FourStretchTenMillion

namespace CollatzConjecture.FourStretchTenMillion

private def Desc (x y : ℕ) : Prop :=
  ∃ k, 0 < hop^[k] y ∧ hop^[k] y < x

private theorem desc_zero {x y : ℕ} (h : 0 < y ∧ y < x) : Desc x y :=
  ⟨0, h⟩

private theorem desc_pre {x y : ℕ} : Desc x (hop y) → Desc x y := by
  rintro ⟨k,h1,h2⟩
  exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using h1,
    by simpa only [Function.iterate_succ_apply] using h2⟩

private theorem hop_affine (y n : ℕ) : hop (y+2*n) = hop y + gain y*n := by
  have ht : (y+2*n)%2=y%2 := by omega
  by_cases hy : y%2=0 <;> simp [hop,gain,ht,hy] <;> omega


private theorem model_spec (h y t : ℕ) :
    hop^[h] (y+2^h*t) = (model h y).2 + (model h y).1*t := by
  induction h generalizing y t with
  | zero => simp [model]
  | succ h ih =>
    rw [Function.iterate_succ_apply, show y+2^(h+1)*t=y+2*(2^h*t) by rw [pow_succ]; ring,
      hop_affine, show gain y*(2^h*t)=2^h*(gain y*t) by ring, ih]
    simp only [model]
    ring

private theorem byte_jump_spec (y : ℕ) : byteJump y = hop^[8] y := by
  let r := y%256
  let t := y/256
  have hr : r ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have row := (List.all_eq_true.mp byte_table_checked) r hr
  simp only [Bool.and_eq_true,beq_iff_eq] at row
  have hm := model_spec 8 r t
  have hy : r+2^8*t=y := by dsimp [r,t]; omega
  rw [hy] at hm
  rw [hm]
  change byteRow r % 8192 + byteRow r / 8192*t = _
  rw [row.1,row.2]
private theorem tail_spec (h x y : ℕ) (ok : tail h x y = true) : Desc x y := by
  induction h generalizing y with
  | zero => exact desc_zero (of_decide_eq_true ok)
  | succ h ih =>
    simp only [tail,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with z | z
    · exact desc_zero z
    · obtain ⟨k,hp,hl⟩ := ih _ z
      rw [byte_jump_spec] at hp hl
      exact ⟨k+8, by simpa only [Function.iterate_add_apply] using hp,
        by simpa only [Function.iterate_add_apply] using hl⟩

private theorem check_spec (U d x a y b : ℕ) (ok : check U d x a y b = true)
    (t : ℕ) (hi : x+a*t ≤ U) (ha : 0<a) : Desc (x+a*t) (y+b*t) := by
  induction d generalizing x a y b t with
  | zero =>
    have hx : x ≤ U := by omega
    simp only [check, show ¬x>U by omega, ↓reduceIte, List.all_eq_true, List.mem_range] at ok
    have ht : t < (U-x)/a+1 := by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le ha).mpr
      rw [Nat.mul_comm]
      omega
    exact tail_spec _ _ _ (ok t ht)
  | succ d ih =>
    by_cases early : x > U ∨ (0 < y ∧ y < x ∧ b ≤ a)
    · obtain h | ⟨hp,hy,hb⟩ := early
      · omega
      · apply desc_zero
        exact ⟨by omega, Nat.add_lt_add_of_lt_of_le hy (Nat.mul_le_mul_right _ hb)⟩
    · simp only [check, ite_eq_right early, Bool.and_eq_true] at ok
      let j := t/2
      by_cases he : t%2=0
      · have ht : t=2*j := by dsimp [j]; omega
        have hx : x+a*t=x+(2*a)*j := by rw [ht]; ring
        have hy : hop (y+b*t)=hop y+(gain y*b)*j := by
          rw [show y+b*t=y+2*(b*j) by rw [ht]; ring, hop_affine]; ring
        apply desc_pre
        rw [hx,hy]
        exact ih _ _ _ _ ok.1 j (hx ▸ hi) (by omega)
      · have ht : t=2*j+1 := by dsimp [j]; omega
        have hx : x+a*t=(x+a)+(2*a)*j := by rw [ht]; ring
        have hy : hop (y+b*t)=hop (y+b)+(gain (y+b)*b)*j := by
          rw [show y+b*t=(y+b)+2*(b*j) by rw [ht]; ring, hop_affine]; ring
        apply desc_pre
        rw [hx,hy]
        exact ih _ _ _ _ ok.2 j (hx ▸ hi) (by omega)


private theorem drop_of_block {lo U : ℕ} (hc : check U 18 lo 1 lo 1=true) {n : ℕ}
    (hlo : lo ≤ n) (hhi : n ≤ U) :
    ∃ j, 0 < shortcutStep^[j] n ∧ shortcutStep^[j] n < n := by
  let t := n-lo
  have hn : lo+1*t=n := by dsimp [t]; omega
  have h := check_spec U 18 lo 1 lo 1 hc t (hn ▸ hhi) (by decide)
  rw [hn] at h
  obtain ⟨j,hp,hl⟩ := h
  have hf : hop=shortcutStep := by funext z; simp [hop,shortcutStep,Nat.even_iff]
  rw [hf] at hp hl
  exact ⟨j,hp,hl⟩

theorem low_of_checked
    (b1 : check 3999999 18 1000000 1 1000000 1=true)
    (b2 : check 6999999 18 4000000 1 4000000 1=true)
    (b3 : check 9999999 18 7000000 1 7000000 1=true) : CycleHeightGap.LowConverges 9999999 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hpos hupper
    by_cases small : n ≤ 1000000
    · exact FiniteConvergenceMillion.reachesOne_le_million n hpos small
    · have h : ∃ j, 0<shortcutStep^[j] n ∧ shortcutStep^[j] n<n := by
        by_cases h1 : n ≤ 3999999
        · exact drop_of_block b1 (by omega) h1
        · by_cases h2 : n ≤ 6999999
          · exact drop_of_block b2 (by omega) h2
          · exact drop_of_block b3 (by omega) hupper
      obtain ⟨j,hp,hl⟩ := h
      obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate j n
      exact reaches_one_of_meeting (j:=0) (by simpa using hk) (ih _ hl hp (by omega))

theorem lowConverges_9999999 : CycleHeightGap.LowConverges 9999999 :=
  low_of_checked check_block_1 check_block_2 check_block_3

end CollatzConjecture.FourStretchTenMillion
#print axioms CollatzConjecture.FourStretchTenMillion.lowConverges_9999999

set_option maxRecDepth 32768
set_option exponentiation.threshold 512

namespace CollatzConjecture.FourPeriodicCuts.RefinedClock

abbrev scale : ℕ := 1000000000000000
abbrev l₂ : ℕ := 693147180559945
abbrev u₂ : ℕ := 693147180559946
abbrev l₃ : ℕ := 1098612288668109
abbrev u₃ : ℕ := 1098612288668110

def first (k : ℕ) := l₃*k/u₂+1
def test (k : ℕ) : Bool :=
  let a := first k
  let d := a*l₂-k*u₃
  decide ((a-1)*u₂ ≤ k*l₃ ∧ k*u₃ < a*l₂ ∧
    (k*scale < 30000000*d ∨ 5*a*scale < 2*d*2^(a/625)))

set_option maxHeartbeats 8000000 in
private theorem table (b : Fin 25) : ∀ c : Fin 1000, test (1000*b.val+c.val) = true := by
  fin_cases b <;> decide +kernel

theorem valid (k : ℕ) (hk : k < 25000) : test k = true := by
  let b : Fin 25 := ⟨k/1000, by omega⟩
  let c : Fin 1000 := ⟨k%1000, by omega⟩
  have h := table b c
  rwa [show 1000*b.val+c.val=k by dsimp [b,c]; omega] at h


end CollatzConjecture.FourPeriodicCuts.RefinedClock

set_option maxRecDepth 32768
set_option exponentiation.threshold 512
namespace CollatzConjecture.FourPeriodicCuts.RefinedClock
private theorem coarse_logs : (l₂:ℝ) ≤ scale*Real.log 2 ∧ scale*Real.log 2 ≤ u₂ ∧
    (l₃:ℝ) ≤ scale*Real.log 3 ∧ scale*Real.log 3 ≤ u₃ := by
  obtain ⟨L2,U2⟩ := Logs23.log_two_bounds
  obtain ⟨L3,U3⟩ := Logs23.log_three_bounds
  push_cast at L3 U3
  have a : (l₂:ℚ) ≤ scale*Logs23.L2lo := by decide +kernel
  have b : (scale:ℚ)*Logs23.L2hi ≤ u₂ := by decide +kernel
  have c : (l₃:ℚ) ≤ scale*(Logs23.L2lo+Logs23.L32lo) := by decide +kernel
  have d : (scale:ℚ)*(Logs23.L2hi+Logs23.L32hi) ≤ u₃ := by decide +kernel
  have ar := Rat.cast_le (K:=ℝ) |>.mpr a
  have br := Rat.cast_le (K:=ℝ) |>.mpr b
  have cr := Rat.cast_le (K:=ℝ) |>.mpr c
  have dr := Rat.cast_le (K:=ℝ) |>.mpr d
  push_cast at ar br cr dr
  change 693147180559945 ≤ 1000000000000000*Real.log 2 ∧ _
  constructor
  · exact ar.trans (mul_le_mul_of_nonneg_left L2 (by norm_num))
  refine ⟨(mul_le_mul_of_nonneg_left U2 (by norm_num)).trans br, ?_, ?_⟩
  · exact cr.trans (mul_le_mul_of_nonneg_left L3 (by norm_num))
  · exact (mul_le_mul_of_nonneg_left U3 (by norm_num)).trans dr

private theorem exp_round (A : ℕ) : (2:ℝ)^(-(1/625:ℝ)*(A:ℝ)) ≤ 1/2^(A/625) := by
  have na : 625*(A/625) ≤ A := Nat.mul_div_le _ _
  have ar : (625:ℝ)*((A/625 : ℕ):ℝ) ≤ A := by exact_mod_cast na
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show -(1/625:ℝ)*A ≤ -((A/625 : ℕ):ℝ) by linarith)
  simpa only [Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast, one_div] using h

private theorem rule_out_small (A k : ℕ) (hk : k < 25000)
    (gpos : (k:ℝ)*Real.log 3 < A*Real.log 2)
    (gphase : (A:ℝ)*Real.log 2-k*Real.log 3 ≤ (k:ℝ)/30000000)
    (gtop : (A:ℝ)*Real.log 2-k*Real.log 3 ≤ (5/2:ℝ)*A*(2:ℝ)^(-(1/625:ℝ)*A)) : False := by
  have hv := valid k hk
  simp only [test,decide_eq_true_eq] at hv
  let a := first k
  obtain ⟨aprev,anext,choice⟩ := hv
  change (a-1)*u₂ ≤ k*l₃ at aprev
  change k*u₃ < a*l₂ at anext
  have a0 : 0 < a := by simp [a,first]
  obtain ⟨lo₂,hi₂,lo₃,hi₃⟩ := coarse_logs
  have alo : ((a:ℝ)-1)*Real.log 2 ≤ k*Real.log 3 := by
    have ap := Nat.cast_le (α:=ℝ) |>.mpr aprev
    push_cast [Nat.cast_sub (show 1≤a by omega)] at ap
    change ((a:ℝ)-1)*693147180559946 ≤ k*1098612288668109 at ap
    have one_le : (1:ℝ) ≤ a := by exact_mod_cast a0
    have t1 := mul_le_mul_of_nonneg_left hi₂ (sub_nonneg.mpr one_le)
    have t2 := mul_le_mul_of_nonneg_left lo₃ (Nat.cast_nonneg k)
    norm_num [scale] at t1 t2
    linarith only [t1,t2,ap]
  have gl : (a:ℝ)*(l₂:ℝ)-k*u₃ ≤ scale*((a:ℝ)*Real.log 2-k*Real.log 3) := by
    have t1 := mul_le_mul_of_nonneg_left lo₂ (Nat.cast_nonneg a)
    have t2 := mul_le_mul_of_nonneg_left hi₃ (Nat.cast_nonneg k)
    norm_num [scale] at t1 t2 ⊢
    linarith only [t1,t2]
  have apos : (k:ℝ)*Real.log 3 < a*Real.log 2 := by
    have an : (k:ℝ)*(u₃:ℝ) < a*l₂ := by exact_mod_cast anext
    change (k:ℝ)*1098612288668110 < a*693147180559945 at an
    norm_num [scale] at gl
    linarith only [gl,an]
  have l2pos : (1/2:ℝ)<Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have he : A=a := by
    rcases lt_trichotomy A a with h|h|h
    · have ar : (A:ℝ) ≤ (a:ℝ)-1 := by
        have hh : (A:ℝ)+1 ≤ a := by exact_mod_cast (show A+1≤a by omega)
        linarith
      have h' := mul_le_mul_of_nonneg_right ar (by linarith : 0≤Real.log 2)
      linarith only [h',alo,gpos]
    · exact h
    · have ar : (a:ℝ)+1 ≤ A := by exact_mod_cast (show a+1≤A by omega)
      have h' := mul_le_mul_of_nonneg_right ar (by linarith : 0≤Real.log 2)
      have kr : (k:ℝ)<25000 := by exact_mod_cast hk
      linarith only [h',apos,l2pos,gphase,kr]
  subst A
  change k*scale < 30000000*(a*l₂-k*u₃) ∨ 5*a*scale < 2*(a*l₂-k*u₃)*2^(a/625) at choice
  rcases choice with c|c
  · have cr := Nat.cast_lt (α:=ℝ) |>.mpr c
    push_cast [Nat.cast_sub anext.le] at cr
    norm_num [scale] at cr gl
    linarith only [cr,gl,gphase]
  · have cr := Nat.cast_lt (α:=ℝ) |>.mpr c
    push_cast [Nat.cast_sub anext.le] at cr
    have gpow := gtop.trans (mul_le_mul_of_nonneg_left (exp_round a) (by positivity))
    rw [←div_eq_mul_one_div] at gpow
    have gb := (le_div_iff₀ (by positivity)).mp gpow
    have w := mul_le_mul_of_nonneg_right gl (by positivity : 0≤(2:ℝ)^(a/625))
    change 5*(a:ℝ)*1000000000000000 < 2*(a*693147180559945-k*1098612288668110)*(2:ℝ)^(a/625) at cr
    change ((a:ℝ)*693147180559945-k*1098612288668110)*(2:ℝ)^(a/625) ≤ 1000000000000000*(a*Real.log 2-k*Real.log 3)*(2:ℝ)^(a/625) at w
    linarith only [cr,gb,w]

private theorem finite_log_gap (A k : ℕ) (hk : 0 < k) (ht : k < 2^24) :
    1/(2:ℝ)^29 ≤ |(A:ℝ)*Real.log 2-k*Real.log 3| := by
  obtain ⟨l2,h2⟩ := Logs23.log_two_bounds
  obtain ⟨l3,h3⟩ := Logs23.log_three_bounds
  push_cast at l3 h3
  have s1 : (85137581:ℝ)*Real.log 2-53715833*Real.log 3 ≤ -(1/(2:ℝ)^29) := by
    have h : (85137581:ℚ)*Logs23.L2hi-53715833*(Logs23.L2lo+Logs23.L32lo) ≤ -(1/2^29) := by decide +kernel
    have hr : ((85137581*Logs23.L2hi-53715833*(Logs23.L2lo+Logs23.L32lo):ℚ):ℝ) ≤ ((-(1/(2:ℚ)^29):ℚ):ℝ) := Rat.cast_le.mpr h
    push_cast at hr
    exact (sub_le_sub (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤85137581))
      (mul_le_mul_of_nonneg_left l3 (by norm_num : (0:ℝ)≤53715833))).trans hr
  have s2 : (0:ℝ) < 272500658*Real.log 2-171928773*Real.log 3 := by
    have h : (0:ℚ) < 272500658*Logs23.L2lo-171928773*(Logs23.L2hi+Logs23.L32hi) := by decide +kernel
    exact lt_of_lt_of_le (by exact_mod_cast h) (sub_le_sub
      (mul_le_mul_of_nonneg_left l2 (by norm_num : (0:ℝ)≤272500658))
      (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ)≤171928773)))
  have hh := Logs23.gap_of_unimodular (p:=85137581) (q:=53715833) (p':=272500658) (q':=171928773)
    (by decide +kernel) (by norm_num; linarith only [s1]) (by norm_num; linarith only [s2])
    k (A:ℤ) hk (by omega)
  push_cast at hh
  rw [abs_of_neg (by linarith : (85137581:ℝ)*Real.log 2 -53715833*Real.log 3<0)] at hh
  linarith



private theorem log_bound_of_phase (A k : ℕ) (gpos : (k:ℝ)*Real.log 3 < A*Real.log 2)
    (gsmall : (A:ℝ)*Real.log 2-k*Real.log 3 ≤ 1/5) :
    (A:ℝ)*Real.log 2-k*Real.log 3 ≤ (5/4:ℝ)*(((2:ℝ)^A-3^k)/2^A) := by
  let t : ℝ := (3:ℝ)^k/2^A
  have ht : 0 < t := by dsimp [t]; positivity
  have hlog : Real.log t = k*Real.log 3-A*Real.log 2 := by
    rw [show t=(3:ℝ)^k/2^A by rfl,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have hlow := Real.one_sub_inv_le_log_of_pos ht
  have hupp := Real.log_le_sub_one_of_pos ht
  rw [hlog] at hlow hupp
  have htime : (4/5:ℝ) ≤ t := by linarith
  have hgain : (A:ℝ)*Real.log 2-k*Real.log 3+1 ≤ 1/t := by rw [one_div]; linarith
  have prod := (le_div_iff₀ ht).mp hgain
  have gmul := mul_le_mul_of_nonneg_left htime (sub_nonneg.mpr gpos.le)
  have htt : ((2:ℝ)^A-3^k)/2^A = 1-t := by dsimp [t]; rw [sub_div,div_self (by positivity)]
  rw [htt]
  linarith only [prod, gmul]

open BinaryAlphabet
end CollatzConjecture.FourPeriodicCuts.RefinedClock

namespace CollatzConjecture.FourPeriodicCuts
open BinaryAlphabet RefinedClock

/-- A nontrivial positive integral cycle word is incompatible with the refined
four-cut denominator estimate after the finite ten-million convergence check. -/
theorem four_stretch_refined_exclusion (check : CycleHeightGap.LowConverges 9999999)
    (w : List ℕ) (hp : ∀ a∈w, 0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w ≠ 1)
    (upper : ((2:ℝ)^w.sum-3^w.length)/2^w.sum ≤
      2*(w.sum:ℝ)*(2:ℝ)^(-(1/625:ℝ)*w.sum)) : False := by
  let A := w.sum
  let k := w.length
  change ((2:ℝ)^A-3^k)/2^A ≤ 2*(A:ℝ)*(2:ℝ)^(-(1/625:ℝ)*A) at upper
  have base := four_cut_finite_residual w hp hd hi hne (upper.trans (by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · change 2*(A:ℝ) ≤ 14*A
      linarith only [show (0:ℝ)≤A by positivity]
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      change -(1/625:ℝ)*A ≤ -(1303/37197000:ℝ)*A
      linarith only [show (0:ℝ)≤A by positivity]))
  obtain ⟨klo,khi,Ahi,_⟩ := base
  change 3631 ≤ k at klo
  change k < 2^20 at khi
  change A ≤ 1661952 at Ahi
  have hden : (3:ℝ)^k < (2:ℝ)^A := by
    exact_mod_cast (show (3:ℕ)^k < 2^A by exact_mod_cast sub_pos.mp hd)
  have gp := Real.log_lt_log (by positivity) hden
  rw [Real.log_pow,Real.log_pow] at gp
  have floor : ∀ i : Fin w.length, 10000000 ≤ phaseHeight w i :=
    fun i => CyclePackingFrontier.nontrivial_phase_above check w hp hd hi hne i
  have pg : (A:ℝ)*Real.log 2-k*Real.log 3 ≤ (k:ℝ)/30000000 := by
    change (w.sum:ℝ)*Real.log 2-w.length*Real.log 3 ≤ (w.length:ℝ)/30000000
    rw [CycleHarmonic.phase_log_identity w hd hi]
    have z : (∑ i : Fin w.length, Real.log (1+1/(3*(phaseHeight w i : ℝ)))) ≤
        ∑ _i : Fin w.length, (1:ℝ)/30000000 := by
      apply Finset.sum_le_sum
      intro i _
      have f : (10000000:ℝ) ≤ phaseHeight w i := by exact_mod_cast floor i
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/(3*phaseHeight w i) by positivity)
      have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<30000000)
        (show (30000000:ℝ) ≤ 3*phaseHeight w i by linarith)
      linarith only [h,e]
    simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv] using z
  have hr : (k:ℝ) < 1048576 := by exact_mod_cast khi
  have l := log_bound_of_phase A k gp (by linarith only [pg,hr])
  have t := l.trans (mul_le_mul_of_nonneg_left upper (by norm_num))
  have gtop : (A:ℝ)*Real.log 2-k*Real.log 3 ≤ (5/2:ℝ)*A*(2:ℝ)^(-(1/625:ℝ)*A) := by linarith only [t]
  by_cases ks : k<25000
  · exact rule_out_small A k ks gp pg gtop
  have k3 : (3:ℝ)*Real.log 2 < 2*Real.log 3 := by
    have e := Real.log_lt_log (by norm_num : (0:ℝ)<2^3) (show (2:ℝ)^3<3^2 by norm_num)
    simpa only [Real.log_pow,Nat.cast_ofNat] using e
  have kg := mul_lt_mul_of_pos_right k3 (show (0:ℝ)<k by exact_mod_cast (show 0<k by omega))
  have ar : (37500:ℝ) ≤ A := by
    have z : (25000:ℝ) ≤ k := by exact_mod_cast (show 25000≤k by omega)
    have p : (37500:ℝ)*Real.log 2 ≤ (3*k/2)*Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))
    have c : (37500:ℝ)*Real.log 2 < A*Real.log 2 := by linarith only [p,kg,gp]
    exact (lt_of_mul_lt_mul_right c (Real.log_nonneg (by norm_num))).le
  have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show -(1/625:ℝ)*A ≤ -(60:ℝ) by linarith only [ar])
  have er : (2:ℝ)^(-(1/625:ℝ)*A) ≤ 1/2^60 := by
    convert e using 1
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have v := gtop.trans (mul_le_mul_of_nonneg_left er (by positivity))
  have hA : (A:ℝ) ≤ 1661952 := by exact_mod_cast Ahi
  have low := finite_log_gap A k (by omega) (by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr gp.le)] at low
  norm_num at v low
  linarith only [low,v,hA]

end CollatzConjecture.FourPeriodicCuts
#print axioms CollatzConjecture.FourPeriodicCuts.four_stretch_refined_exclusion

namespace CollatzConjecture.FourStretchExclusion

open Function BinaryAlphabet TwoBlockWords ThreeStretchPhysical ThreeStretchWords FourStretchBudgets FourPeriodicCuts
private theorem actual_root_data (x k : ℕ) (hp : minimalPeriod oddStep x = k) (hk : 1 < k) :
    0 < cycleDenominator (oddWord x k) ∧ (cycleRoot (oddWord x k)).den = 1 ∧
    cycleRoot (oddWord x k) ≠ 1 := by
  have ha := oddWord_affine x k
  have hclose : oddStep^[k] x = x := hp ▸ isPeriodicPt_minimalPeriod oddStep x
  rw [hclose] at ha
  have hn : oddWord x k ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp [oddWord_length] at hh
    omega
  have hr := cycleRoot_of_affineWord hn ha
  have hx1 : x ≠ 1 := by
    intro he
    have hf : IsPeriodicPt oddStep 1 1 := by
      change 4 / 2^((2^2 : ℕ).factorization 2) = 1
      rw [Nat.factorization_pow_self Nat.prime_two]
      decide
    have hh := hf.minimalPeriod_le (by decide : 0<1)
    rw [he] at hp
    omega
  exact ⟨cycleDenominator_pos_of_affineWord hn ha,by simp [hr],by rw [hr]; exact_mod_cast hx1⟩

private theorem four_word_period_nontrivial (x k l m n h : ℕ) (u v w t a b c d : List ℕ)
    (hu : u ≠ []) (hl : 3 ≤ l) (hword : oddWord x k = fourWord u v w t a b c d l m n h) :
    1 < k := by
  have hw' := congrArg List.length hword
  rw [oddWord_length, fourWord_length] at hw'
  have huu := Nat.mul_le_mul_left l (List.length_pos_iff.mpr hu)
  simp only [Nat.mul_one] at huu
  omega

/-- In a shortest positive odd cycle, four nonempty periodic stretches, each with at least
three copies, leave strictly more than one halving out of 150 in the intervening gaps. -/
theorem uncovered_halvings_of_four_stretches (x k l m n h : ℕ)
    (u v w t a b c d : List ℕ)
    (hx : Odd x) (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 3 ≤ l) (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hword : oddWord x k = fourWord u v w t a b c d l m n h) :
    (oddWord x k).sum < 150*(a.sum+b.sum+c.sum+d.sum) := by
  by_contra! small
  have nontrivial := four_word_period_nontrivial x k l m n h u v w t a b c d hu hl hword
  obtain ⟨hd,hi,hroot⟩ := actual_root_data x k hp nontrivial
  have bound := FourStretchRefined.physical_four_denominator x k l m n h u v w t a b c d
    hx hp hu hv hw ht hl hm hn hh hword small
  apply four_stretch_refined_exclusion FourStretchTenMillion.lowConverges_9999999
    (oddWord x k) (oddWord_positive x k hx) hd hi hroot
  simpa only [oddWord_length] using bound

#print axioms uncovered_halvings_of_four_stretches
end CollatzConjecture.FourStretchExclusion
