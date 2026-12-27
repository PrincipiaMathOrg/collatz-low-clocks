import Collatz.Ledger.SignedPacketScore
import Collatz.Ledger.SignedPacketFilters

/-!
# Isolated packets and delayed comparison at the same score

The signed proof at a short opening needs the price at the actual
first return. The restarted proof and the long-lag proof spend the
small rounding margin on the unit allowance in a binary stream.
-/

namespace CollatzConjecture.SignedRestartScore

open Function SignedPacketSwitch SignedPacketScore

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

section SeparatedCase
open SignedPacketSeparated (Piece phase step step_valid before after len bias Reads Tail
  coeff A₀ B₀ entry First Opening inverse witness firstEdge InverseCheck Separated restart_price)
open SignedPacketSeparated.Piece

theorem tail_score {s b : Bool} {x y k m : ℕ} (ht : Tail b x)
    (hy : 0 < y) (hb : Bound y m k x 1 (phase s b)) : Cheaper m := by
  obtain ⟨c,v,hv,h₀,hc⟩ := ht
  have walk (i : ℕ) : ∃ j ≥ i, Bound y m j (v i) 1 (phase s (before (c i))) := by
    induction i with
    | zero => exact ⟨k,Nat.zero_le _,by rwa [hv,h₀]⟩
    | succ i ih =>
      obtain ⟨j,hj,ha⟩ := ih
      have hl : 0 < len (c i) := by cases c i <;> decide
      have wage : bias (c i)+8^len (c i) ≤ 9^len (c i) := by cases c i <;> decide
      obtain ⟨hi,hn⟩ := hc i
      refine ⟨j+3*len (c i),by omega,?_⟩
      rw [← hn]
      refine Bound.step ha (step_valid s (c i)) hi ?_
      change 8^len (c i)*(v (i+1)+1) ≤ 9^len (c i)*(v i+1)
      rw [mul_add,mul_add,mul_one,mul_one]
      unfold Reads at hi
      omega
  refine ⟨y,hy,cofinal hy (fun n => ?_)⟩
  obtain ⟨j,hj,h⟩ := walk n
  refine ⟨j,hj,v n,1,phase s (before (c n)),h,?_⟩
  cases s <;> cases before (c n) <;> decide

private theorem entry_valid {d : ℕ} {b : Bool}
    (hd : (d = 18 ∧ b = true) ∨ d = 16) : (entry d b).valid := by
  rcases hd with ⟨rfl,rfl⟩ | rfl
  · decide +kernel
  · cases b <;> decide +kernel

private theorem extra {d n : ℕ} (hc : (d=18 ∧ 16≤n) ∨ (d=16 ∧ 18≤n)) :
    2^(2*n-d)*B₀ ≤ 9^n := by
  rcases hc with ⟨rfl,hn⟩ | ⟨rfl,hn⟩
  · induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show 2*(n+1)-18=2*n-18+2 by omega,pow_add,mul_right_comm,pow_succ 9]
      omega
  · induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show 2*(n+1)-16=2*n-16+2 by omega,pow_add,mul_right_comm,pow_succ 9]
      omega

theorem signed_start {w d n m : ℕ} {b : Bool}
    (hd : (d = 18 ∧ b = true) ∨ d = 16) (hw : 0 < w) (hn : d+3 ≤ 2*n)
    (he : (d=18 ∧ 16≤n) ∨ (d=16 ∧ 18≤n)) (hm : ¬Even m)
    (hc : B₀*2^(2*n-d)*w ≤ m) (ho : Opening b (9^n*w)) : Cheaper m := by
  obtain ⟨z,hz,ht⟩ := ho
  let k := 2*n-d
  let y := 2^k*(B₀*w)-1
  have hp : 0 < B₀*w := by unfold B₀; positivity
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hpow : 8 ≤ (2:ℕ)^k := show (2:ℕ)^3 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk
  have hlo : 8 ≤ 2^k*(B₀*w) := hpow.trans (Nat.le_mul_of_pos_right _ hp)
  have hig : 2^k*(B₀*w) ≤ m := by
    rw [← mul_assoc, mul_comm (2^k) B₀]
    exact hc
  have head : (entry d b).src.atValue (9^n*w) (shortcutStep^[k] y) := by
    change 3^d*shortcutStep^[k] (2^k*(B₀*w)-1) + 3^d = B₀*(9^n*w)+0
    rw [adaptive_odd_shift _ _ hp, ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by positivity : 0 < 3^k*(B₀*w)),
      ← mul_assoc, ← pow_add, show d+k = 2*n by dsimp [k]; omega, pow_mul]
    change 9^n*(B₀*w) = B₀*(9^n*w)+0
    ring
  have pos : 0 < y := by unfold y; omega
  have start : Bound y m k (9^n*w) 1 (entry d b).src := by
    refine ⟨head,?_⟩
    change 2^k*B₀*(9^n*w+1) ≤ shortcutSlope k y*m*3^d
    have hs : shortcutSlope k y = 3^k := odd_slope _ _ hp
    have pr : 2^k*(B₀*w)+1 ≤ m := by
      have ev : Even (2^k*(B₀*w)) :=
        (even_two.pow_of_ne_zero (show k ≠ 0 by omega)).mul_right _
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hig (fun h => hm (h ▸ ev)))
    have sl : 3^k*3^d=9^n := by
      rw [← pow_add,show k+d=2*n by unfold k; omega,pow_mul, show (3:ℕ)^2=9 by decide]
    rw [hs,mul_right_comm (3^k),sl]
    calc
      _ = 9^n*(2^k*(B₀*w))+2^k*B₀ := by ring
      _ ≤ 9^n*(2^k*(B₀*w))+9^n := Nat.add_le_add_left (extra he) _
      _ ≤ 9^n*m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ pr
  apply tail_score (s:=true) (k:=k+(entry d b).h) ht pos
  refine Bound.step start (entry_valid hd) hz ?_
  change 8^len (First b)*(z+1) ≤ 9^len (First b)*(9^n*w+1)
  have wage : bias (First b)+8^len (First b) ≤ 9^len (First b) := by cases b <;> decide
  unfold Reads at hz
  rw [mul_add,mul_add,mul_one,mul_one]
  omega

private theorem first_budget {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 15) :
    2^(firstEdge n).h*A₀*9^12*(9^n+1) ≤
      shortcutSlope (firstEdge n).h (firstEdge n).r * (2*8^n-5) * 3^20 * 8^12 := by
  interval_cases n <;> decide +kernel

private theorem inverse_check {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 15) : InverseCheck n := by
  interval_cases n <;> decide +kernel

private theorem pick {n w z : ℕ} (hw : 0 < w) (hc : InverseCheck n)
    (hi : (firstEdge n).input w z) :
    ∃ y : ℕ, 0 < y ∧ y < 2*8^n*w-5 ∧ y % 8 = 7 ∧ (inverse n).atValue w y := by
  let e := firstEdge n
  let f := inverse n
  let w₀ := witness n
  let y₀ := (f.a*w₀-f.d)/f.q
  obtain ⟨_,hr,hc0,hcop,hh,h7,⟨k,hk⟩,hq,hs⟩ := hc
  have hh₀ : f.q*y₀ + f.d = f.a*w₀ := by
    change f.q*y₀ + f.d = f.a*w₀ + 0 at hh
    simpa only [Nat.add_zero] using hh
  have he : e.u*w + e.b = e.p*z := hi.symm
  have ht : Nat.ModEq e.p (e.u*w + e.b) (e.u*w₀ + e.b) := by
    unfold Nat.ModEq
    rw [he, Nat.mul_mod_right]
    exact hc0.symm
  have hw₀ : Nat.ModEq e.p w w₀ :=
    Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) ht)
  let t := w/e.p
  have hwt : w = w₀ + (8*f.q*k)*t := by
    have hj : w % e.p = w₀ := Eq.trans hw₀ (Nat.mod_eq_of_lt hr)
    calc
      w = w % e.p + e.p*(w/e.p) := (Nat.mod_add_div w e.p).symm
      _ = w₀ + (8*f.q*k)*t := by
        change e.p = 8*f.q*k at hk
        dsimp only [t]
        rw [hj, hk]
  let y := y₀ + 8*(f.a*k*t)
  have hy : f.q*y + f.d = f.a*w := by
    conv_rhs => rw [hwt]
    dsimp only [y]
    linear_combination hh₀
  have hres : y % 8 = 7 := by
    change y₀ % 8 = 7 at h7
    exact (Nat.add_mul_mod_self_left y₀ 8 (f.a*k*t)).trans h7
  have hsmall : y + 5 < 2*8^n*w := by
    change f.a + 5*f.q < f.q*(2*8^n) at hs
    have hx : f.q*(y+5) < f.q*(2*8^n*w) := by
      calc
        _ ≤ f.a*w + 5*f.q := by rw [← hy]; nlinarith
        _ ≤ f.a*w + 5*f.q*w := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hw) _
        _ = (f.a + 5*f.q)*w := (Nat.add_mul _ _ _).symm
        _ < f.q*(2*8^n)*w := Nat.mul_lt_mul_of_pos_right hs hw
        _ = _ := mul_assoc _ _ _
    exact Nat.lt_of_mul_lt_mul_left hx
  have hpos : 7 ≤ y := le_trans (le_of_eq hres.symm) (Nat.mod_le y 8)
  exact ⟨y, lt_of_lt_of_le (by decide : 0 < 7) hpos, by omega, hres, show f.q*y+f.d = f.a*w+0 by simpa using hy⟩

theorem short_start {w n : ℕ} (hw : 0 < w) (hn : 3 ≤ n) (hu : n ≤ 15)
    (ho : Opening true (9^n*w)) : Cheaper (2*8^n*w-5) := by
  obtain ⟨z,hz,ht⟩ := ho
  have h := inverse_check hn hu
  have hi : (firstEdge n).input w z := by
    change 8^12*z = 9^12*9^n*w + bias up
    rw [mul_assoc]
    exact hz
  obtain ⟨y,hy,hc,h7,hf⟩ := pick hw h hi
  apply tail_score (s := false) (k := (firstEdge n).h) ht hy
  have res := SignedPacketScore.residue h.1 hi hf
  refine ⟨Edge.advance h.1 hi hf,?_⟩
  change 2^(firstEdge n).h*A₀*(z+1) ≤
    shortcutSlope (firstEdge n).h y*(2*8^n*w-5)*3^20
  rw [shortcutSlope_eq_three_pow,← shortcutOddCount_mod_pow, res,← shortcutSlope_eq_three_pow]
  have hz' : 8^12*(z+1)=9^12*(9^n*w+1) := by
    change 8^12*z=9^12*(9^n*w)+(9^12-8^12) at hz
    norm_num at hz ⊢
    omega
  have low : (2*8^n-5)*w ≤ 2*8^n*w-5 := by rw [Nat.sub_mul]; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8^12 by decide)
  let s := shortcutSlope (firstEdge n).h (firstEdge n).r
  calc
    _ = 2^(firstEdge n).h*A₀*(8^12*(z+1)) := by ring
    _ ≤ 2^(firstEdge n).h*A₀*(9^12*((9^n+1)*w)) := by
      rw [hz']
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega))
    _ = 2^(firstEdge n).h*A₀*9^12*(9^n+1)*w := by ring
    _ ≤ _ := Nat.mul_le_mul_right w (first_budget hn hu)
    _ = s*((2*8^n-5)*w)*3^20*8^12 := by unfold s; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low))

private theorem scaled {d n₀ n w : ℕ} (hw : 0 < w) (hd : d ≤ 2*n₀)
    (hn : n₀ ≤ n) (hb : B₀*2^(2*n₀-d)+5 ≤ 2*8^n₀) :
    B₀*2^(2*n-d)*w ≤ 2*8^n*w-5 := by
  have price : B₀*2^(2*n-d)+5 ≤ 2*8^n := by
    induction n, hn using Nat.le_induction with
    | base => exact hb
    | succ n hn ih =>
      rw [show 2*(n+1)-d = (2*n-d)+2 by omega, pow_add, pow_succ 8]
      rw [← mul_assoc B₀, show (2:ℕ)^2 = 4 by decide]
      omega
  have hh := Nat.mul_le_mul_right w price
  rw [Nat.add_mul] at hh
  omega

theorem separated {n w : ℕ} (hn : 3 ≤ n) (hw : 0 < w) (h : Separated n w) :
    Cheaper (2*8^n*w-5) := by
  have hm : ¬Even (2*8^n*w-5) := by
    have hl := (Nat.pow_le_pow_right (show 0 < 8 by decide) hn).trans
      (Nat.le_mul_of_pos_right _ hw)
    rw [mul_assoc,Nat.even_iff]
    norm_num at hl
    omega
  rcases h with h | ⟨hn',h⟩ | ⟨hu,k,l,hk,hl,hr,b,h⟩
  · by_cases hu : n ≤ 15
    · exact short_start hw hn hu h
    · exact signed_start (d := 18) (Or.inl ⟨rfl,rfl⟩) hw (by omega)
        (by omega) hm (scaled (n₀ := 16) hw (by decide) (by omega) (by decide +kernel)) h
  · exact signed_start (d := 16) (Or.inr rfl) hw (by omega)
      (by omega) hm (scaled (n₀ := 18) hw (by decide) hn' (by decide +kernel)) h
  · exact signed_start (d := 16) (Or.inr rfl) hl (by omega)
      (by omega) hm (restart_price hw hn hu hk hr) h

#print axioms tail_score
#print axioms signed_start
#print axioms short_start
#print axioms separated

end SeparatedCase

end CollatzConjecture.SignedRestartScore
