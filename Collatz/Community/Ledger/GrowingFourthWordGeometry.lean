import Collatz.Community.Ledger.Universal101Geometry
import Collatz.Community.Ledger.FourthCofinalGeometry

namespace CollatzConjecture.GrowingFourthWordGeometry
open Function
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 400

def exponent (s : ℕ) := 1110 + 594 * s
def gate (s M : ℕ) := 1584 * 2 ^ exponent s * M - 4310
def parent (s K : ℕ) := 2 ^ exponent s * K - 101
def pad (s : ℕ) := s + 84

private theorem cycle_iterate (c L q : ℕ)
    (block : ∀ z : ℕ, 0 < z → shortcutStep^[L] (2^L*z-c) = 3^q*z-c)
    (m z : ℕ) (hz : 0 < z) :
    shortcutStep^[L*m] (2^(L*m)*z-c) = 3^(q*m)*z-c := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [show L*(m+1)=L*m+L by exact Nat.mul_succ L m,
      show q*(m+1)=q*m+q by exact Nat.mul_succ q m,
      iterate_add_apply]
    have shape : 2^(L*m+L)*z = 2^L*(2^(L*m)*z) := by rw [pow_add]; ring
    rw [shape, block _ (Nat.mul_pos (Nat.two_pow_pos _) hz)]
    rw [show 3^q*(2^(L*m)*z) = 2^(L*m)*(3^q*z) by ring,
      ih _ (Nat.mul_pos (by positivity) hz), pow_add, mul_assoc]

private theorem cycle10 (m z : ℕ) (hz : 0 < z) :
    shortcutStep^[3*m] (2^(3*m)*z-10) = 3^(2*m)*z-10 := by
  apply cycle_iterate 10 3 2 _ m z hz
  intro v hv
  by_cases h : 2 ≤ v
  · have sh : 2^3*v-10 = 6 + 2^3*(v-2) := by omega
    rw [sh, shortcutIterate_add_pow,
      show shortcutStep^[3] 6 = 8 by decide +kernel,
      show shortcutSlope 3 6 = 9 by decide +kernel]
    omega
  have e : v = 1 := by omega
  subst v
  decide +kernel

private theorem cycle17 (m z : ℕ) (hz : 0 < z) :
    shortcutStep^[11*m] (2^(11*m)*z-17) = 3^(7*m)*z-17 := by
  apply cycle_iterate 17 11 7 _ m z hz
  intro v hv
  have sh : 2^11*v-17 = 2031 + 2^11*(v-1) := by omega
  rw [sh, shortcutIterate_add_pow,
    show shortcutStep^[11] 2031 = 2170 by decide +kernel,
    show shortcutSlope 11 2031 = 2187 by decide +kernel]
  omega

private theorem pad_power (h p : ℕ) (fit : 2*p ≤ h) : 2^p * 2^h ≤ 3^h := by
  let k := h - 2*p
  have eq : h = 2*p+k := by dsimp [k]; omega
  rw [eq, pow_add, pow_add, pow_mul, pow_mul]
  calc
    2^p*((2^2)^p*2^k) = 8^p*2^k := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (3^2)^p*3^k := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (8:ℕ) ≤ 3^2) _)
      (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) _)

/-- The upper arm is only subject to the generic worst case on the padded clocks. -/
private theorem finishTail (d h p c C U V K Q r : ℕ) (pk : 0 < K)
    (base : d+290 ≤ C*(2^h*K)) (cv : C < V) (uv : U < V) (pu : 0 < U) (pos : 0 < c)
    (bitFit : 2*p ≤ h) (oddFit : p+Q ≤ h) (clock : r ≤ h+p)
    (exit : shortcutStep^[h] (2^h*(U*K)-c) = 3^Q*(U*K)-c) :
    d+288 < shortcutStep^[r] (2^h*(V*K)-1) ∧
      shortcutStep^[r] (2^h*(U*K)-c) < shortcutStep^[r] (2^h*(V*K)-1) := by
  let lo := 2^h*(V*K)-1
  let up := 2^h*(U*K)-c
  have pv : 0 < V*K := Nat.mul_pos (by omega) pk
  have initRoom : d+288 < lo := by
    have v := Nat.mul_le_mul_right (2^h*K) cv.le
    have form : V*(2^h*K) = 2^h*(V*K) := by ring
    rw [form] at v
    dsimp [lo]
    omega
  have initGap : up+1 ≤ lo := by
    have v := Nat.mul_lt_mul_of_pos_right uv (Nat.mul_pos (Nat.two_pow_pos h) pk)
    have vl : V*(2^h*K) = 2^h*(V*K) := by ring
    have ul : U*(2^h*K) = 2^h*(U*K) := by ring
    have positive : 0 < 2^h*(U*K) := by positivity
    rw [vl, ul] at v
    dsimp [up, lo]
    omega
  by_cases first : r ≤ h
  · exact FundedParentPadding.padded 0 d h (V*K) up r pv (by omega)
      (by simpa using initRoom) (by simpa using initGap)
  have endLo : shortcutStep^[h] lo = 3^h*(V*K)-1 := run h (V*K) pv
  have endUp : shortcutStep^[h] up = 3^Q*(U*K)-c := exit
  let i := r-h
  have eq : r=i+h := by dsimp [i]; omega
  have room : 2^p*(d+288) < 3^h*(V*K)-1 := by
    have scaled := Nat.mul_le_mul_left (2^p) base
    have gain : 2^p*(C*(2^h*K)) ≤ 3^h*(V*K) := calc
      _ = (2^p*2^h)*(C*K) := by ring
      _ ≤ 3^h*(C*K) := Nat.mul_le_mul_right _ (pad_power h p bitFit)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cv.le)
    have two : 1 ≤ 2^p := Nat.two_pow_pos _
    have positive := Nat.mul_le_mul_right 2 two
    have compare := scaled.trans gain
    rw [show d+290=d+288+2 by omega, mul_add] at compare
    omega
  have gap : 3^p*((3^Q*(U*K)-c)+1) ≤ 3^h*(V*K)-1 := by
    have point : (3^Q*(U*K)-c)+1 ≤ 3^Q*(U*K) := by
      have positive : 0 < 3^Q*(U*K) := by positivity
      omega
    have bound := Nat.mul_le_mul_left (3^p) point
    have cost : 3^p*(3^Q*(U*K)) < 3^h*(V*K) := calc
      _ = 3^(p+Q)*(U*K) := by rw [pow_add, mul_assoc]
      _ ≤ 3^h*(U*K) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) oddFit)
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right uv pk) (by positivity)
    exact Nat.le_sub_one_of_lt (bound.trans_lt cost)
  change d+288 < shortcutStep^[r] lo ∧ shortcutStep^[r] up < shortcutStep^[r] lo
  simp only [eq, iterate_add_apply, endLo, endUp]
  have tail := FundedParentPadding.padded p d 0 (3^h*(V*K)) (3^Q*(U*K)-c) i
    (Nat.mul_pos (by positivity) pv) (by dsimp [i]; omega)
    (by simpa using room) (by simpa using gap)
  simpa only [pow_zero, one_mul] using tail

private theorem extend (n j L h p c C U V K Q R : ℕ)
    (pk : 0 < K) (rpos : 1 ≤ R) (base : n+290 ≤ C*(2^h*K))
    (cv : C < V) (uv : U < V) (pu : 0 < U) (pos : 0 < c)
    (bitFit : 2*p ≤ h) (oddFit : p+Q ≤ h) (clock : j ≤ L+h+p)
    (early : ∀ i ≤ L, 2 < shortcutStep^[i] n ∧ n+288 < R*shortcutStep^[i] n ∧
       shortcutStep^[i] n ≠ shortcutStep^[i] (9*n-1))
    (atLo : shortcutStep^[L] n = 2^h*(V*K)-1)
    (atUp : shortcutStep^[L] (9*n-1) = 2^h*(U*K)-c)
    (exit : shortcutStep^[h] (2^h*(U*K)-c) = 3^Q*(U*K)-c) :
    2 < shortcutStep^[j] n ∧ n+288 < R*shortcutStep^[j] n ∧
      shortcutStep^[j] n ≠ shortcutStep^[j] (9*n-1) := by
  by_cases first : j ≤ L
  · exact early j first
  let r := j-L
  have eq : j=r+L := by dsimp [r]; omega
  have pass := finishTail n h p c C U V K Q r pk base cv uv pu pos bitFit oddFit
    (by dsimp [r]; omega) exit
  simp only [eq, iterate_add_apply, atLo, atUp]
  have lower := pass.1
  have order := pass.2
  have price : _ ≤ R*shortcutStep^[r] (2^h*(V*K)-1) := Nat.le_mul_of_pos_left _ rpos
  exact ⟨by omega, lower.trans_le price, ne_of_gt order⟩

private theorem arrange (a b x t : ℕ) : a*(b*(x*t))=x*((b*a)*t) := by ring

private theorem horizon (n s : ℕ) (pn : 0 < n) (short : n < 2^(exponent s+pad s)) :
    max 768 n.log2 ≤ exponent s+pad s := by
  have bits := (Nat.log2_lt pn.ne').mpr short
  unfold exponent pad at *
  omega

theorem parent_inside (s K j : ℕ) (pk : 0 < K) (small : K < 2^(s+83))
    (lim : j ≤ max 768 (parent s K).log2) :
    2 < shortcutStep^[j] (parent s K) ∧ parent s K+288 < 128*shortcutStep^[j] (parent s K) ∧
      shortcutStep^[j] (parent s K) ≠ shortcutStep^[j] (9*parent s K-1) := by
  let m := 270+198*s
  let h := 3*m
  let v := 2^h*K
  have e : exponent s = 300+h := by unfold exponent h m; omega
  have pv : 0 < v := Nat.mul_pos (Nat.two_pow_pos _) pk
  have shape : parent s K = Universal101Prefix.D v := by
    unfold parent Universal101Prefix.D v
    rw [e, pow_add (2:ℕ) 300 h, one_mul, mul_assoc]
  have large : 2^300 ≤ 2^300*v := Nat.le_mul_of_pos_right _ pv
  have positive : 0 < parent s K := by
    rw [shape]; unfold Universal101Prefix.D; simp only [one_mul]
    have num : 101 < (2:ℕ)^300 := by decide +kernel
    omega
  have short : parent s K < 2^(exponent s+pad s) := by
    have k := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos (exponent s))
    have pp : 2^(s+83) ≤ 2^pad s := Nat.pow_le_pow_right (by decide) (by unfold pad; omega)
    unfold parent
    rw [pow_add (2:ℕ) (exponent s) (pad s)]
    exact (Nat.sub_le _ _).trans_lt (k.trans_le (Nat.mul_le_mul_left _ pp))
  have room : parent s K+290 ≤ (2^300+290)*v := by
    rw [shape]; unfold Universal101Prefix.D
    simp only [one_mul,add_mul]
    omega
  obtain ⟨low, up⟩ := Universal101Prefix.exits v pv
  have atLo : shortcutStep^[300] (parent s K) = 2^h*(3^287*K)-1 := by
    rw [shape, low, one_mul]
    exact congrArg (fun n : ℕ => n-1) (Nat.mul_left_comm (3^287) (2^h) K)
  have atUp : shortcutStep^[300] (9*parent s K-1) = 2^h*((9*3^195)*K)-10 := by
    rw [shape, up]
    exact congrArg (fun n : ℕ => n-10) (arrange (3^195) 9 (2^h) K)
  have early (i : ℕ) (hi : i≤300) :
      2<shortcutStep^[i] (parent s K) ∧ parent s K+288<128*shortcutStep^[i] (parent s K) ∧
        shortcutStep^[i] (parent s K)≠shortcutStep^[i] (9*parent s K-1) := by
    rw [shape]
    exact Universal101Prefix.first v i pv hi
  exact extend (parent s K) j 300 h (pad s) 10 (2^300+290) (9*3^195) (3^287) K (2*m) 128
    pk (by decide) room (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by unfold pad h m; omega) (by unfold pad h m; omega)
    (by rw [← e]; exact lim.trans (horizon _ _ positive short)) early atLo atUp
    (cycle10 m ((9*3^195)*K) (by positivity))

theorem gate_inside (s M j : ℕ) (pm : 0 < M) (small : M < 2^(s+7))
    (lim : j ≤ max 768 (gate s M).log2) :
    2 < shortcutStep^[j] (gate s M) ∧ gate s M+288 < 196609*shortcutStep^[j] (gate s M) ∧
      shortcutStep^[j] (gate s M) ≠ shortcutStep^[j] (9*gate s M-1) := by
  let m := 90+54*s
  let h := 11*m
  let v := 2^h*M
  have e : exponent s = 120+h := by unfold exponent h m; omega
  have pv : 0 < v := Nat.mul_pos (Nat.two_pow_pos _) pm
  have shape : gate s M = FourthCofinalPrefix.D v := by
    unfold gate FourthCofinalPrefix.D v
    rw [e, pow_add (2:ℕ) 120 h]
    congr 1; ac_rfl
  have large : 1584*2^120 ≤ 1584*2^120*v := Nat.le_mul_of_pos_right _ pv
  have positive : 0 < gate s M := by
    rw [shape]; unfold FourthCofinalPrefix.D
    have num : 4310 < 1584*(2:ℕ)^120 := by decide +kernel
    omega
  have short : gate s M < 2^(exponent s+pad s) := by
    have coef : 1584 ≤ 2^11 := by decide
    have left := Nat.mul_le_mul_right (2^exponent s*M) coef
    have form (A S : ℕ) : (A*2^S)*M=A*(2^S*M) := by ring
    have right : (2^11)*2^exponent s*M < 2^(exponent s+pad s) := by
      have product := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos (11+exponent s))
      have compare : 11+exponent s+(s+7) ≤ exponent s+pad s := by unfold pad; omega
      rw [← pow_add (2:ℕ) 11 (exponent s)]
      exact product.trans_le (by rw [← pow_add (2:ℕ) (11+exponent s) (s+7)]; exact Nat.pow_le_pow_right (by decide) compare)
    unfold gate
    exact (Nat.sub_le _ _).trans_lt (by rw [form]; exact left.trans_lt (by simpa only [form] using right))
  have room : gate s M+290 ≤ (1584*2^120)*v := by
    rw [shape]; unfold FourthCofinalPrefix.D
    have num : 4310 < 1584*(2:ℕ)^120 := by decide +kernel
    omega
  obtain ⟨low, up⟩ := FourthCofinalPrefix.exits v pv
  have atLo : shortcutStep^[120] (gate s M) = 2^h*((1584*3^101)*M)-1 := by
    rw [shape, low]
    exact congrArg (fun n : ℕ => n-1) (arrange (3^101) 1584 (2^h) M)
  have atUp : shortcutStep^[120] (9*gate s M-1) = 2^h*((14256*3^69)*M)-17 := by
    rw [shape, up]
    exact congrArg (fun n : ℕ => n-17) (arrange (3^69) 14256 (2^h) M)
  have early (i : ℕ) (hi : i≤120) :
      2<shortcutStep^[i] (gate s M) ∧ gate s M+288<196609*shortcutStep^[i] (gate s M) ∧
        shortcutStep^[i] (gate s M)≠shortcutStep^[i] (9*gate s M-1) := by
    rw [shape]
    exact FourthCofinalPrefix.first v i pv hi
  exact extend (gate s M) j 120 h (pad s) 17 (1584*2^120) (14256*3^69) (1584*3^101) M
    (7*m) 196609 pm (by decide) room (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by unfold pad h m; omega) (by unfold pad h m; omega)
    (by rw [← e]; exact lim.trans (horizon _ _ positive short)) early atLo atUp
    (cycle17 m ((14256*3^69)*M) (by positivity))

#print axioms parent_inside
#print axioms gate_inside
end CollatzConjecture.GrowingFourthWordGeometry
