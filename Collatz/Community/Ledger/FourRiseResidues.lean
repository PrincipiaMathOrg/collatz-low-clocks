import Collatz.Community.Ledger.ThreeRiseSoundness

set_option maxHeartbeats 2500000
set_option maxRecDepth 100000
namespace CollatzConjecture.FourRiseArithmetic
open ThreeRiseArithmetic

theorem run_half_growth {a e x y : Nat} (r : Run a e x y) :
    2^(a+1)*(y+1) ≤ 3^a*(x+1)+2^a := by
  obtain ⟨t,ht,hto,hxt,hyt⟩ := run_quotient r
  have he : (2:Nat) ≤ 2^e := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:Nat)≤2) r.epos)
  have hh : 2*(y+1) ≤ 3^a*t+1 := by nlinarith
  have hm := Nat.mul_le_mul_left (2^a) hh
  rw [hxt]
  simpa only [pow_succ] using (show (2:Nat)^a*2*(y+1) ≤ 3^a*(2^a*t)+2^a by nlinarith [hm])

theorem prefix_step_bound {A k a e x y z : Nat}
    (h : 2^(A+k)*(y+1) ≤ 3^A*(x+2^k))
    (r : Run a e y z) :
    2^(A+a+(k+1))*(z+1) ≤ 3^(A+a)*(x+2^(k+1)) := by
  have hr := run_half_growth r
  have hp : (2:Nat)^(A+a) ≤ 3^(A+a) := by gcongr;norm_num
  calc
    2^(A+a+(k+1))*(z+1) = 2^(A+k)*(2^(a+1)*(z+1)) := by
      simp only [pow_add];ring
    _ ≤ 2^(A+k)*(3^a*(y+1)+2^a) := Nat.mul_le_mul_left _ hr
    _ = 3^a*(2^(A+k)*(y+1))+2^(A+a)*2^k := by
      simp only [pow_add];ring
    _ ≤ 3^a*(3^A*(x+2^k))+3^(A+a)*2^k := by gcongr
    _ = 3^(A+a)*(x+2^(k+1)) := by simp only [pow_add];ring

theorem three_prefix_scaled {a b c e f g x y z u : Nat}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u) :
    2^(a+b+c+3)*(u+1) ≤ 3^(a+b+c)*(x+8) := by
  have h0 : 2^(0+0)*(x+1) ≤ 3^0*(x+2^0) := by simp
  have h1 := prefix_step_bound h0 r1
  have h2 := prefix_step_bound h1 r2
  have h3 := prefix_step_bound h2 r3
  simpa only [Nat.zero_add, Nat.reduceAdd, Nat.reducePow] using h3

theorem four_endpoint_bound {a b c d e f g h x y z u v : Nat}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (r4 : Run d h u v) (hx : x<2^80) (hs : a+b+c+d≤193) :
    v<2^189 := by
  have h3 := three_prefix_scaled r1 r2 r3
  have h4 := prefix_step_bound h3 r4
  have h4' : 2^(a+b+c+d+4)*(v+1) ≤ 3^(a+b+c+d)*(x+16) := by
    simpa only [Nat.reduceAdd, Nat.reducePow] using h4
  have hx' : x+16 ≤ 2^80+15 := by omega
  have hp : 3^(a+b+c+d)*2^(193-(a+b+c+d)) ≤ (3:Nat)^193 := by
    calc
      _ ≤ 3^(a+b+c+d)*3^(193-(a+b+c+d)) := by gcongr;norm_num
      _ = 3^193 := by rw [←pow_add];congr 1;omega
  have hm := Nat.mul_le_mul_left (2^(193-(a+b+c+d))) h4'
  have heq : 2^(193-(a+b+c+d))*2^(a+b+c+d+4)=(2:Nat)^(193+4) := by
    rw [←pow_add];congr 1;omega
  rw [←Nat.mul_assoc,heq] at hm
  have hu : 2^(193+4)*(v+1) ≤ 3^193*(2^80+15) := by
    apply hm.trans
    calc
      _ = (3^(a+b+c+d)*2^(193-(a+b+c+d)))*(x+16) := by ring
      _ ≤ 3^193*(2^80+15) := by gcongr
  have hn : (3:Nat)^193*(2^80+15) < 2^(193+4)*2^189 := by norm_num
  nlinarith

theorem four_low_prefix_bound {a b c d e f g h x y z u v : Nat}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (r4 : Run d h u v) (hx : x<2^80) (hs : a+b+c≤73) :
    a+b+c+d≤193 := by
  obtain ⟨t,ht,hto,hut,_⟩ := run_quotient r4
  have hd : 2^d ≤ u+1 := by nlinarith [show 0<(2:Nat)^d by positivity]
  have hp := three_prefix_scaled r1 r2 r3
  have hmain : (2:Nat)^(a+b+c+d+3) ≤ 3^73*(2^80+7) := by
    calc
      2^(a+b+c+d+3)=2^(a+b+c+3)*2^d := by rw [←pow_add];congr 1;omega
      _ ≤ 2^(a+b+c+3)*(u+1) := Nat.mul_le_mul_left _ hd
      _ ≤ 3^(a+b+c)*(x+8) := hp
      _ ≤ 3^73*(2^80+7) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by norm_num) hs) (by omega)
  have hn : (3:Nat)^73*(2^80+7) < 2^(194+3) := by norm_num
  by_contra! hb
  have hge : (2:Nat)^(194+3) ≤ 2^(a+b+c+d+3) := by gcongr;omega
  omega

theorem pow_vanish {bits p : Nat} (h : bits≤p) :
    ((2^p : Nat) : ZMod (2^bits))=0 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  exact pow_dvd_pow 2 h

theorem lift_sub {bits e : Nat} (hb : bits≤256) (he : e≤256) :
    ((2^256+1-2^e : Nat) : ZMod (2^bits)) = 1-(2:ZMod (2^bits))^e := by
  have hp : (2:Nat)^e ≤ 2^256+1 := by
    have ht : (2:Nat)^e ≤ 2^256 := by gcongr
    omega
  rw [Nat.cast_sub hp, Nat.cast_add, Nat.cast_one, pow_vanish hb, zero_add]
  simp

end CollatzConjecture.FourRiseArithmetic
