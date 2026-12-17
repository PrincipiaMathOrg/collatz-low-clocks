import Collatz.Ledger.PowerPairedColumnCut

/-!
# A trit return with arbitrarily many common odd steps

Write N(M) = (M, 3M-1) and R(H) = (3H-1, H-1). In two steps
N(4A-1) reaches R(3A), and R(2A) reaches R(3A) in one.
Three explicit tails bring R(H) back to N(27j+20).
-/
namespace CollatzConjecture.PowerPairedExchange
open PowerPairedClock (even odd minus)
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000
variable {H M j i s h k L C t : ℕ}

def Tail (h H j : ℕ) :=
  shortcutStep^[h] (3*H-1)=27*j+20 ∧ shortcutStep^[h] (H-1)=81*j+59

def Return (s i j : ℕ) :=
  shortcutStep^[s+22] (27*i+20)=27*j+20 ∧
  shortcutStep^[s+22] (81*i+59)=81*j+59

/-- Clear the dyadic and ternary factors in a single equation. -/
theorem split (u : ℕ) (g : 2^u * M = 3^(s+11) * (27*i+21)) :
    ∃ t : ℕ, 0<t ∧ 27*i+21=2^u*t ∧ M=3^(s+11)*t := by
  have cop := ((by decide : Nat.Coprime 2 3).pow_left u).pow_right (s+11)
  have l : 2^u ∣ 3^(s+11)*(27*i+21) := ⟨M,g.symm⟩
  obtain ⟨z,e⟩:=cop.dvd_of_dvd_mul_left l
  have p : 0<z := by
    by_contra! r
    rw [show z=0 by omega,mul_zero] at e
    omega
  refine ⟨z,p,e,?_⟩
  rw [e,mul_left_comm (3^(s+11))] at g
  exact Nat.eq_of_mul_eq_mul_left (by positivity) g

theorem enter (_p : 0<t) (u : 27*i+21=2^(k+2)*t)
    (v : H=3^(k+1)*t) :
    shortcutStep^[k+2] (27*i+20)=3*H-1 ∧
    shortcutStep^[k+2] (81*i+59)=H-1 := by
  have z : 27*i+21=4*(2^k*t) := u.trans (by ring)
  have a := minus (t:=27*i+20) (u:=t) (j:=k+2) (by omega)
  have b : 3^(k+2)*t=3*H := by rw [v];ring
  have e : shortcutStep^[2] (81*i+59)+1=3*(2^k*t) := by
    change shortcutStep (shortcutStep (81*i+59))+1=3*(2^k*t)
    rw [even (x:=81*i+59) (y:=(81*i+59)/2) (by omega),
      even (x:=(81*i+59)/2) (y:=(81*i+59)/4) (by omega)]
    omega
  have m:=minus (j:=k) (t:=shortcutStep^[2] (81*i+59)) (u:=3*t) (e.trans (by ring))
  have n : 3^k*(3*t)=H := by rw [v];ring
  rw [Function.iterate_add_apply shortcutStep k 2 (81*i+59)]
  omega

theorem join (p : 0<t) (u : 27*i+21=2^(k+2)*t)
    (v : H=3^(k+1)*t) (tail : Tail h H j) (len : s+22=h+(k+2)) :
    Return s i j := by
  obtain ⟨a,b⟩:=enter p u v
  unfold Return
  rw [len,Function.iterate_add_apply,Function.iterate_add_apply shortcutStep h _ (81*i+59),a,b]
  exact tail

theorem residue {d a b r : ℕ} (p : Nat.Coprime d a) (e : a*H=d*j+b)
    (q : a*r%d=b%d) (l : r<d) : H=d*(H/d)+r := by
  have z : a*H ≡ a*r [MOD d] := by
    unfold Nat.ModEq
    rw [e,Nat.mul_add_mod,q]
  have g:=z.cancel_left_of_coprime p
  unfold Nat.ModEq at g
  rw [Nat.mod_eq_of_lt l] at g
  have f:=Nat.mod_add_div H d
  rw [g,add_comm] at f
  exact f.symm

theorem tail17 (g : 2187*H=131072*j+88671) : Tail 17 H j := by
  have r:=residue (r:=56317) (by decide) g (by decide) (by decide)
  let q:=H/131072
  have b : H=131072*q+56317 := r
  have a : j=2187*q+939 := by omega
  unfold Tail
  rw [show 3*H-1=168950+2^17*(3*q) by norm_num;omega,
      show H-1=56316+2^17*q by norm_num;omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[17] 168950=25373 by decide +kernel,
      show shortcutSlope 17 168950=19683 by decide +kernel,
      show shortcutStep^[17] 56316=76118 by decide +kernel,
      show shortcutSlope 17 56316=177147 by decide +kernel]
  omega

theorem tail15 (g : 243*H=32768*j+23079) : Tail 15 H j := by
  have r:=residue (r:=28413) (by decide) g (by decide) (by decide)
  let q:=H/32768
  have b : H=32768*q+28413 := r
  have a : j=243*q+210 := by omega
  unfold Tail
  rw [show 3*H-1=85238+2^15*(3*q) by norm_num;omega,
      show H-1=28412+2^15*q by norm_num;omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[15] 85238=5690 by decide +kernel,
      show shortcutSlope 15 85238=2187 by decide +kernel,
      show shortcutStep^[15] 28412=17069 by decide +kernel,
      show shortcutSlope 15 28412=19683 by decide +kernel]
  omega

theorem tail11 (g : 3*H=2048*j+1479) : Tail 11 H j := by
  have r:=residue (r:=493) (by decide) g (by decide) (by decide)
  let q:=H/2048
  have b : H=2048*q+493 := r
  have a : j=3*q+0 := by omega
  unfold Tail
  rw [show 3*H-1=1478+2^11*(3*q) by norm_num;omega,
      show H-1=492+2^11*q by norm_num;omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[11] 1478=20 by decide +kernel,
      show shortcutSlope 11 1478=27 by decide +kernel,
      show shortcutStep^[11] 492=59 by decide +kernel,
      show shortcutSlope 11 492=243 by decide +kernel]
  omega

def Key (C : ℕ) := C=2837472 ∨ C=2954112 ∨ C=3028992
def Price (s C i j : ℕ) :=
  2^s*(4194304*j+C) = 3^s*(4782969*i+3720087)

theorem returns (c : Key C) (p : Price s C i j) : Return s i j := by
  unfold Price at p
  rcases c with rfl|rfl|rfl
  · have l : 2^(s+5)*(131072*j+88671)=3^(s+11)*(27*i+21) := by
      calc
        _ = 2^s*(4194304*j+2837472) := by ring
        _ = _ := p.trans (by ring)
    obtain ⟨t,r,u,v⟩:=split _ l
    have g : 2187*(3^(s+3+1)*t)=131072*j+88671 := (v.trans (by ring)).symm
    exact join r (k:=s+3) u rfl (tail17 g) (by omega)
  · have l : 2^(s+7)*(32768*j+23079)=3^(s+11)*(27*i+21) := by
      calc
        _ = 2^s*(4194304*j+2954112) := by ring
        _ = _ := p.trans (by ring)
    obtain ⟨t,r,u,v⟩:=split _ l
    have g : 243*(3^(s+5+1)*t)=32768*j+23079 := (v.trans (by ring)).symm
    exact join r (k:=s+5) u rfl (tail15 g) (by omega)
  · have l : 2^(s+11)*(2048*j+1479)=3^(s+11)*(27*i+21) := by
      calc
        _ = 2^s*(4194304*j+3028992) := by ring
        _ = _ := p.trans (by ring)
    obtain ⟨t,r,u,v⟩:=split _ l
    have g : 3*(3^(s+9+1)*t)=2048*j+1479 := (v.trans (by ring)).symm
    exact join r (k:=s+9) u rfl (tail11 g) (by omega)

#print axioms split
#print axioms enter
#print axioms join
#print axioms residue
#print axioms tail17
#print axioms tail15
#print axioms tail11
#print axioms returns
end CollatzConjecture.PowerPairedExchange
