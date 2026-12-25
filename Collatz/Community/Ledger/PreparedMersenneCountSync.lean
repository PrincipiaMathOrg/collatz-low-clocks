import Collatz.Community.Ledger.PreparedMersenneClockSync
import Collatz.Community.Ledger.DirectCountSensitiveCarry

namespace CollatzConjecture.PreparedMersenneCountSync
open Function
open PreparedMersenneClockSync (signedCarry close_powers)
open private base_le exp_le pow_cancel pow_scale odd_pow even_scaled
  from Collatz.Community.Ledger.PreparedMersenneClockSync
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

/-- The scaled count-sensitive carry, with an actual odd-count bound. -/
theorem count_bounds (b d H M z : ℕ) (hd : d≤3^b) (hm : H≤M)
    (hit : shortcutStep^[H] (3^b-d)=z) :
    let o := shortcutOddCount H (3^b-d)
    let p := (2:ℕ)^(M-H)
    let R := (2:ℕ)^(M-o)*3^o
    2^M*z≤p*3^(b+o)+R ∧ p*3^(b+o)≤2^M*z+d*R := by
  let x := (3:ℕ)^b-d
  let o := shortcutOddCount H x
  let p := (2:ℕ)^(M-H)
  let R := (2:ℕ)^(M-o)*3^o
  have ho : o≤H := shortcutOddCount_le H x
  have hx : x+d=3^b := by dsimp [x];omega
  have lead : 3^o*x+3^o*d=(3:ℕ)^(b+o) := by
    rw [←Nat.mul_add,hx,pow_add]
    ring
  have lo := shortcutSlope_mul_le_shortcutIterate H x
  rw [shortcutSlope_eq_three_pow] at lo
  have hi := DirectCountSensitiveCarry.carry H x
  change shortcutStep^[H] x=z at hit
  rw [hit] at lo hi
  change (3:ℕ)^o*x≤2^H*z at lo
  change (2:ℕ)^H*(z+1)≤3^o*(x+2^(H-o)) at hi
  have hlead : (3:ℕ)^o*x≤3^(b+o) := by rw [←lead];exact Nat.le_add_right _ _
  have l1 : 2^H*z≤(3:ℕ)^(b+o)+3^o*2^(H-o) := calc
    _ ≤ 2^H*(z+1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3^o*(x+2^(H-o)) := hi
    _ ≤ _ := by rw [Nat.mul_add];exact Nat.add_le_add_right hlead _
  have l2 : (3:ℕ)^(b+o)≤2^H*z+d*3^o := by
    rw [←lead]
    calc
      _ ≤ 2^H*z+3^o*d := Nat.add_le_add_right lo _
      _ = _ := by ring
  have ps : p*2^H=2^M := pow_scale H M hm
  have pr : p*(3^o*2^(H-o))=R := by
    dsimp [p,R]
    rw [show (2:ℕ)^(M-H)*(3^o*2^(H-o))=(2^(M-H)*2^(H-o))*3^o by ring,
      ←pow_add,show M-H+(H-o)=M-o by omega]
  have pt : p*3^o≤R := by
    dsimp [p,R]
    exact Nat.mul_le_mul_right _ (exp_le 2 _ _ (by decide) (by omega))
  change 2^M*z≤p*3^(b+o)+R ∧ p*3^(b+o)≤2^M*z+d*R
  constructor
  · calc
      _ = p*(2^H*z) := by rw [←ps];ring
      _ ≤ p*(3^(b+o)+3^o*2^(H-o)) := Nat.mul_le_mul_left _ l1
      _ = p*3^(b+o)+p*(3^o*2^(H-o)) := by ring
      _ = _ := by rw [pr]
  · calc
      _ ≤ p*(2^H*z+d*3^o) := Nat.mul_le_mul_left _ l2
      _ = (p*2^H)*z+d*(p*3^o) := by ring
      _ ≤ _ := by rw [ps];exact Nat.add_le_add_left (Nat.mul_le_mul_left d pt) _

private theorem count_monotone (M o n : ℕ) (hon : o≤n) (hn : n≤M) :
    (2:ℕ)^(M-o)*3^o≤2^(M-n)*3^n := by
  have h2 : (2:ℕ)^(M-o)=2^(M-n)*2^(n-o) := by
    rw [←pow_add,show M-n+(n-o)=M-o by omega]
  have h3 : (3:ℕ)^n=3^(n-o)*3^o := by
    rw [←pow_add,show n-o+o=n by omega]
  rw [h2,h3]
  have hl := Nat.mul_le_mul_right (3^o) (Nat.mul_le_mul_left (2^(M-n))
    (base_le (by decide : (2:ℕ)≤3) (n-o)))
  simpa only [mul_assoc] using hl

/-- The head condition needs only an upper bound n for both actual odd
counts and the first actual odd count o. It compares leading powers, not
the whole input magnitudes. -/
theorem sync (b h d H J n : ℕ) (hd : 1≤d) (hbd : d≤3^b)
    (hit : shortcutStep^[H] (3^b-d)=shortcutStep^[J] (3^h-1))
    (ho : shortcutOddCount H (3^b-d)≤n) (hs : shortcutOddCount J (3^h-1)≤n)
    (hn : n≤ max H J)
    (head : (2^(max H J-J)+1)*((d+1)*(2:ℕ)^(max H J-n)*3^n)<
      3^(b+shortcutOddCount H (3^b-d))) :
    H=J ∧ b+shortcutOddCount H (3^b-d)=h+shortcutOddCount J (3^h-1) ∧
    signedCarry b d H=signedCarry h 1 J ∧ h≤b+H ∧ b≤h+H := by
  let M := max H J
  let p := (2:ℕ)^(M-H)
  let q := (2:ℕ)^(M-J)
  let z := shortcutStep^[J] (3^h-1)
  let o := shortcutOddCount H (3^b-d)
  let s := shortcutOddCount J (3^h-1)
  let u := b+o
  let v := h+s
  let R := (2:ℕ)^(M-n)*3^n
  let E := (d+1)*R
  have hH : H≤M := le_max_left _ _
  have hJ : J≤M := le_max_right _ _
  have hp : 1≤p := by
    dsimp [p]
    have : 0<(2:ℕ)^(M-H) := by positivity
    omega
  have hq : 1≤q := by
    dsimp [q]
    have : 0<(2:ℕ)^(M-J) := by positivity
    omega
  have hh : 1≤(3:ℕ)^h := by
    have : 0<(3:ℕ)^h := by positivity
    omega
  obtain ⟨ll,lu⟩ := count_bounds b d H M z hbd hH hit
  obtain ⟨rl,ru⟩ := count_bounds h 1 J M z hh hJ rfl
  change 2^M*z≤p*3^u+2^(M-o)*3^o at ll
  change p*3^u≤2^M*z+d*(2^(M-o)*3^o) at lu
  change 2^M*z≤q*3^v+2^(M-s)*3^s at rl
  change q*3^v≤2^M*z+1*(2^(M-s)*3^s) at ru
  have r1 : (2:ℕ)^(M-o)*3^o≤R := count_monotone M o n ho hn
  have r2 : (2:ℕ)^(M-s)*3^s≤R := count_monotone M s n hs hn
  have ll' := ll.trans (Nat.add_le_add_left r1 _)
  have lu' := lu.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d r1) _)
  have rl' := rl.trans (Nat.add_le_add_left r2 _)
  have ru' := ru.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1 r2) _)
  have h1 : p*3^u≤q*3^v+E := by dsimp only [E];rw [Nat.add_mul,one_mul];omega
  have h2 : q*3^v≤p*3^u+E := by
    have hsmall : R≤d*R := by simpa only [one_mul] using Nat.mul_le_mul_right R hd
    dsimp only [E];rw [Nat.add_mul,one_mul];omega
  have hh' : (q+1)*E<3^u := by
    change (q+1)*((d+1)*2^(M-n)*3^n)<3^u at head
    simpa only [E,R,mul_assoc] using head
  rw [Nat.add_mul,one_mul] at hh'
  have gu : E<3^u := by omega
  have hu : (3:ℕ)^u≤p*3^u := by simpa only [one_mul] using Nat.mul_le_mul_right (3^u) hp
  have gq : q*E<q*3^v := by omega
  have gv : E<3^v := by
    by_contra! hv
    exact (not_lt_of_ge (Nat.mul_le_mul_left q hv)) gq
  have heq := close_powers u v p q E gu gv h1 h2
  have clocks : H=J := by
    rcases lt_trichotomy H J with hj|hj|hj
    · have pm : M=J := max_eq_right hj.le
      have pe : p*3^u%2=0 := by dsimp only [p];exact even_scaled _ _ (by omega)
      have qe : q=1 := by dsimp only [q];rw [pm,Nat.sub_self,pow_zero]
      rw [heq,qe,one_mul,odd_pow] at pe
      omega
    · exact hj
    · have pm : M=H := max_eq_left hj.le
      have pe : p=1 := by dsimp only [p];rw [pm,Nat.sub_self,pow_zero]
      have qe : q*3^v%2=0 := by dsimp only [q];exact even_scaled _ _ (by omega)
      rw [←heq,pe,one_mul,odd_pow] at qe
      omega
  have pm : M=H := max_eq_left (by omega)
  have p0 : p=1 := by dsimp only [p];rw [pm,Nat.sub_self,pow_zero]
  have q0 : q=1 := by dsimp only [q];rw [pm,clocks,Nat.sub_self,pow_zero]
  simp only [p0,q0,one_mul] at heq
  have counts : b+shortcutOddCount H (3^b-d)=h+shortcutOddCount J (3^h-1) :=
    Nat.pow_right_injective (by decide : 2≤(3:ℕ)) heq
  have hb := shortcutOddCount_le H (3^b-d)
  have hc := shortcutOddCount_le J (3^h-1)
  refine ⟨clocks,counts,?_,by omega,by omega⟩
  unfold signedCarry
  rw [counts,hit,clocks]

/-- A verified rational upper bound for log base three of two. -/
theorem dyadic_room (r n : ℕ) (wedge : 665*r≤1054*n) : (2:ℕ)^r≤3^n := by
  have h : ((2:ℕ)^r)^1054≤(3^n)^1054 := calc
    _ = ((2:ℕ)^1054)^r := by rw [←pow_mul,←pow_mul,Nat.mul_comm r 1054]
    _ ≤ ((3:ℕ)^665)^r := base_le (by decide +kernel) _
    _ = (3:ℕ)^(665*r) := by rw [pow_mul]
    _ ≤ (3:ℕ)^(1054*n) := exp_le 3 _ _ (by decide) wedge
    _ = (3^n)^1054 := by rw [Nat.mul_comm 1054 n,pow_mul]
  exact pow_cancel (by decide) h

/-- Integer-only sufficient headroom. n can be any common upper bound
for the two odd counts (in particular n=M). -/
theorem count_head (b d H J o n c : ℕ)
    (hn : n≤ max H J)
    (constant : 2*(d+1)<(3:ℕ)^c)
    (wedge : 665*(max H J+(max H J-J))+389*n+1054*c≤1054*(b+o)) :
    (2^(max H J-J)+1)*((d+1)*(2:ℕ)^(max H J-n)*3^n)<3^(b+o) := by
  let M := max H J
  let r := M-J
  let w := b+o-n-c
  have w0 : n+c≤b+o := by omega
  have ww : 665*(M-n+r)≤1054*w := by dsimp [w,M,r] at *;omega
  have dr := dyadic_room (M-n+r) w ww
  have qr : 1≤(2:ℕ)^r := by
    have : 0<(2:ℕ)^r := by positivity
    omega
  have hr : (2:ℕ)^r+1≤2*2^r := by omega
  have pos : 0<(2:ℕ)^(M-n+r)*3^n := by positivity
  change (2^r+1)*((d+1)*2^(M-n)*3^n)<3^(b+o)
  calc
    _ ≤ (2*2^r)*((d+1)*2^(M-n)*3^n) := Nat.mul_le_mul_right _ hr
    _ = (2*(d+1))*(2^(M-n+r)*3^n) := by rw [pow_add];ring
    _ < (3^c)*(2^(M-n+r)*3^n) := Nat.mul_lt_mul_of_pos_right constant pos
    _ ≤ (3^c)*(3^w*3^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ dr)
    _ = _ := by rw [←pow_add,←pow_add,show c+(w+n)=b+o by dsimp [w];omega]

theorem pure_upper (t h H J n : ℕ)
    (ho : shortcutOddCount H (3^(517+42*t)-17)≤n)
    (hs : shortcutOddCount J (3^h-1)≤n) (hn : n≤ max H J)
    (wedge : 665*(max H J+(max H J-J))+389*n+4216≤
      1054*(517+42*t+shortcutOddCount H (3^(517+42*t)-17)))
    (hit : shortcutStep^[H] (3^(517+42*t)-17)=shortcutStep^[J] (3^h-1)) :
    H=J ∧ 517+42*t+shortcutOddCount H (3^(517+42*t)-17)
      =h+shortcutOddCount J (3^h-1) ∧
    signedCarry (517+42*t) 17 H=signedCarry h 1 J ∧
    h≤517+42*t+H ∧ 517+42*t≤h+H := by
  have hd : 17≤(3:ℕ)^(517+42*t) :=
    (by decide : 17≤(3:ℕ)^3).trans (exp_le 3 3 _ (by decide) (by omega))
  exact sync _ _ _ _ _ _ (by decide) hd hit ho hs hn
    (count_head _ _ _ _ _ _ 4 hn (by decide) wedge)

theorem pure_lower (t h H J n : ℕ)
    (ho : shortcutOddCount H (3^(808+66*t)-1)≤n)
    (hs : shortcutOddCount J (3^h-1)≤n) (hn : n≤ max H J)
    (wedge : 665*(max H J+(max H J-J))+389*n+2108≤
      1054*(808+66*t+shortcutOddCount H (3^(808+66*t)-1)))
    (hit : shortcutStep^[H] (3^(808+66*t)-1)=shortcutStep^[J] (3^h-1)) :
    H=J ∧ 808+66*t+shortcutOddCount H (3^(808+66*t)-1)
      =h+shortcutOddCount J (3^h-1) ∧
    signedCarry (808+66*t) 1 H=signedCarry h 1 J ∧
    h≤808+66*t+H ∧ 808+66*t≤h+H := by
  have hd : 1≤(3:ℕ)^(808+66*t) := by
    have : 0<(3:ℕ)^(808+66*t) := by positivity
    omega
  exact sync _ _ _ _ _ _ (by decide) hd hit ho hs hn
    (count_head _ _ _ _ _ _ 2 hn (by decide) wedge)

#print axioms count_bounds
#print axioms sync
#print axioms dyadic_room
#print axioms count_head
#print axioms pure_upper
#print axioms pure_lower
end CollatzConjecture.PreparedMersenneCountSync
