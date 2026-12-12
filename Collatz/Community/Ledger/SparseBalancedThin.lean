import Collatz.Community.Ledger.SparseBalancedChains
namespace CollatzConjecture.SparseBalancedThin
open SparseBalancedGate SparseReverseBlocks
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
variable {k p q w v k' p' q' w' v' : ℕ}

theorem phase (h : Link k p q w v) : p%54=24 := by
  have div : 81∣2^p*X k+1 := by
    rw [←h.tern]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (show 4≤q+2 by have := h.high;omega)) _
  have xt : X k ≡ 89 [MOD 81] := by unfold Nat.ModEq X buyer;omega
  have red : 2^p ≡ 2^(p%54) [MOD 81] := by
    have z : 2^54 ≡ 1 [MOD 81] := by decide +kernel
    have f:= (z.pow (p/54)).mul_left (2^(p%54))
    rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at f
    exact f
  have d:=((red.mul xt).add_right 1).dvd_iff (dvd_refl 81)
  have test : ∀ i : Fin 54, 81∣2^i.val*89+1 → i.val=24 := by decide +kernel
  exact test ⟨p%54,Nat.mod_lt _ (by decide)⟩ (d.mp div)

private theorem move {a b c : ℕ} (lo : 2^(a+b)≤(3:ℕ)^b) (le : b≤c) :
    2^(a+c)≤(3:ℕ)^c := by
  have e:=Nat.mul_le_mul lo (Nat.pow_le_pow_left (by decide : 2≤3) (c-b))
  rw [←pow_add,←pow_add,add_assoc,Nat.add_sub_of_le le] at e
  exact e

private theorem down {a b c : ℕ} (hi : 2*3^b≤(3:ℕ)*2^(a+b)) (le : c≤b) :
    2*3^c≤(3:ℕ)*2^(a+c) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2:ℕ)^(b-c))
  rw [mul_assoc 3,←pow_add,add_assoc,Nat.add_sub_of_le le]
  apply le_trans _ hi
  rw [mul_assoc 2]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) (b-c))).trans
    (by rw [←pow_add,Nat.add_sub_of_le le])

theorem start (h : Link k p q w v) : 78≤p ∧ 134≤q := by
  have r:=phase h
  have z:=down h.cash.2 h.high
  have f : 78≤p := by
    by_contra! a
    rw [show p=24 by omega] at z
    exact (by decide +kernel : ¬2*3^77≤(3:ℕ)*2^(24+77)) z
  refine ⟨f,?_⟩
  by_contra! a
  have bad:=move h.cash.1 (show q≤133 by omega)
  exact (by decide +kernel : ¬2^(78+133)≤(3:ℕ)^133)
    ((Nat.pow_le_pow_right (by decide) (by omega : 78+133≤p+133)).trans bad)

theorem gap (h : Link k p q w v) (g : Link k' p' q' w' v') (lt : p<p') : q+90<q' := by
  have f:=phase h
  have z:=phase g
  by_contra! le
  have bad:=move g.cash.1 le
  have shift : 2^(p+q+144) ≤ (3:ℕ)^(q+90) :=
    (Nat.pow_le_pow_right (by decide) (by omega : p+q+144≤p'+(q+90))).trans bad
  rw [pow_add _ (p+q),pow_add _ q] at shift
  have a:=Nat.mul_le_mul_right (3^90) h.cash.2
  have b : 0 < (2:ℕ)^(p+q) := by positivity
  omega

theorem spaced (h : Link k p q w v) (g : Link k' p' q' w' v') (lt : q<q') :
    p<p' ∧ q+90<q' := by
  have a:=down g.cash.2 (show q+1≤q' by omega)
  rw [pow_succ,←add_assoc,pow_succ (2:ℕ)] at a
  have b : 2^(p+q) < (3:ℕ)^q := by
    apply lt_of_le_of_ne h.cash.1
    intro eq
    have dv : 2∣(3:ℕ)^q := eq ▸ dvd_pow_self _ (by have := h.high;omega)
    exact (by decide : Nat.Prime 2).not_dvd_one (by
      have := (by decide : Nat.Prime 2).dvd_of_dvd_pow dv; omega)
  have e : p<p' := by
    by_contra! le
    have bound:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show p'+q≤p+q by omega)
    omega
  exact ⟨e,gap h g e⟩

theorem fixed (h : Link k p q w v) (g : Link k' p' q w' v') : p=p' := by
  rcases lt_trichotomy p p' with a|a|a
  · have :=gap h g a;omega
  · exact a
  have :=gap g h a;omega

theorem address (h : Link k p q w v) :
    2^q*(2^p*89+1)+3^4*(2^(q+p+4)*k) ≡ 3^(q+2)*17 [MOD 3^(q+7)] := by
  have x : X k=89+1296*k := by unfold X buyer;omega
  have a : 2^q*(2^p*89+1)+3^4*(2^(q+p+4)*k)=3^(q+2)*tower v := by
    rw [←h.bin,mul_left_comm (3^(q+2)), h.tern,x,pow_add (2:ℕ) (q+p),pow_add (2:ℕ) q];ring
  rw [a,show q+7=q+2+5 by omega,pow_add (3:ℕ) (q+2)]
  exact Nat.ModEq.mul_left' _ (show tower v ≡ 17 [MOD 3^5] by
    unfold Nat.ModEq tower;rw [show (3:ℕ)^5=243 by rfl,Nat.add_mul_mod_self_left])

theorem unique (h : Link k p q w v) (g : Link k' p q w' v') :
    k ≡ k' [MOD 3^(q+3)] := by
  have a:=Nat.ModEq.add_left_cancel' _ ((address h).trans (address g).symm)
  rw [show q+7=4+(q+3) by omega,pow_add (3:ℕ) 4] at a
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
    (Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)^4≠0) a)

theorem first (i : ℕ) :
    Link (31918659246020437540057934505088874205194426541000148689724177139+3^(134+3)*i) 78 134
      (161621324613236115963498593+2^(78+4)*243*i)
      (14484776792570025299473547799304917553061845494047591421888390165+2^(78+4+134)*i) := by
  apply SparseBalancedChains.lift
  constructor
  · decide +kernel
  · unfold Balance;decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms spaced
#print axioms fixed
#print axioms first
#print axioms phase
#print axioms start
#print axioms gap
#print axioms unique
end CollatzConjecture.SparseBalancedThin
